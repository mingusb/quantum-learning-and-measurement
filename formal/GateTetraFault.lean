import GateTetraRetrieval

/-!
# Known or unknown faults in the two independent calls
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker



open _root_.Phase.Metrology

variable {X : Label → Mat Space} {s : ℝ} {n : ℕ}

def channelFault (X : Label → Mat Space) (s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ ∀ j, single (X j) ∧ s • guess j ≤ X j

lemma original (g : Label) : single (guess g) :=
  ⟨_,_,unitary_channel _ (gate_valid g),unitary_channel _ (gate_valid g),rfl⟩

lemma clean : channelFault guess 1 := by
  exact ⟨zero_le_one,le_rfl,fun j => ⟨original j,by simp⟩⟩

lemma fault_pos (h : channelFault X s) (j : Label) : (X j).PosSemidef :=
  (single_memory (h.2.2 j).1).1

def rate (s : ℝ) := 1 - s*(1-optimum)

lemma rate_pos (h : channelFault X s) : 0 < rate s := by
  unfold rate
  have hh : 0 < 1-optimum := by linarith [error_bounds.1]
  nlinarith only [h.2.1,hh,optimum_pos]

def charge (X : Mat Space) (q : ℝ) := X.PosSemidef ∧ ∀ H, Ordered H → rp H X = q

lemma label_price {H : Mat Space} (_h : Ordered H) (A : Label → Mat Space) (a : ℝ)
    (ha : ∀ j, rp H (A j) = a) : rp H (∑ j, A j) = 4 * a := by
  have hh : rp H (∑ j, A j) = ∑ j, rp H (A j) := by
    simp only [rp,Matrix.mul_sum,trace_sum,Complex.re_sum]
  rw [hh]
  simp [ha,Label]

def funded (X : Label → Mat Space) (s : ℝ) : Mat Space :=
  s • ((4*optimum) • offer) + ∑ j, (X j - s • guess j)

lemma funded_bound (h : channelFault X s) (j : Label) : X j ≤ funded X s := by
  have hx := Matrix.le_iff.mpr (guess_bound j)
  have hz := (Matrix.le_iff.mp hx).smul h.1
  rw [smul_sub] at hz
  have hle := Matrix.le_iff.mpr hz
  have he : (X j - s • guess j) ≤ ∑ g, (X g - s • guess g) :=
    Finset.single_le_sum (f:=fun g => X g - s • guess g)
      (fun g _ => sub_nonneg.mpr (h.2.2 g).2) (Finset.mem_univ j)
  have hu := add_le_add hle he
  rwa [add_sub_cancel] at hu

lemma funded_price (h : channelFault X s) : charge (funded X s) (4 * rate s) := by
  refine ⟨Matrix.nonneg_iff_posSemidef.mp ((fault_pos h 0).nonneg.trans (funded_bound h 0)),?_⟩
  intro H hH
  have he (j : Label) : rp H (X j - s • guess j) = 1 - s := by
    rw [rp_sub,rp_smul,(single_memory (h.2.2 j).1).2 H hH,
      (single_memory (original j)).2 H hH,mul_one]
  rw [funded,rp_add,rp_smul,rp_smul,offer_price hH,label_price hH _ _ he,rate]
  ring

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.original
#print axioms QuantumLearning.GateTetra.clean
#print axioms QuantumLearning.GateTetra.fault_pos
#print axioms QuantumLearning.GateTetra.rate_pos
#print axioms QuantumLearning.GateTetra.label_price
#print axioms QuantumLearning.GateTetra.funded_bound
#print axioms QuantumLearning.GateTetra.funded_price

