import GateTetraFault

/-!
# A product weight for the number of incorrect labels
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

variable {n : ℕ} {X : Label → Mat Space} {s t : ℝ}

def errors (g k : Answers n) := (Finset.univ.filter (fun i => g i ≠ k i)).card

def tilt (t : ℝ) (j k : Label) : ℝ := if j = k then 1 else t

def weightedCalls (X : Label → Mat Space) (t : ℝ) (g : Label) :=
  ∑ k, tilt t g k • X k

lemma tilted_power (g k : Answers n) (t : ℝ) :
    (∏ i, tilt t (g i) (k i)) = t ^ errors g k := by
  rw [errors,← Finset.prod_const,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : g i = k i <;> simp [tilt,h]

lemma weighted_ensemble (X : Label → Mat Space) (t : ℝ) (g : Answers n) :
    built (weightedCalls X t) g =
      ∑ k : Answers n, t ^ errors g k • built X k := by
  have hh (k : Answers n) : t ^ errors g k • built X k =
      Stream.tensor (fun i => tilt t (g i) (k i) • X (k i)) := by
    rw [Stream.tensor_smul,tilted_power]
    rfl
  simp_rw [hh]
  ext x y
  simp only [built,weightedCalls,Matrix.sum_apply,Stream.tensor_apply]
  exact Fintype.prod_sum (κ:=fun _ : Fin n => Label)
    (fun i k => (tilt t (g i) k • X k) (x i) (y i))

lemma weighted_psd (h : channelFault X s) (ht : 0 ≤ t) (g : Label) :
    (weightedCalls X t g).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun k _ => ((fault_pos h k).smul
    (show 0 ≤ tilt t g k by unfold tilt; split <;> first | exact ht | norm_num)).nonneg

lemma weighted_decompose (X : Label → Mat Space) (t : ℝ) (g : Label) :
    weightedCalls X t g = t • (∑ k, X k) + (1-t) • X g := by
  have he (k : Label) : tilt t g k • X k =
      t • X k + (if g = k then (1-t) • X k else 0) := by
    by_cases h : g = k
    · subst k; simp [tilt,← add_smul]
    · simp [tilt,h]
  simp only [weightedCalls,he,Finset.sum_add_distrib,← Finset.smul_sum,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.tilted_power
#print axioms QuantumLearning.GateTetra.weighted_ensemble
#print axioms QuantumLearning.GateTetra.weighted_psd
#print axioms QuantumLearning.GateTetra.weighted_decompose

