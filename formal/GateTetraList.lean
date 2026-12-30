import GateTetraOffer

/-!
# The probability of recovering all the labels has a product upper bound
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


def memory (X : Mat Space) : Prop :=
  X.PosSemidef ∧ ∀ H, Ordered H → rp H X = 1

def single (X : Mat Space) : Prop :=
  ∃ A B : Mat Port, Channel A ∧ Channel B ∧ X = A ⊗ₖ B

lemma offer_memory : memory offer := ⟨offer_pos,fun _ h => offer_price h⟩

lemma single_memory {X : Mat Space} (h : single X) : memory X := by
  obtain ⟨A,B,ha,hb,rfl⟩ := h
  exact ⟨ha.1.kronecker hb.1, fun H hH => by rw [rp,hH.normalized _ _ ha hb]; rfl⟩

abbrev Answers (n : ℕ) := Fin n → Label
abbrev ListSpace (n : ℕ) := Fin n → Space
abbrev Panel (n : ℕ) := Answers n → Mat (ListSpace n)

variable {n : ℕ}

def built (A : Label → Mat Space) (g : Answers n) : Mat (ListSpace n) :=
  Stream.tensor (fun i => A (g i))

def admissibleOn (C : Mat Space → Prop) (E : Panel n) : Prop :=
  (∀ g, (E g).PosSemidef) ∧
  ∀ X : Fin n → Mat Space, (∀ i, C (X i)) → rp (∑ g, E g) (Stream.tensor X) = 1

def listScore (E : Panel n) : ℝ :=
  (∑ g, rp (E g) (built guess g)) / 4^n

lemma built_total (A : Label → Mat Space) :
    (∑ g : Answers n, built A g) = Stream.tensor (fun _ : Fin n => ∑ j, A j) := by
  ext x y
  simp only [built,Matrix.sum_apply,Stream.tensor_apply]
  exact (Fintype.prod_sum (κ:=fun _ : Fin n => Label) (fun i a => A a (x i) (y i))).symm

lemma built_valid {A : Label → Mat Space} (hp : ∀ j, (A j).PosSemidef)
    {C : Mat Space → Prop} (hn : ∀ X, C X → ((∑ j, A j) * X).trace = 1) :
    admissibleOn C (built A : Panel n) := by
  refine ⟨fun g => Stream.tensor_psd (fun i => hp (g i)), fun X h => ?_⟩
  rw [rp,built_total,Stream.tensor_pair]
  simp [fun i => hn (X i) (h i)]

lemma upper_list {E : Panel n} (h : admissibleOn memory E) :
    listScore E ≤ optimum^n := by
  have hi (g : Answers n) : rp (E g) (built guess g) ≤
      rp (E g) (Stream.tensor (fun _ : Fin n => offer)) * ∏ _ : Fin n, 4*optimum :=
    WordFamily.tensor_bound (h.1 g) _ (fun i => guess_pos (g i)) (fun i => guess_bound (g i))
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => hi g)
  rw [← Finset.sum_mul] at hsum
  have hs : (∑ g, rp (E g) (Stream.tensor (fun _ : Fin n => offer))) = 1 := by
    simpa only [rp,Matrix.sum_mul,trace_sum,Complex.re_sum] using
      h.2 (fun _ : Fin n => offer) (fun _ => offer_memory)
  rw [hs,one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,mul_comm] at hsum
  exact (div_le_iff₀ (by positivity : 0 < (4:ℝ)^n)).mpr hsum

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.offer_memory
#print axioms QuantumLearning.GateTetra.single_memory
#print axioms QuantumLearning.GateTetra.built_total
#print axioms QuantumLearning.GateTetra.built_valid
#print axioms QuantumLearning.GateTetra.upper_list

