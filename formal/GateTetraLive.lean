import GateTetraAction

/-!
# State propagation on independent inputs and early termination
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

def legalSlots (b : Slots n) := ∀ i k, Channel (b i k)
abbrev Report (n : ℕ) := Slots n → Answers n → ℂ
abbrev RegisterLaw (n : ℕ) (A : Type) := Slots n → Mat A

def implementsBranch (s : Stage (n:=n)) (W : Matrix L (ListSpace n) ℂ) (p : Report n) :=
  ∃ E : Panel n, Branch n s W E ∧
    ∀ b : Slots n, legalSlots b → ∀ j, (E j * Stream.tensor (productCalls b)).trace = p b j

def say (g : Answers n) (ρ : RegisterLaw n L) : Report n :=
  fun b j => if j = g then (ρ b).trace else 0

lemma preceding_independent (b : Slots n) (h : legalSlots b) (i : Fin n) :
    preceding (productCalls b i) (b i false) := by
  refine ⟨h i false,fun u v a c => ?_⟩
  have ht : (∑ r : D, b i true (r,a) (r,c)) = (1:Mat D) a c :=
    congrFun (congrFun (h i true).2 a) c
  simp only [productCalls,kroneckerMap_apply]
  rw [← Finset.mul_sum,ht,mul_comm]

lemma can_stop (s : Stage (n:=n)) (W : Matrix L (ListSpace n) ℂ) (g : Answers n) :
    implementsBranch s W (say g (fun b => bulk b s W)) := by
  obtain ⟨E,hE,he⟩ := spare s W g
  refine ⟨E,hE,fun b hb j => ?_⟩
  have hg : (∑ z, E z) = E g := Finset.sum_eq_single_of_mem _ (Finset.mem_univ g) (fun z _ => he z)
  unfold say
  split
  next hj =>
    subst j
    rw [← hg]
    exact branch_mass (preceding_independent b hb) hE
  next hj => rw [he j hj,Matrix.zero_mul,Matrix.trace_zero]

omit [Fintype M] in
lemma at_control (K : Matrix M L ℂ) (s : Stage (n:=n)) (W : Matrix L (ListSpace n) ℂ)
    (b : Slots n) :
    bulk b s (K*W) = K * bulk b s W * Kᴴ := by
  simp only [bulk,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.preceding_independent
#print axioms QuantumLearning.GateTetra.can_stop
#print axioms QuantumLearning.GateTetra.at_control

