import ParityGateInputs

/-!
# Forgetting the internal transcript when the laboratory declares its answer
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ} {L : Type} [Fintype L]

abbrev Report (n : ℕ) := Assignment n → Bool → ℂ
abbrev RegisterLaw (n : ℕ) (A : Type) := Assignment n → Mat A

def implementsBranch (s : Stage (n:=n)) (d : Order n)
    (W : Matrix L (ListSpace n) ℂ) (p : Report n) :=
  ∃ E : Panel n, Branch n s d W E ∧
    ∀ a : Assignment n, ∀ j, (∑ r : Order n, (E (r,j) * gates a r).trace) = p a j

def say (g : Bool) (ρ : RegisterLaw n L) : Report n :=
  fun a j => if j = g then (ρ a).trace else 0

theorem can_stop (s : Stage (n:=n)) (d : Order n) (W : Matrix L (ListSpace n) ℂ) (g : Bool) :
    implementsBranch s d W (say g (fun a => bulk (slots a d) s W)) := by
  obtain ⟨E,hE,he⟩ := spare s W d g
  refine ⟨E,hE,fun a j => ?_⟩
  unfold say
  split
  next hj =>
    subst j
    have h := accounting a hE
    rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.sum_eq_single_of_mem g
      (Finset.mem_univ g)] at h
    · exact h
    intro k _ hk
    apply Finset.sum_eq_zero
    intro r _
    rw [he (r,k) hk,Matrix.zero_mul,Matrix.trace_zero]
  next hj =>
    apply Finset.sum_eq_zero
    intro r _
    rw [he (r,j) hj,Matrix.zero_mul,Matrix.trace_zero]

def active {A B : Type} [Fintype A] (K : Matrix B A ℂ)
    (ρ : RegisterLaw n A) : RegisterLaw n B := fun a => K * ρ a * Kᴴ
def received (i : Fin n) (k side : Bool) (d : Order n)
    (ρ : RegisterLaw n (D × L)) : RegisterLaw n (D × L) :=
  fun a => onRegister (slots a (remember d i k side) i k) (ρ a)

def collectPaths {R : Type} [Fintype R] (p : R → Report n) : Report n :=
  fun a j => ∑ r, p r a j

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.can_stop
