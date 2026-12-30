import ParityGateBranch

/-!
# Discarded calls allow a branch to finish at any stage
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

def unusedTurns : Depth → ℕ
  | .fresh => 2
  | .first => 1
  | .both => 0

def unmade (s : Stage (n:=n)) := ∑ i, unusedTurns (s i)

lemma less_after (s : Stage (n:=n)) (i : Fin n) (k : Bool) (hi : s i = beforeCall k) :
    unmade (Function.update s i (afterCall k)) < unmade s := by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ i,?_⟩
  · by_cases hj : j=i
    · subst j
      rw [Function.update_self,hi]
      cases k <;> decide
    rw [Function.update_of_ne hj]
  · rw [Function.update_self,hi]
    cases k <;> decide

def extra (L : Type) [DecidableEq L] : Matrix (D × L) L ℂ :=
  Matrix.of fun a l => if a=(0,l) then 1 else 0

lemma extra_unit [DecidableEq L] :
    (extra L)ᴴ * extra L = 1 := by
  ext a b
  simp [extra,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem spare {L : Type} [Fintype L] (s : Stage (n:=n)) (W : Matrix L (ListSpace n) ℂ) (d : Order n) (g : Bool) :
    ∃ E, Branch n s d W E ∧ ∀ j : Answer n, j.2 ≠ g → E j = 0 := by
  classical
  by_cases h : ∀ i, s i = .both
  · rw [show s = (fun _ => .both) from funext h]
    exact ⟨_,.finish d g W,fun j hj => ite_eq_right (fun he => hj (congrArg Prod.snd he))⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,hk⟩ : ∃ k, s i = beforeCall k := by
    cases he : s i
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
    · exact (hi he).elim
  have hd := less_after s i k hk
  obtain ⟨E,hE,he⟩ := spare (Function.update s i (afterCall k))
    (connect i k (extra L * W)) (remember d i k false) g
  refine ⟨accumulated (fun _ : Unit => E),.operate (fun _ : Unit => extra L)
    (by simp [extra_unit]) (fun _ => E) (fun _ => .query i k false hk hE),?_⟩
  intro j hj
  simp [accumulated,he j hj]
termination_by unmade s


end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.less_after
#print axioms QuantumLearning.SwitchParity.extra_unit
#print axioms QuantumLearning.SwitchParity.spare
