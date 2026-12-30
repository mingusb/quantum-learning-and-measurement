import GateTetraReadout

/-!
# An exact product formula for the recorded labels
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

/-- The reported labels outside S must agree with the previous record a. -/
def remaining (S : Finset (Fin n)) (a : Answers n) (ρ : RegisterLaw n Unit) :
    Report n := fun b g =>
  if ∀ j, j ∉ S → g j = a j then
    ρ b () () * ∏ i ∈ S, boxEffect b i (g i)
  else 0

lemma remaining_empty (a : Answers n) (ρ : RegisterLaw n Unit) :
    remaining ∅ a ρ = say a ρ := by
  funext b g
  simp [remaining,say,funext_iff,Matrix.trace,Matrix.diag_apply]

lemma record_update (S : Finset (Fin n)) (a g : Answers n) (i : Fin n)
    (hi : i ∉ S) (l : Label) :
    (∀ j, j ∉ S → g j = Function.update a i l j) ↔
      (∀ j, j ∉ insert i S → g j = a j) ∧ g i = l := by
  constructor
  · intro h
    refine ⟨?_,by simpa using h i hi⟩
    intro j hj
    simp only [Finset.mem_insert,not_or] at hj
    simpa only [Function.update_of_ne hj.1] using h j hj.2
  · rintro ⟨h,e⟩ j hj
    by_cases he : j = i
    · subst j
      simpa using e
    rw [Function.update_of_ne he]
    exact h j (by simp [he,hj])

theorem collect_one (S : Finset (Fin n)) (a : Answers n) (ρ : RegisterLaw n Unit)
    (i : Fin n) (hi : i ∉ S) :
    collectPaths (fun y : Label × Port =>
      remaining S (Function.update a i y.1) (resetAt i ρ y)) =
    remaining (insert i S) a ρ := by
  funext b g
  rw [collectPaths,Fintype.sum_prod_type]
  simp only [remaining,record_update S a g i hi]
  by_cases h : ∀ j, j ∉ insert i S → g j = a j
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single_of_mem (g i) (Finset.mem_univ _)]
    · rw [Finset.prod_insert hi, ← mul_assoc, ← next_weight, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => ite_eq_left (And.intro h rfl)
    intro l _ hne
    exact Finset.sum_eq_zero fun x _ => ite_eq_right (fun t => hne t.2.symm)
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun x _ => ite_eq_right (fun t => h t.1)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.remaining_empty
#print axioms QuantumLearning.GateTetra.record_update
#print axioms QuantumLearning.GateTetra.collect_one

