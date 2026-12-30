import PaperAuditProcessSheet

/-!
# Finite fixed-prior ensembles as a special case of a process source
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

variable {π : L → ℝ} {X : L → Mat D} {n : ℕ}

/-- This important special case has a label selected independently of the tester. -/
def weighted (π : L → ℝ) (X : L → Mat D) := fun j => π j • X j

omit [Fintype D] in
theorem ensemble (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1)
    (hx : ∀ j, proc V (X j)) : source V (weighted π X) := by
  have hp (j) : (weighted π X j).PosSemidef := (hx j).1.smul (hπ j)
  refine ⟨hp,posSemidef_sum _ (fun j _ => hp j),?_⟩
  have h : ∑ j, π j • (X j - 1) ∈ V :=
    V.sum_mem (fun j _ => V.smul_mem _ (hx j).2)
  simpa only [smul_sub, sum_sub_distrib, ← sum_smul, hs, one_smul, weighted] using h

omit [Fintype D] [DecidableEq D] [Fintype L] in
theorem iid (π : L → ℝ) (X : L → Mat D) (k : Fin n → L) :
    copies (weighted π X) k = (∏ i, π (k i)) • copies X k :=
  Stream.tensor_smul (fun i => π (k i)) (fun i => X (k i))

/-- The marginal prior is the same for every joint experiment. -/
theorem input_law [DecidableEq L] (π : L → ℝ) (hx : ∀ j, proc V (X j))
    {H : Sheet D L n} (hH : valid V H) (k : Fin n → L) :
    (∑ g, rp (H g) (copies (weighted π X) k)) = ∏ i, π (k i) := by
  rw [iid]
  simp only [rp_smul, ← mul_sum, copies]
  rw [hH.2 _ (fun i => hx (k i)), mul_one]

#print axioms ensemble
#print axioms iid
#print axioms input_law
end QuantumLearning.ProcessReading
