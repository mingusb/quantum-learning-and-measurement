import StopBridgeCapacitySharp
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {m : ℕ} {f : Θ → Mat D} {X : Θ → Mat A} {ρ : Mat A}
  {C : Operation (Entry D A) A} {M : Ω → Mat A} {P : Ω → Θ → ℝ}
/-- The same deterministic slot circuit at every call. Its entire
inter-call output consists of the p+1 dimensional register. -/
def loop (f : Θ → Mat D) (C : Operation (Entry D A) A) (X : Θ → Mat A) (m : ℕ) :=
  (fun Z => evaluated f Z C)^[m] X

def FixedRegister (f : Θ → Mat D) (m p : ℕ) (P : Ω → Θ → ℝ) : Prop :=
  ∃ (ρ : Mat (Direction p)) (C : Operation (Entry D (Direction p)) (Direction p))
    (M : Ω → Mat (Direction p)),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ Normalized (fun _ : Unit => C) ∧ POVM M ∧
    ∀ y θ, P y θ = rp (M y) (loop f C (fun _ => ρ) m θ)

theorem loop_plan (hc : Normalized (fun _ : Unit => C)) (hm : POVM M)
    (hk : ∀ k ∈ ks, Fintype.card A ≤ k+1) (ha : Nonempty A) :
    Plan f Ω ks X (fun y θ => rp (M y) (loop f C X (ks.length+1) θ)) := by
  have he (Q : Ω → Θ → ℝ) : marginal (fun _ : Unit => Q) = Q := by
    funext y θ
    rw [marginal,Fintype.sum_unique]
  induction ks generalizing X with
  | nil =>
    have h : Suffix f Ω [] (evaluated f X C)
        (fun y θ => rp (M y) (evaluated f X C θ)) := by
      rw [Suffix,ite_eq_left rfl]
      exact ⟨M,hm,rfl⟩
    simpa only [he,loop,List.length_nil,zero_add,
      Function.iterate_one] using Suffix.last hc (fun _ : Unit => h)
  | cons k ks ih =>
    have h := ih (X:=evaluated f X C) (fun j hj => hk j (List.mem_cons_of_mem _ hj))
    have h' := Plan.step_width (k:=k) (T:=fun _ : Unit => C) hc
      (fun _ => hk _ List.mem_cons_self) (fun _ => ha) (fun _ => h)
    rw [he] at h'
    rw [List.length_cons,loop,Function.iterate_succ_apply]
    exact h'

theorem FixedRegister.physical (h : FixedRegister f (ks.length+1) p P)
    (hk : ∀ k ∈ ks, p ≤ k) : Physical f ks P := by
  obtain ⟨ρ,C,M,hρ,ht,hc,hm,he⟩ := h
  rw [show P = _ from funext fun y => funext (he y)]
  refine ⟨_,_,_,ρ,hρ,ht,(loop_plan hc hm ?_ ⟨none⟩).program⟩
  intro k h
  simpa [Direction] using hk k h

#print axioms loop_plan
#print axioms FixedRegister.physical
end Phase.MemorySchedule.Capacity
