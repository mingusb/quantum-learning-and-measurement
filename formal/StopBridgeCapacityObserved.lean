import StopBridgeCapacityLast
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
variable {H : Type} [Fintype H] {I : H → Type} [∀ h, Fintype (I h)]
  {X : H → Params p → Ket A}
variable {u : List ℕ} {P : H → Ω → Params p → ℝ}
theorem observe (hx : Scheduled p u X)
    (hp : ∀ h, Plan (Star.U p) Ω ks (state ∘ X h) (P h)) :
    Observed (u ++ ks) (marginal P) := by
  induction ks generalizing u H A with
  | nil => rw [List.append_nil]; exact observe_last hx hp
  | cons k ks ih =>
    obtain ⟨K,hK,Y,Q,hy,hq,he⟩ := observe_step hx hp
    rw [he]
    simpa only [List.append_assoc,List.singleton_append] using ih hy hq

omit [DecidableEq A] in
theorem mixed {ρ : Mat A} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ x : A → Ket A, ρ = ∑ i, state (x i) ∧ ∑ i, ‖x i‖^2 = 1 := by
  classical
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hM
  let x (i : A) : Ket A := WithLp.toLp 2 (fun a => M a i)
  have he : ρ = ∑ i, state (x i) := by
    ext i j
    rw [hM,Matrix.mul_apply,Matrix.sum_apply]
    rfl
  refine ⟨x,he,?_⟩
  simp only [← state_trace,← Complex.re_sum,← Matrix.trace_sum,← he,ht,Complex.one_re]

def Feasible (f : Θ → Mat D) (ks : List ℕ) (P : Ω → Θ → ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (ρ : Mat A),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ Plan f Ω ks (fun _ => ρ) P

theorem Feasible.observed {P : Ω → Params p → ℝ} (h : Feasible (Star.U p) ks P) :
    Observed ks P := by
  obtain ⟨A,_,_,ρ,hρ,ht,hp⟩ := h
  obtain ⟨x,he,hm⟩ := mixed hρ ht
  obtain ⟨Q,hq,rfl⟩ := hp.split (fun i _ => state (x i)) (fun _ => he)
  exact observe (Scheduled.start x hm) hq

#print axioms observe
#print axioms mixed
#print axioms Feasible.observed
end Phase.MemorySchedule.Capacity
