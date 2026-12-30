import ReceiverDecisionSignLaw

/-!
# Coherent controls separated by arbitrary affine field evolutions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive AffineRun (E H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (E → H) → (E → E → ℝ) → Prop
  | start (u : H) (hu : ‖u‖ = 1) : AffineRun E H (fun _ => u) (fun _ _ => 0)
  | control {f c} (U : H →ₗᵢ[ℂ] H) (r : AffineRun E H f c) :
      AffineRun E H (fun x => U (f x)) c
  | expose (P : Segment E H) (hP : AffineDrive P) {c}
      (r : AffineRun E H (fun x => P.state x 0) c) :
      AffineRun E H (fun x => P.state x P.time) (fun x y => c x y + cost P x y)

variable {c : E → E → ℝ} {f : E → H}

theorem affine_run (r : AffineRun E H f c) : Run E H f c := by
  induction r with
  | start u hu => exact .start _ hu
  | control U _ ih => exact .control U ih
  | expose P _ _ ih => exact .expose P ih

theorem affine_lines (r : AffineRun E H f c) : onLines c := by
  induction r with
  | start u hu => exact fun _ _ _ _ => (mul_zero _).symm
  | control U _ ih => exact ih
  | expose P hP _ ih =>
    intro x h a b
    simp only [ih x h a b,mul_add]
    exact congrArg (_ + ·) (expense_lines hP P.time x h a b)

theorem affine_pos (r : AffineRun E H f c) (x y : E) : 0 ≤ c x y :=
  (norm_nonneg _).trans ((run_bound (affine_run r)).2 x y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem stop_partway {P : Segment E H} {t : ℝ} (ht : t ∈ Icc 0 P.time)
    (r : Run E H (fun z => P.state z 0) c) :
    Run E H (fun z => P.state z t) (fun x y => c x y + expense P t x y) := by
  let Q : Segment E H := {P with
    time := t
    duration := ht.1
    symmetry := fun x u hu => P.symmetry x u ⟨hu.1,hu.2.trans ht.2⟩
    solution := fun x u hu => P.solution x u ⟨hu.1,hu.2.trans ht.2⟩
    bound := fun x y u hu => P.bound x y u ⟨hu.1,hu.2.trans ht.2⟩}
  exact .expose Q r

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.affine_run
#print axioms QuantumLearning.Receiver.Decision.affine_lines
#print axioms QuantumLearning.Receiver.Decision.affine_pos
#print axioms QuantumLearning.Receiver.Decision.stop_partway

