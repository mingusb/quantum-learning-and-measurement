import ReceiverDecisionKeep
import ReceiverDecisionSignEarth

/-!
# Affine signals with a separate state space after each measurement
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive LinearHistory (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    {H : Type u} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
      (E → H) → (E → E → ℝ) → Prop
  | start {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (v : H) (hv : ‖v‖ = 1) : LinearHistory E (fun _ => v) (fun _ _ => 0)
  | control {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      {f : E → H} {c} (V : H →ₗᵢ[ℂ] F) (r : LinearHistory E f c) :
      LinearHistory E (fun x => V (f x)) c
  | expose {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (P : Segment E H) (hP : AffineDrive P) {c}
      (r : LinearHistory E (fun x => P.state x 0) c) :
      LinearHistory E (fun x => P.state x P.time) (fun x y => c x y + cost P x y)

variable {c : E → E → ℝ} {f : E → H}

theorem unrestricted (r : LinearHistory E f c) : History E f c := by
  induction r with
  | start u hu => exact .start _ hu
  | control U _ ih => exact .move U ih
  | expose P _ _ ih => exact .field P ih

theorem linear_cost (r : LinearHistory E f c) : onLines c := by
  induction r with
  | start u hu => exact fun _ _ _ _ => (mul_zero _).symm
  | control U _ ih => exact ih
  | expose P hP _ ih =>
    intro x h a b
    simp only [ih x h a b,mul_add]
    exact congrArg (_ + ·) (expense_lines hP P.time x h a b)

theorem cost_nonneg (r : LinearHistory E f c) (x y : E) : 0 ≤ c x y :=
  (norm_nonneg _).trans ((history_bound (unrestricted r)).2 x y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem partial_record {P : Segment E H} {t : ℝ} (ht : t ∈ Icc 0 P.time)
    (r : History E (fun z => P.state z 0) c) :
    History E (fun z => P.state z t) (fun x y => c x y + expense P t x y) := by
  let Q : Segment E H := {P with
    time := t
    duration := ht.1
    symmetry := fun x u hu => P.symmetry x u ⟨hu.1,hu.2.trans ht.2⟩
    solution := fun x u hu => P.solution x u ⟨hu.1,hu.2.trans ht.2⟩
    bound := fun x y u hu => P.bound x y u ⟨hu.1,hu.2.trans ht.2⟩}
  exact .field Q r

theorem retained_affine (r : AffineRun E H f c) : LinearHistory E f c := by
  induction r with
  | start u hu => exact .start u hu
  | control U _ ih => exact .control U ih
  | expose P hP _ ih => exact .expose P hP ih

end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.unrestricted
#print axioms QuantumLearning.Receiver.Decision.Confined.linear_cost
#print axioms QuantumLearning.Receiver.Decision.Confined.cost_nonneg
#print axioms QuantumLearning.Receiver.Decision.Confined.partial_record
#print axioms QuantumLearning.Receiver.Decision.Confined.retained_affine

