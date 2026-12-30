import ReceiverDecisionEvolution

/-!
# A coherent interrogation, allowing arbitrary common controls
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal

theorem constant_norm {f : ℝ → H} {K : ℝ → H →ₗ[ℂ] H} {T : ℝ}
    (hK : ∀ t ∈ Icc 0 T, (K t).IsSymmetric)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (velocity (K t) (f t)) t)
    {u : ℝ} (hu : u ∈ Icc 0 T) : ‖f u‖ = ‖f 0‖ := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 u) :
      HasDerivAt (fun x => ‖f x‖^2) ((fun _ : ℝ => (0:ℝ)) t) t := by
    rw [uIcc_of_le hu.1] at ht
    have hm : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hu.2⟩
    simpa only [radial_zero (hK t hm),mul_zero] using (hf t hm).norm_sq
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp h.symm)

variable {E : Type*}

structure Segment (E H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  time : ℝ
  duration : 0 ≤ time
  energy : E → ℝ → H →ₗ[ℂ] H
  symmetry : ∀ x, ∀ t ∈ Icc 0 time, (energy x t).IsSymmetric
  state : E → ℝ → H
  solution : ∀ x, ∀ t ∈ Icc 0 time, HasDerivAt (state x)
    (velocity (energy x t) (state x t)) t
  rate : E → E → ℝ → ℝ
  smooth : ∀ x y, Continuous (rate x y)
  bound : ∀ x y, ∀ t ∈ Icc 0 time, ∀ v : H, ‖v‖ = 1 →
    ‖energy x t v - energy y t v‖ ≤ rate x y t

def cost (P : Segment E H) (x y : E) : ℝ := ∫ t in (0:ℝ)..P.time, P.rate x y t

theorem segment_bound (P : Segment E H) (x y : E) (hu : ‖P.state y 0‖ = 1) :
    ‖P.state x P.time - P.state y P.time‖ ≤
      ‖P.state x 0-P.state y 0‖ + cost P x y :=
  hamiltonian_distance P.duration (P.smooth x y) (P.symmetry x)
    (P.solution x) (P.solution y) (fun t ht =>
      P.bound x y t ht _ ((constant_norm (P.symmetry y) (P.solution y) ht).trans hu))

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.constant_norm
#print axioms QuantumLearning.Receiver.Decision.segment_bound

