import ReceiverDecisionSignPartial

/-!
# The part unchanged by reversal of a signal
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

def bend (p m o : H) := p + m - (o+o)

theorem expand_velocity {K J W : H →ₗ[ℂ] H}
    (h : ∀ z, J z + W z = K z + K z) (p m o : H) :
    bend (velocity J p) (velocity W m) (velocity K o) =
      velocity K (bend p m o) + (-Complex.I) • (J (p-m) - K (p-m)) := by
  have hm : W m = K m + K m - J m := by rw [← h]; abel
  simp only [bend,velocity,map_sub,map_add,hm,smul_sub,smul_add]
  abel

theorem bend_speed {P : Segment E H} (hP : AffineDrive P) (x h : E)
    {t : ℝ} (ht : t ∈ Icc 0 P.time) (p m o : H) :
    ⟪bend p m o,bend (velocity (P.energy (x+h) t) p) (velocity (P.energy (x-h) t) m)
      (velocity (P.energy x t) o)⟫ ≤
      ‖bend p m o‖ * (P.rate (x+h) x t * ‖p-m‖) := by
  rw [expand_velocity (hP.mid x h t),inner_add_right,
    radial_zero (P.symmetry x t ht),zero_add]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact mul_le_mul_of_nonneg_left (energy_bound P _ _ _ ht _) (norm_nonneg _)

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.expand_velocity
#print axioms QuantumLearning.Receiver.Decision.bend_speed

