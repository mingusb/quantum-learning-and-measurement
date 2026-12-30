import ResetBridgeFringeProduct
import GuardedPhaseLaw

/-!
# The per-factor bound for any final readout
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {z u : ι → ℂ} {L : ι → ℝ}


variable {v : ℝ} {Z : ι → Mat Wire} {Ω : Type} [Fintype Ω] {E : Ω → Mat Q}

theorem each (hv : Valid v) (hZ : ∀ i, cross channelSpace (Z i))
    (he : ∀ y, (E y).PosSemidef) (ht : ∑ y, E y = 1) :
    √(protectedInfo (fun _ => v) (fun _ => 1) Z E) ≤
      v/√(1-v^2) * ∑ i, min (√(1-v^2)) (√(1-‖multiplier v (Z i)‖^2)) *
        ∏ j ∈ univ.erase i, ‖multiplier v (Z j)‖ := by
  have hc (i : ι) : Controls (multiplier v (Z i)) (velocity v (Z i)) (localRate v (Z i)) :=
    controls_of_value (multiplier_le hv (hZ i)) (frozen hv (hZ i)) (local_bound hv (hZ i))
  have h := readout (fun i => multiplier_le hv (hZ i))
    (fun i => rate_nonneg hv (Z i)) hc he ht
  simpa only [protectedInfo,coherence,slope,velocities,one_smul,velocity,total,localRate,
    Finset.mul_sum,mul_assoc] using h

theorem unit_product (hv : Valid v) (hZ : ∀ i, cross channelSpace (Z i))
    (hz : ∀ i, ‖multiplier v (Z i)‖ = 1) (E : Ω → Mat Q) :
    protectedInfo (fun _ => v) (fun _ => 1) Z E = 0 := by
  have hu (i : ι) : (phaseDerivative v * Z i).trace = 0 := frozen hv (hZ i) (hz i)
  simp only [protectedInfo,slope,velocities,one_smul,productSlope,hu,mul_zero,
    Finset.sum_const_zero,zero_measurement]

end QuantumLearning.GuardedPhase.Fringe

#print axioms QuantumLearning.GuardedPhase.Fringe.each
#print axioms QuantumLearning.GuardedPhase.Fringe.unit_product
