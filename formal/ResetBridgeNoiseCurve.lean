import ResetBridgeNoisePure
import StopBridgeSLD

/-!
# Ordinary parameter law for a pure input and a spectator
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


def Visible (v : ℝ) := 0 ≤ v ∧ v ≤ 1

theorem visible (hv : Valid v) : Visible v := ⟨hv.1.le,hv.2.le⟩

theorem Visible.square (hv : Visible v) : v^2 ≤ 1 := by
  nlinarith only [hv.1,hv.2]

theorem Visible.nominal (hv : Visible v) : proc channelSpace (channel v) :=
  channel_proc_of_sq (on_circle hv.square)

theorem Visible.trial (hv : Visible v) (t : ℝ) : proc channelSpace (phaseAt v 1 t) := by
  rw [phaseAt_exp]
  apply disk_proc
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_of_nonneg hv.1,mul_one]
  exact hv.2

namespace Pure
variable {R : Type} [Fintype R] (x : Q × R → ℂ)

def curve (v t : ℝ) := Block.Last.channel (phaseAt v 1 t) (vecMulVec x (star x))
def slope (v : ℝ) := Block.Last.channel (phaseDerivative v) (vecMulVec x (star x))

omit [Fintype R] in
theorem zero (v : ℝ) :
    curve x v 0 = Block.Last.channel (channel v) (vecMulVec x (star x)) := by
  rw [curve,phaseAt_zero]

theorem mass (hv : Visible v) (ht : (vecMulVec x (star x)).trace = 1) (t : ℝ) :
    (curve x v t).trace = 1 := by
  have hc : Block.Last.Device (phaseAt v 1 t) := Reset.Testing.Diamond.device.mp (hv.trial t)
  exact (Block.Last.channel_tp _ hc _).trans ht

variable [DecidableEq R]

def map : Mat Wire →L[ℝ] Mat (Q × R) := LinearMap.toContinuousLinearMap {
  toFun := fun X => Block.Last.channel X (vecMulVec x (star x))
  map_add' := by
    intro A B
    ext i j
    simp [Block.Last.channel,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' := fun c A => Reset.Testing.Diamond.scale c A _ }

theorem derivative (v : ℝ) : HasDerivAt (curve x v) (slope x v) 0 := by
  have he := (map x).hasFDerivAt.comp_hasDerivAt 0 (phaseAt_derivative v 1)
  rw [one_smul] at he
  exact he

theorem regular (hv : Visible v) : StopBridge.Regular (curve x v) := by
  refine ⟨fun t => ?_,(derivative x v).differentiableAt⟩
  exact nonneg_iff_posSemidef.mp (Block.Last.channel_positive (hv.trial t).1.nonneg
    (posSemidef_vecMulVec_self_star _).nonneg)

end Pure
end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Pure.derivative
#print axioms QuantumLearning.GuardedPhase.Visibility.Pure.regular
