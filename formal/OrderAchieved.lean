import OrderTrace
import OrderParallelLDL
import OrderFixedLDL
import OrderJointLDL

/-!
# Three attained information values from exact scores
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 2300000

open Metrology

def parallelJ : ℚ := 20073370441200006771/9498132544294400000

theorem parallel_verified : Velocity parallelF parallelV parallelL parallelG :=
  ⟨parallel_pd, parallel_transport, parallel_derivative, parallel_skew, parallel_cost⟩

theorem parallel_trace : tr8 parallelF parallelG = parallelJ := by decide +kernel

theorem parallel_lower :
    ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC parallelF ∧
      oneFisher H phaseState phaseDerivative = (parallelJ : ℝ) ∧
      2113401/1000000 < oneFisher H phaseState phaseDerivative := by
  obtain ⟨H,h₁,h₂,h₃⟩ := scored parallel_verified parallelJ parallel_trace
  refine ⟨H,h₁,h₂,h₃,?_⟩
  rw [h₃]
  have hk : (2113401/1000000 : ℚ) < parallelJ := by decide +kernel
  have h := (Rat.cast_lt (K:=ℝ)).mpr hk
  push_cast at h
  exact h

def fixedJ : ℚ := 11399951026127982694922426053422738063/5234460607013328589809964856161280000

theorem fixed_verified : Velocity fixedF fixedV fixedL fixedG :=
  ⟨fixed_pd, fixed_transport, fixed_derivative, fixed_skew, fixed_cost⟩

theorem fixed_trace : tr8 fixedF fixedG = fixedJ := by decide +kernel

theorem fixed_lower :
    ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC fixedF ∧
      oneFisher H phaseState phaseDerivative = (fixedJ : ℝ) ∧
      435573/200000 < oneFisher H phaseState phaseDerivative := by
  obtain ⟨H,h₁,h₂,h₃⟩ := scored fixed_verified fixedJ fixed_trace
  refine ⟨H,h₁,h₂,h₃,?_⟩
  rw [h₃]
  have hk : (435573/200000 : ℚ) < fixedJ := by decide +kernel
  have h := (Rat.cast_lt (K:=ℝ)).mpr hk
  push_cast at h
  exact h

def jointJ : ℚ := 115871567007206722628542958041602861459/52970822222884697142035389815455200000

theorem joint_verified : Velocity jointF jointV jointL jointG :=
  ⟨joint_pd, joint_transport, joint_derivative, joint_skew, joint_cost⟩

theorem joint_trace : tr8 jointF jointG = jointJ := by decide +kernel

theorem joint_lower :
    ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC jointF ∧
      oneFisher H phaseState phaseDerivative = (jointJ : ℝ) ∧
      109373/50000 < oneFisher H phaseState phaseDerivative := by
  obtain ⟨H,h₁,h₂,h₃⟩ := scored joint_verified jointJ joint_trace
  refine ⟨H,h₁,h₂,h₃,?_⟩
  rw [h₃]
  have hk : (109373/50000 : ℚ) < jointJ := by decide +kernel
  have h := (Rat.cast_lt (K:=ℝ)).mpr hk
  push_cast at h
  exact h

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.parallel_verified
#print axioms Phase.ThreeCalls.parallel_trace
#print axioms Phase.ThreeCalls.parallel_lower
#print axioms Phase.ThreeCalls.fixed_verified
#print axioms Phase.ThreeCalls.fixed_trace
#print axioms Phase.ThreeCalls.fixed_lower
#print axioms Phase.ThreeCalls.joint_verified
#print axioms Phase.ThreeCalls.joint_trace
#print axioms Phase.ThreeCalls.joint_lower

