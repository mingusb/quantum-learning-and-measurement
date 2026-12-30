import DustFieldBalance

/-!
# The source terms computed from positions and velocities agree at one epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


variable {ι : Type*} [LinearOrder ι]

def directionsAt (x : ι → XYZ) (b : Basis) (t : ℝ) (i : ι) := project b (x i) t

theorem two_calculations (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ)
    (b : Basis) (t c D : ℝ) (hm : mass s (fun i => (m i:ℂ)) ≠ 0)
    (hz : dipole s (fun i => (m i:ℂ)) (directionsAt x b t) = 0)
    (hv : dipole s (fun i => (m i:ℂ)) (directionsAt v b t) = 0) :
    sourceAt b s m x v c D field t =
      pairTide s (fun i => (m i:ℂ)) (directionsAt x b t) (directionsAt v b t)
        (directionsAt (planets s m x) b t) (directionsAt (rates s m x v) b t)
        (directionsAt (changes s m x v) b t) / ((c:ℂ)^4*D) := by
  have ha : dipole s (fun i => (m i:ℂ)) (directionsAt (planets s m x) b t) = 0 :=
    projected_balance s m x b t
  rw [agreement _ _ _ _ _ _ _ hm hz hv ha,div_eq_mul_inv,Finset.sum_mul]
  unfold sourceAt collect
  apply Finset.sum_congr rfl
  intro i _
  simp only [field,skyPath,coefficients,directionsAt]
  ring

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.two_calculations

