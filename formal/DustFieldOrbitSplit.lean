import DustFieldRecentre

/-!
# The Jacobi term for the fourth derivative at one epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

variable {ι : Type*}

def fourth (z v a j w : ℂ) : ℂ := z*w + 4*v*j + 3*a^2

def totalTide (s : Finset ι) (m z v a j w : ι → ℂ) :=
  ∑ i ∈ s, m i * fourth (z i) (v i) (a i) (j i) (w i)

def innerTide (s : Finset ι) (m z v a j w : ι → ℂ) :=
  totalTide s m (aboutCentre s m z) (aboutCentre s m v) (aboutCentre s m a)
    (aboutCentre s m j) (aboutCentre s m w)

lemma total_mixed (s : Finset ι) (m z v a j w : ι → ℂ) :
    totalTide s m z v a j w =
      mixed s m z w + 4 * mixed s m v j + 3 * mixed s m a a := by
  unfold totalTide fourth mixed
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma inner_mixed (s : Finset ι) (m z v a j w : ι → ℂ) :
    innerTide s m z v a j w =
      internalProduct s m z w + 4 * internalProduct s m v j + 3 * internalProduct s m a a :=
  total_mixed s m _ _ _ _ _

theorem remove_fourth [DecidableEq ι] (s : Finset ι) (m z v a j w : ι → ℂ) (k : ι)
    (hk : k ∉ s) (hm : mass s m ≠ 0)
    (hz : dipole (insert k s) m z = 0) (hv : dipole (insert k s) m v = 0)
    (ha : dipole (insert k s) m a = 0) (hj : dipole (insert k s) m j = 0)
    (hw : dipole (insert k s) m w = 0) :
    totalTide (insert k s) m z v a j w =
      innerTide s m z v a j w + m k * mass (insert k s) m / mass s m *
        fourth (z k) (v k) (a k) (j k) (w k) := by
  rw [total_mixed,inner_mixed,remove_mixed s m z w k hk hm hz hw,
    remove_mixed s m v j k hk hm hv hj,remove_mixed s m a a k hk hm ha ha]
  unfold fourth
  ring

/-- Resolve a system about its barycentre with the same epoch for every body. -/
theorem resolve_system (s : Finset ι) (m z v a j w : ι → ℂ) (hm : mass s m ≠ 0) :
    totalTide s m z v a j w = innerTide s m z v a j w + mass s m *
      fourth (dipole s m z / mass s m) (dipole s m v / mass s m)
        (dipole s m a / mass s m) (dipole s m j / mass s m) (dipole s m w / mass s m) := by
  rw [total_mixed,inner_mixed,internal_formula _ _ _ _ hm,internal_formula _ _ _ _ hm,
    internal_formula _ _ _ _ hm]
  unfold fourth
  field_simp
  ring

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.total_mixed
#print axioms QuantumLearning.Receiver.Grain.Field.inner_mixed
#print axioms QuantumLearning.Receiver.Grain.Field.remove_fourth
#print axioms QuantumLearning.Receiver.Grain.Field.resolve_system

