import DustFieldSum

/-!
# Two ways to remove the centre of mass
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


variable {ι : Type*}

def mass (s : Finset ι) (m : ι → ℂ) := ∑ i ∈ s, m i
def dipole (s : Finset ι) (m z : ι → ℂ) := ∑ i ∈ s, m i * z i
def quad (s : Finset ι) (m z : ι → ℂ) := ∑ i ∈ s, m i * (z i)^2
def pair (m z : ι → ℂ) (i j : ι) := m i * m j * (z i-z j)^2

theorem split_origin (s : Finset ι) (m z : ι → ℂ) (a : ℂ) :
    quad s m (fun i => z i-a) = quad s m z - 2*a*dipole s m z + a^2*mass s m := by
  unfold quad dipole mass
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem split_dipole (s : Finset ι) (m z : ι → ℂ) (a : ℂ) :
    dipole s m (fun i => z i-a) = dipole s m z - a*mass s m := by
  unfold dipole mass
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pair_total (s : Finset ι) (m z : ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, pair m z i j) =
      2*(mass s m*quad s m z - dipole s m z ^2) := by
  have hr (i : ι) : (∑ j ∈ s, pair m z i j) =
      m i * (quad s m z - 2*z i*dipole s m z + z i ^2*mass s m) := by
    rw [← split_origin]
    unfold quad
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold pair
    ring
  have hp : (fun i => m i * (quad s m z - 2*z i*dipole s m z + z i ^2*mass s m)) =
      (fun i => m i * quad s m z - (m i*z i)*(2*dipole s m z) +
        (m i*z i^2)*mass s m) := by funext i; ring
  simp only [hr]
  change (∑ i ∈ s, (fun i => m i * (quad s m z - 2*z i*dipole s m z + z i ^2*mass s m)) i) = _
  rw [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← Finset.sum_mul]
  unfold quad mass dipole
  ring

theorem centered_pairs (s : Finset ι) (m z : ι → ℂ) (h : mass s m ≠ 0) :
    quad s m (fun i => z i-dipole s m z / mass s m) =
      (∑ i ∈ s, ∑ j ∈ s, pair m z i j)/(2*mass s m) := by
  rw [pair_total,split_origin]
  field_simp
  ring

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.split_origin
#print axioms QuantumLearning.Receiver.Grain.Field.split_dipole
#print axioms QuantumLearning.Receiver.Grain.Field.pair_total
#print axioms QuantumLearning.Receiver.Grain.Field.centered_pairs

