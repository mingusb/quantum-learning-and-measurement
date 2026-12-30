import DustFieldSeries

/-!
# Cross terms of the barycentric pair expansion
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


variable {ι : Type*} [LinearOrder ι]

def mixed (s : Finset ι) (m x y : ι → ℂ) := ∑ i ∈ s, m i * x i * y i

def both (s : Finset ι) (m x y : ι → ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s,
    if i < j then m i * m j * (x i-x j) * (y i-y j) else 0

omit [LinearOrder ι] in
theorem polar (s : Finset ι) (m x y : ι → ℂ) :
    quad s m (x+y) = quad s m x + quad s m y + 2*mixed s m x y := by
  unfold quad mixed
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply]
  ring

theorem polar_pair (s : Finset ι) (m x y : ι → ℂ) :
    pairs s m (x+y) = pairs s m x + pairs s m y + 2*both s m x y := by
  unfold pairs both
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h,pair]
  ring

theorem cross_terms (s : Finset ι) (m x y : ι → ℂ)
    (hm : mass s m ≠ 0) (hx : dipole s m x = 0) (hy : dipole s m y = 0) :
    both s m x y = mass s m * mixed s m x y := by
  have h (f : ι → ℂ) (hf : dipole s m f = 0) :
      pairs s m f = quad s m f * mass s m :=
    ((eq_div_iff hm).mp (barycentre s m f hm hf)).symm
  have hz : dipole s m (x+y) = 0 := by
    simp only [dipole,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
    rw [hx,hy,zero_add]
  have he := h (x+y) hz
  rw [polar_pair,polar,h x hx,h y hy] at he
  linear_combination he/2

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.polar
#print axioms QuantumLearning.Receiver.Grain.Field.polar_pair
#print axioms QuantumLearning.Receiver.Grain.Field.cross_terms

