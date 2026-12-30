import LearnBridgeWickCommute

/-!
# Partitioning the time triangle by the two insertion gaps of the word
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

def tiles (l : List (Stamp ι)) :=
  range (l.length+1) ×ˢ range (l.length+1)

def box (l : List (Stamp ι)) (a b : Slot ι) (k : ℕ × ℕ) :=
  region l a k.1 ×ˢ region l b k.2

theorem box_measurable (l : List (Stamp ι)) (a b : Slot ι) (k : ℕ × ℕ) :
    MeasurableSet (box l a b k) :=
  (region_measurable _ _ _).prod (region_measurable _ _ _)

omit [Fintype ι] in
theorem tiles_card (l : List (Stamp ι)) : (tiles l).card = (l.length+1)^2 := by
  rw [tiles,card_product,card_range,sq]

theorem tiles_partition (l : List (Stamp ι)) (a b : Slot ι)
    (F : Domain → ℂ) {z : Domain} (hz : z ∈ area) :
    ∑ k ∈ tiles l, (box l a b k).indicator F z = F z := by
  let i := cut (atTime a z.1) l
  let j := cut (atTime b z.2) l
  have hm : (i,j) ∈ tiles l := mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (cut_bound _ _)),
      mem_range.mpr (Nat.lt_succ_of_le (cut_bound _ _))⟩
  rw [sum_eq_single_of_mem (i,j) hm]
  · exact Set.indicator_of_mem (show z ∈ box l a b (i,j) from
      ⟨⟨hz.1.1,rfl⟩,⟨hz.1.2,rfl⟩⟩) _
  intro k _ h
  apply Set.indicator_of_notMem
  intro hk
  have h₁ : i = k.1 := hk.1.2
  have h₂ : j = k.2 := hk.2.2
  exact h (Prod.ext h₁.symm h₂.symm)

theorem tiles_integral (l : List (Stamp ι)) (a b : Slot ι)
    {F : Domain → ℂ} (hf : Integrable F law) :
    (∫ z, F z ∂law) = ∑ k ∈ tiles l, ∫ z in area ∩ box l a b k, F z := by
  have he (k) : (∫ z in area ∩ box l a b k, F z) =
      ∫ z, (box l a b k).indicator F z ∂law :=
    (setIntegral_indicator (box_measurable _ _ _ _)).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun k _ => hf.indicator (box_measurable l a b k))]
  exact integral_congr_ae ((ae_restrict_mem (triangle_measurable 0 1)).mono
    fun z hz => (tiles_partition l a b F hz).symm)

theorem tiles_bound (l : List (Stamp ι)) (a b : Slot ι)
    {F : Domain → ℂ} (hf : Integrable F law)
    (h : ∀ i j, ‖∫ z in area ∩ (region l a i ×ˢ region l b j), F z‖ ≤ C) :
    ‖∫ z, F z ∂law‖ ≤ ((l.length:ℝ)+1)^2 * C := by
  rw [tiles_integral l a b hf]
  exact (norm_sum_le _ _).trans
    ((sum_le_sum fun k _ => h k.1 k.2).trans_eq (by rw [sum_const,tiles_card,nsmul_eq_mul]; norm_cast))

#print axioms tiles_partition
#print axioms tiles_bound

end Wick
end QuantumLearning.Stationary
