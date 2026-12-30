import LearnBridgeTriangleSplit

/-!
# Controlling triangular and corner contributions at one scale
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}
variable {F : ℝ → ℂ} {M : ℝ}
variable {θ : ℝ}
variable [CompleteSpace E]

structure Data (F : ℝ → ℂ) (f g : ℝ → E) (p : ℕ) (d M : ℝ) : Prop where
  hp : 1 ≤ p
  hd : 0 < d
  hf : Test time f 1
  hg : Test time g 1
  series : ∃ q, Expansion F q M ∧ Price p d q

namespace Data

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
theorem nonneg (h : Data F f g p d M) : 0 ≤ M := by
  obtain ⟨q,hF,-⟩ := h.series
  exact hF.nonneg

variable (h : Data F f g p d M)

include h

theorem box (hu : 0 < u) (hx : 0 ≤ x) (hy : x ≤ y) (hys : y ≤ s)
    (hs : s ≤ t) (ht : t ≤ 1) (hi : t-s ≤ u^p) (hj : y-x ≤ u^p) (hr : t-x < 1) :
    cost F f g (Set.Ico s t ×ˢ Set.Ico x y) ≤ 3*d*u*u^p / (1-(t-x)) := by
  have ho : Ordered (Set.Ico s t) (Set.Ico x y) s (t-s) (s-x) := by
    refine ⟨fun z hz => ⟨sub_nonneg.mpr hz.1,sub_le_sub_right hz.2.le s⟩,
      fun z hz => ⟨sub_nonneg.mpr (hz.2.le.trans hys),sub_le_sub_left hz.1 s⟩,
      sub_nonneg.mpr hs,sub_nonneg.mpr (hy.trans hys),by linarith⟩
  have ha := restrict h.hf measurableSet_Ico
    (Set.Ico_subset_Ico (hx.trans (hy.trans hys)) ht)
  have hb := restrict h.hg measurableSet_Ico
    (Set.Ico_subset_Ico hx (hys.trans (hs.trans ht)))
  obtain ⟨q,hF,hq⟩ := h.series
  have hc := ho.rectangle hF h.hp h.hd hu hq ha hb
    (by rw [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hs)]; exact hi)
    (by rw [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hy)]; exact hj)
  rw [mul_one,mul_one,sub_add_sub_cancel] at hc
  exact hc

omit [CompleteSpace E] in
theorem triangle_initial (hx : 0 ≤ x) (hy : x ≤ y) (ht : y ≤ 1) :
    cost F f g (triangle x y) ≤ M * (y-x)^2 := by
  obtain ⟨q,hF,-⟩ := h.series
  have hs : Set.Ico x y ⊆ time := Set.Ico_subset_Ico hx ht
  refine (cost_trivial hF h.hf h.hg measurableSet_Ico hs measurableSet_Ico hs
    (show triangle x y ⊆ _ from Set.inter_subset_left)).trans_eq ?_
  rw [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hy),sq,mul_assoc]

omit [CompleteSpace E] in
theorem corner_initial (hr : 0 ≤ r) (ht : r ≤ 1) :
    cost F f g (corner r) ≤ M * r^2 := by
  obtain ⟨q,hF,-⟩ := h.series
  have hi : Set.Ico (1-r) 1 ⊆ time := Set.Ico_subset_Ico (sub_nonneg.mpr ht) le_rfl
  have hj : Set.Ico (0:ℝ) r ⊆ time := Set.Ico_subset_Ico le_rfl ht
  refine (cost_trivial hF h.hf h.hg measurableSet_Ico hi measurableSet_Ico hj
    (show corner r ⊆ _ from le_rfl)).trans_eq ?_
  rw [Real.volume_real_Ico,Real.volume_real_Ico,sub_sub_cancel,sub_zero,max_eq_left hr,sq,mul_assoc]

#print axioms box
#print axioms triangle_initial
#print axioms corner_initial

end Data
end Dual
end QuantumLearning.Stationary
