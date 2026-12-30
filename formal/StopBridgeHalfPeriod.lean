import StopBridgeHalfDomain
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

variable {G : ℝ → ℝ≥0∞} {H : ℂ → ℝ≥0∞}

def segmentIntegral (a b : ℝ) (G : ℝ → ℝ≥0∞) := ∫⁻ t in Set.Icc a b, G t

def field (H : ℂ → ℝ≥0∞) (t : ℝ) :=
  ENNReal.ofReal (density t) * H (halfMap (circle t))

theorem split (G : ℝ → ℝ≥0∞) (ha : a ≤ t) (hb : t ≤ b) :
    segmentIntegral a b G = segmentIntegral a t G + segmentIntegral t b G := by
  simp only [segmentIntegral,← restrict_Ioc_eq_restrict_Icc]
  rw [← Set.Ioc_union_Ioc_eq_Ioc ha hb,lintegral_union measurableSet_Ioc]
  exact Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))

theorem shifted (h : ∀ t, G (t+2*π) = G t) (ha : a ≤ b) :
    segmentIntegral (a+2*π) (b+2*π) G = segmentIntegral a b G := by
  let g := fun t : ℝ => t + 2*π
  have he : g '' Set.Icc a b = Set.Icc (a+2*π) (b+2*π) := by
    apply range_line a b ha g
    · unfold g;fun_prop
    exact fun _ _ _ _ ht => add_le_add_left ht _
  have hd (t : ℝ) : HasDerivAt g 1 t := (hasDerivAt_id' t).add_const _
  have hi : Set.InjOn g (Set.Icc a b) := fun _ _ _ _ hh => add_right_cancel hh
  rw [segmentIntegral,← he,lintegral_image_eq_lintegral_abs_deriv_mul
    (f':=fun _ => 1) measurableSet_Icc (fun t _ => (hd t).hasDerivWithinAt) hi]
  simp only [abs_one,ENNReal.ofReal_one,one_mul,g,h,segmentIntegral]

theorem rotate (h : ∀ t, G (t+2*π) = G t) :
    ∫⁻ t, G t ∂angles =
      segmentIntegral (-π/2) (π/2) G + segmentIntegral (π/2) (3*π/2) G := by
  rw [angles,restrict_Ioc_eq_restrict_Icc,← segmentIntegral,
    split G (show 0 ≤ 3*π/2 by positivity) (by linarith [pi_pos]),
    ← split G (show -π/2 ≤ π/2 by linarith [pi_pos]) (show π/2 ≤ 3*π/2 by linarith [pi_pos]),
    split G (show -π/2 ≤ 0 by linarith [pi_pos]) (show 0 ≤ 3*π/2 by positivity),
    ← shifted h (show -π/2 ≤ 0 by linarith [pi_pos]),zero_add,show -π/2+2*π=3*π/2 by ring,
    add_comm]

theorem field_periodic (H : ℂ → ℝ≥0∞) (t : ℝ) : field H (t+2*π) = field H t := by
  rw [field,field,circle_periodic,density,density,gap,gap,cos_add_two_pi]

#print axioms split
#print axioms shifted
#print axioms rotate
end Local
end Phase.Certification.Integrated
