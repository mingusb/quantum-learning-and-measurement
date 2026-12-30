import StopBridgeArcLimit
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

variable {L T : ℝ → ℝ≥0∞} {g' u : ℝ → ℝ}

theorem weighted_mono (hh : L ≤ᵐ[angles] T) : weighted L ≤ weighted T := by
  refine lintegral_mono_ae ?_
  filter_upwards [hh] with t ht
  exact mul_le_mul' le_rfl ht

theorem approached_mono (r : ℝ) (hh : L ≤ᵐ[angles] T) :
    approached L r ≤ approached T r := by
  refine lintegral_mono_ae ?_
  filter_upwards [hh] with t ht
  exact mul_le_mul' le_rfl ht

theorem weighted_upper (hl : AEMeasurable L angles) (hu : Tendsto u (𝓝[<] 1) (𝓝 a))
    (hb : ∀ᶠ r in 𝓝[<] 1, approached L r ≤ ENNReal.ofReal (u r)) :
    weighted L ≤ ENNReal.ofReal a :=
  (weighted_fatou hl).trans ((liminf_le_liminf hb).trans_eq (ENNReal.tendsto_ofReal hu).liminf_eq)

theorem scaled_radial (hr : band r) (hz : ∀ t, gap t = 0 → L t = 0) :
    ENNReal.ofReal (2*r / (1+r)) * approached L r ≤ weighted L := by
  rw [approached,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rcases (gap_nonneg t).eq_or_lt with ht | ht
  · simp [hz t ht.symm]
  have hp := hr.1
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (radial_lower hr ht)) le_rfl

theorem scale_tendsto : Tendsto (fun r : ℝ => 2*r / (1+r)) (𝓝[<] 1) (𝓝 1) := by
  have ht : ContinuousAt (fun r : ℝ => 2*r / (1+r)) 1 := by
    fun_prop (disch := norm_num)
  simpa [show (1:ℝ)+1=2 from by norm_num] using (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))

theorem weighted_lower (hz : ∀ t, gap t = 0 → L t = 0) (hu : Tendsto u (𝓝[<] 1) (𝓝 a))
    (hb : ∀ᶠ r in 𝓝[<] 1, ENNReal.ofReal (u r) ≤ approached L r) :
    ENNReal.ofReal a ≤ weighted L := by
  have hh := scale_tendsto.mul hu
  rw [one_mul] at hh
  refine le_of_tendsto (ENNReal.tendsto_ofReal hh) ?_
  filter_upwards [band_eventual,hb] with r hr h
  have hp := hr.1
  rw [ENNReal.ofReal_mul (by positivity)]
  exact (mul_le_mul' le_rfl h).trans (scaled_radial hr hz)

theorem approached_integral (hr : band r) (hg : 0 ≤ᵐ[angles] g')
    (hi : Integrable (fun t => radial r t * g' t) angles) :
    approached (fun t => ENNReal.ofReal (g' t)) r =
      ENNReal.ofReal (∫ t, radial r t * g' t ∂angles) := by
  have hn : 0 ≤ᵐ[angles] fun t => radial r t * g' t := by
    filter_upwards [hg] with t ht
    exact mul_nonneg (radial_nonneg hr t) ht
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  simp only [approached,ENNReal.ofReal_mul (radial_nonneg hr _)]

#print axioms weighted_upper
#print axioms weighted_lower
#print axioms approached_integral
end Phase.Certification.Integrated
