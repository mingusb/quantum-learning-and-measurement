import LearnBridgeWindowPrice

/-!
# Pulling a scalar residual back to the time square
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dual
namespace Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℕ} {a b M d u : ℝ} {F U : ℝ → ℂ} {f g : ℝ → E}
    {q r : ℤ → ℂ} {s : Finset ℤ}

theorem finite_square : volume (time ×ˢ time) ≠ ∞ := by
  change (volume.prod volume) _ ≠ ∞
  rw [Measure.prod_prod]
  simp [time,Real.volume_Ico]

theorem lag_int (h : Bounded F) :
    IntegrableOn (fun z : ℝ × ℝ => ‖F (z.1-z.2)‖) (time ×ˢ time) := by
  obtain ⟨M,hM⟩ := h.limited
  refine (integrableOn_const (C := M) finite_square).mono'
    (h.measurable.comp (measurable_fst.sub measurable_snd)).norm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with z hz
  exact (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hM _ (lag_inside hz.1 hz.2))

theorem lag_energy (h : Bounded F) :
    (∫ z in time ×ˢ time, ‖F (z.1-z.2)‖) ≤ ∫ t in lags, ‖F t‖ := by
  have he : (∫ t in time, ∫ s in time, ‖F (t-s)‖) =
      ∫ t in lags, triangular t * ‖F t‖ := by
    have hh := lag_integral (f := fun t => (‖F t‖ : ℂ)) h.integrable.norm.ofReal
    simp only [Complex.real_smul,← Complex.ofReal_mul,integral_complex_ofReal] at hh
    exact Complex.ofReal_injective hh
  have hi := lag_int h
  change Integrable _ ((volume.prod volume).restrict _) at hi
  change (∫ z, ‖F (z.1-z.2)‖ ∂(volume.prod volume).restrict (time ×ˢ time)) ≤ _
  rw [← Measure.prod_restrict] at hi ⊢
  rw [integral_prod _ hi,he]
  have hb : IntegrableOn (fun t => triangular t * ‖F t‖) lags :=
    h.integrable.norm.bdd_mul (show Continuous triangular by unfold triangular; fun_prop).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => by rw [Real.norm_eq_abs]; exact taper_bound ht)
  refine integral_mono_ae hb h.integrable.norm (Eventually.of_forall fun t => ?_)
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (abs_nonneg _))

theorem lag_small (h : Bounded F) (ha : 0 < a) (he : energy F ≤ a^2) :
    (∫ z in time ×ˢ time, ‖F (z.1-z.2)‖) ≤ 2*a := by
  have hh : (∫ t in lags, 2*a*‖F t‖) ≤ ∫ t in lags, a^2 + ‖F t‖^2 := by
    exact integral_mono (h.integrable.norm.const_mul _)
      ((integrableOn_const (by simp [lags,Real.volume_Ioc])).add h.square)
      (fun t => by dsimp; nlinarith [sq_nonneg (a-‖F t‖)])
  rw [integral_const_mul,integral_add (integrableOn_const (by simp [lags,Real.volume_Ioc]))
    h.square,setIntegral_const,lags,Real.volume_real_Ioc_of_le (by norm_num),smul_eq_mul] at hh
  unfold energy lags at he
  refine (lag_energy h).trans ((mul_le_mul_iff_right₀ (show 0 < 2*a by positivity)).mp ?_)
  unfold lags
  nlinarith

#print axioms lag_energy
#print axioms lag_small

end Window
end Dual
end QuantumLearning.Stationary
