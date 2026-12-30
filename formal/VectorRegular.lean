import VectorRecords

/-!
# Multivariate regularity of the physical output laws

In addition to the explicit coordinate derivatives, the finite adaptive
output laws have Fréchet derivatives in the real parameter vector. This
allows local unbiasedness to be stated using the identity derivative.
-/

noncomputable section
namespace Phase.VectorMemory
open NormedSpace

variable {p m : ℕ} {H Ω E F W : Type*} [Fintype H] [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

structure RegularLaw (P : H → Params p → ℝ) : Prop where
  nonneg : ∀ h θ, 0 ≤ P h θ
  mass : ∀ θ, ∑ h, P h θ = 1
  diff : ∀ h, DifferentiableAt ℝ (P h) 0

lemma RegularLaw.partials {P : H → Params p → ℝ} (hr : RegularLaw P) : HasPartials P := by
  intro h i
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin p => ℝ) i
  have hd : DifferentiableAt ℝ (P h) (L 0) := by rw [map_zero]; exact hr.diff h
  exact (hd.comp 0 L.differentiableAt).hasDerivAt

lemma RegularLaw.zero_partial {P : H → Params p → ℝ} (hr : RegularLaw P)
    (h : H) (i : Fin p) (hz : P h 0 = 0) : partialAtZero (P h) i = 0 :=
  null_partial hr.nonneg hr.partials h i hz

lemma RegularLaw.partial_sum {P : H → Params p → ℝ} (hr : RegularLaw P) (i : Fin p) :
    ∑ h, partialAtZero (P h) i = 0 := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun h _ => hr.partials h i)
  simp_rw [hr.mass] at hd
  exact hd.unique (hasDerivAt_const _ _)

lemma fixed_map_diff (A : E →L[ℂ] F) {X : Params p → E} (h : DifferentiableAt ℝ X 0) :
    DifferentiableAt ℝ (fun θ => A (X θ)) 0 :=
  (A.restrictScalars ℝ).differentiableAt.comp 0 h

lemma varying_map_diff {A : Params p → E →L[ℂ] F} {X : Params p → E}
    (hA : DifferentiableAt ℝ A 0) (hX : DifferentiableAt ℝ X 0) :
    DifferentiableAt ℝ (fun θ => A θ (X θ)) 0 := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ
  exact (L.differentiableAt.comp 0 hA).clm_apply hX

lemma operatorExp_diff [CompleteSpace E] (A : Fin p → E →L[ℂ] E) :
    DifferentiableAt ℝ (fun θ : Params p => operatorExp (∑ i, θ i • A i)) 0 := by
  let S := fun θ : Params p => ∑ i, θ i • A i
  have hs : DifferentiableAt ℝ S 0 :=
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_apply i _).smul_const (A i)
  have hz : S 0 = 0 := by simp [S]
  have he : DifferentiableAt ℝ operatorExp (S 0) := by
    rw [hz]
    exact (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := E →L[ℂ] E)).differentiableAt
  exact he.comp 0 hs

theorem pulse_diff [CompleteSpace W] : DifferentiableAt ℝ (pulse W (p := p)) 0 :=
  operatorExp_diff (starGenerator W)

/-- Joint differentiability of every refined history, including dark branches. -/
theorem adaptive_diff {H E : Type} [Fintype H] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {X : H → Params p → E} (hc : Adaptive p E m X) :
    ∀ h, DifferentiableAt ℝ (X h) 0 := by
  induction hc with
  | start x _ => exact fun h => differentiableAt_const _
  | free _ A ih => exact fun a => fixed_map_diff ((A a.1).op a.2) (ih a.1)
  | call _ V A ih =>
    exact fun a => fixed_map_diff ((A a.1).op a.2) (varying_map_diff pulse_diff
      (fixed_map_diff (V a.1).toContinuousLinearMap (ih a.1)))

variable {J G : Type} [Fintype J] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] {X : J → Params p → G}
    {B : J → Type*} [∀ h, Fintype (B h)]

theorem adaptive_regular (hc : Adaptive p G m X) : RegularLaw (fun h θ => ‖X h θ‖ ^ 2) :=
  ⟨fun _ _ => sq_nonneg _, (adaptive_budget le_rfl hc).mass,
    fun h => (adaptive_diff hc h).norm_sq ℂ⟩

theorem readout_regular (hc : Adaptive p G m X) (A : ∀ h, Instrument G F (B h)) :
    RegularLaw (fun a θ => ‖process X A a θ‖ ^ 2) :=
  ⟨fun _ _ => sq_nonneg _, (process_budget (adaptive_budget le_rfl hc) A).mass,
    fun a => (fixed_map_diff ((A a.1).op a.2) (adaptive_diff hc a.1)).norm_sq ℂ⟩

theorem report_regular {P : H → Params p → ℝ} (hr : RegularLaw P) (R : Reporting H Ω) :
    RegularLaw (recordLaw P R) := by
  obtain ⟨hp, hn⟩ := record_probabilities hr.nonneg hr.mass R
  exact ⟨hp, hn, fun ω => DifferentiableAt.fun_sum
    (fun h _ => (hr.diff h).const_mul (R.weight h ω))⟩

theorem measured_regular (hc : Adaptive p G m X) (A : ∀ h, Instrument G F (B h))
    (R : Reporting (Σ h, B h) Ω) :
    RegularLaw (recordLaw (fun a θ => ‖process X A a θ‖ ^ 2) R) :=
  report_regular (readout_regular hc A) R

#print axioms pulse_diff
#print axioms adaptive_diff
#print axioms adaptive_regular
#print axioms readout_regular
#print axioms report_regular
#print axioms measured_regular
end Phase.VectorMemory
