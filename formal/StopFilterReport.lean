import StopFilterFisher

/-!
# The scaled terminal sign and analytic regularity

The report is zero on early endings. Its conditional mean at the
nominal point vanishes separately at every duration, and its response
to a vector perturbation is the survival-weighted sum of covectors.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopFilter

open StopTail

variable {E : Type*}

def report (p : ℕ → ℝ) (t : ℕ) : Record t → ℝ
  | .inl _ => 0
  | .inr b => sign b / √(p t)

def mean (p : ℕ → ℝ) (φ : ℕ → E → ℝ) (t : ℕ) (x : E) : ℝ :=
  ∑ r, report p t r * law p φ t r x

theorem mean_eq (p : ℕ → ℝ) (φ : ℕ → E → ℝ) (t : ℕ) (x : E) :
    mean p φ t x =
      (√(p t))⁻¹ * (terminal p φ t true x - terminal p φ t false x) := by
  rw [mean, Fintype.sum_sum_type, Fintype.sum_bool]
  simp [law, report, sign]
  ring

theorem mean_amplitudes (p : ℕ → ℝ) (φ : ℕ → E → ℝ) (t : ℕ) (x : E) :
    mean p φ t x = 2 * (outgoing p φ t x).1 * (outgoing p φ t x).2 / √(p t) := by
  rw [mean_eq]
  simp [terminal, readout, sign]
  ring

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n t : ℕ} {q : ℕ → ℝ} {φ : ℕ → E → ℝ} {A : ℕ → E →L[ℝ] ℝ}

theorem mean_zero (h : Last n q t) (ha : AtOrigin n φ A) : mean (tail n q) φ t 0 = 0 := by
  rw [mean_eq, terminal_zero h ha, terminal_zero h ha, sub_self, mul_zero]

/-- Unnormalized centering holds even when a duration has probability zero. -/
theorem centered_by_duration (h : Last n q t) (ha : AtOrigin n φ A) (j : ℕ) :
    (∑ r, if index r = j then report (tail n q) t r * law (tail n q) φ t r 0 else 0) = 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  by_cases he : t = j
  · subst j
    simp [index, report, law, terminal_zero h ha, sign]
    ring
  · simp [index, report, he]

theorem second_eq_one (h : Last n q t) (ha : AtOrigin n φ A) :
    (∑ r, report (tail n q) t r ^ 2 * law (tail n q) φ t r 0) = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  have hp := h.pos
  simp only [report, law, div_pow, sign_sq, Real.sq_sqrt hp.le, terminal_zero h ha]
  norm_num
  field_simp
  ring

theorem variance_one (h : Last n q t) (ha : AtOrigin n φ A) :
    (∑ r, (report (tail n q) t r - mean (tail n q) φ t 0) ^ 2 *
      law (tail n q) φ t r 0) = 1 := by
  simp only [mean_zero h ha, sub_zero, second_eq_one h ha]

theorem mean_deriv (h : Last n q t) (ha : AtOrigin n φ A) :
    HasFDerivAt (mean (tail n q) φ t) (response (tail n q) A n) 0 := by
  have hd := (terminal_deriv h ha true).fun_sub (terminal_deriv h ha false)
  refine ((hd.const_mul (√(tail n q t))⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (mean_eq _ _ _))
  have hp := Real.sqrt_ne_zero'.mpr h.pos
  ext v
  simp [sign]
  field_simp
  ring

theorem mean_direction (h : Last n q t) (ha : AtOrigin n φ A) (v : E) :
    HasDerivAt (along v (mean (tail n q) φ t)) (∑ i ∈ range n, A i v * √(tail n q i)) 0 :=
  (along_deriv (mean_deriv h ha) v).congr_deriv (response_at _ _ _ _)

private def Regular (u : E → State) (x : E) : Prop :=
  AnalyticAt ℝ (fun y => (u y).1) x ∧ AnalyticAt ℝ (fun y => (u y).2) x

private theorem rotate_regular {x : E} {u : E → State} (hu : Regular u x)
    {ψ : E → ℝ} (hψ : AnalyticAt ℝ ψ x) : Regular (fun y => rotate (ψ y) (u y)) x := by
  have hh := (analyticAt_const (v := (2⁻¹ : ℝ))).fun_mul hψ
  have hc := Real.analyticAt_cos.fun_comp hh
  have hs := Real.analyticAt_sin.fun_comp hh
  exact ⟨(hc.fun_mul hu.1).fun_sub (hs.fun_mul hu.2),
    (hs.fun_mul hu.1).fun_add (hc.fun_mul hu.2)⟩

private theorem arrive_regular (p : ℕ → ℝ) {x : E} (ha : ∀ i, AnalyticAt ℝ (φ i) x)
    (k : ℕ) : Regular (arrive p φ k) x := by
  induction k with
  | zero => exact ⟨analyticAt_const, analyticAt_const⟩
  | succ k ih =>
    have hu := rotate_regular ih (ha k)
    exact ⟨analyticAt_const.fun_mul hu.1, hu.2⟩

/-- Analyticity of each probability as a function of the full parameter. -/
theorem law_analytic (p : ℕ → ℝ) {x : E} (ha : ∀ i, AnalyticAt ℝ (φ i) x)
    (r : Record t) : AnalyticAt ℝ (law p φ t r) x := by
  have hu (k : ℕ) : Regular (outgoing p φ k) x :=
    rotate_regular (arrive_regular p ha k) (ha k)
  cases r with
  | inl i =>
    exact ((analyticAt_const.fun_mul (hu i.val).1).fun_pow 2).fun_add analyticAt_const
  | inr b =>
    exact analyticAt_const.fun_mul
      (((hu t).1.fun_add (analyticAt_const.fun_mul (hu t).2)).fun_pow 2)

theorem gates_analytic (p s : ℕ → ℝ) (r : Record t) (x : ℝ) :
    AnalyticAt ℝ (law p (gates s) t r) x :=
  law_analytic p (fun _ => analyticAt_const.fun_mul analyticAt_id) r

#print axioms mean_amplitudes
#print axioms mean_zero
#print axioms centered_by_duration
#print axioms variance_one
#print axioms mean_deriv
#print axioms mean_direction
#print axioms law_analytic
#print axioms gates_analytic

end QuantumLearning.StopFilter
