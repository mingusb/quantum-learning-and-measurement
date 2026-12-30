import StopBridgeArcSum
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

def relative (a : ℂ) (b : ℂ → ℂ) (z : ℂ) := if a = 0 then 1 else b z / a

def shares (a : Y → ℂ) (y : Y) := 2 * squareLaw a y

def ratios (a : Y → ℂ) (b : X → Y → ℂ → ℂ) (x : X) (y : Y) : ℂ → ℂ :=
  relative (a y) (b x y)

theorem relative_rooted {u : ℂ} (hf : inside f) (he : f 1 = u) : Rooted (relative u f) := by
  unfold relative
  by_cases hu : u = 0
  · simp only [hu,ite_true]
    exact ⟨fun _ _ => analyticAt_const,rfl⟩
  simp only [ite_eq_right hu]
  exact ⟨fun z hz => (hf z hz).div analyticAt_const hu,by rw [he,div_self hu]⟩

theorem relative_deriv {u : ℂ} (hf : inside f) (hu : u ≠ 0) :
    deriv (relative u f) 1 = deriv f 1 / u := by
  unfold relative
  simp only [ite_eq_right hu]
  exact ((hf 1 one_in).differentiableAt.hasDerivAt.div_const u).deriv

theorem relative_log (u : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    ‖u‖^2 * Real.log (‖u‖^2 / ‖f z‖^2) =
      2 * ‖u‖^2 * -Real.log ‖relative u f z‖ := by
  by_cases hu : u = 0
  · simp [hu]
  rw [relative,ite_eq_right hu,norm_div,← div_pow,Real.log_pow,← inv_div,Real.log_inv]
  push_cast
  ring

theorem divergence_nonneg {P Q : Y → ℝ} (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y)
    (hP : ∑ y, P y = 1) (hQ : ∑ y, Q y = 1) (hs : ∀ y, 0 < P y → 0 < Q y) :
    0 ≤ ∑ y, P y * log (P y / Q y) := by
  have hh := sum_nonneg (s := univ) fun y _ => klTerm_nonneg (hp y) (hq y) (hs y)
  rwa [sum_add_distrib,sum_sub_distrib,hP,hQ,sub_add_cancel] at hh

omit [Fintype X] in
theorem charge_eq (a : Y → ℂ) (b : X → Y → ℂ → ℂ) (x : X) (t : ℝ) :
    charge (shares a) (ratios a b x) t =
      ∑ y, squareLaw a y * log (squareLaw a y / altLaw b x (circle t) y) :=
  sum_congr rfl fun _ _ => (relative_log _ _ _).symm

#print axioms relative_rooted
#print axioms relative_deriv
#print axioms charge_eq
end Phase.Certification.Integrated
