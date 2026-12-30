import LearnBridgeBillCharges

/-!
# Expected preparation fees for the two reporting rules and the first batch
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Billing
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}

def unitFee (T : Tuning M G) (ι : Type) [Fintype ι] :=
  (width ι:ℝ) * 4 + Reporting.feeFactor T ι

theorem unitFee_nn (T : Tuning M G) (ι : Type) [Fintype ι] : 0 ≤ unitFee T ι :=
  add_nonneg (by positivity) (Reporting.feeFactor_nn _ _)

variable [Nonempty ι]

def quotedFee (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (D : Issue) :=
  (D.law B T P n).avg (fun y => ((D.price (ι := ι) y):ℝ) * B.κ)

theorem response_fee (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (s : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (δ : ℝ) (N ℓ : ℕ) (n : ℤ) :
    quotedFee B T P n (Reporting.report B s t δ ℓ (N == 0)) ≤
      unitFee T ι * tariff B P s t δ N ℓ n := by
  have ha := Reporting.feeFactor_nn T ι
  have hh := tariff_nn B P s ht δ N ℓ n
  by_cases hN : N = 0
  · subst N
    have he := fixed_charge B P s ht ht' δ ℓ n
    rw [quotedFee,Reporting.report,ite_eq_left (by rfl),Reporting.fixedIssue]
    refine Law.upper _ (fun y => ?_)
    simp only [Issue.price,Issue.fixed,zero_add,Nat.cast_mul]
    rw [mul_assoc,unitFee,add_mul,mul_assoc ((width ι):ℝ) 4]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) (by positivity)
  have he : Reporting.report B s t δ ℓ (N == 0) = Reporting.adaptiveIssue B t := by
    simp [Reporting.report,hN]
  rw [he]
  refine (Reporting.expected_fee B T P n ht ht').trans ?_
  exact mul_le_mul (le_add_of_nonneg_left (by positivity))
    (variable_charge B P s t δ N ℓ n)
      (add_nonneg (by positivity) (div_nonneg (Project.intensity_nn _ _ _) (sq_nonneg _)))
      (unitFee_nn _ _)

def charges (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s δ : ℝ) (N J ℓ : ℕ) (a : Project.Index ℓ) :=
  B.κ * (width ι * (Project.trials B s (Project.quota s δ J ℓ) ℓ:ℝ)) +
    quotedFee B T P a.val (Gate.reportingRule B s δ N J ℓ)

def multiplier (T : Tuning M G) (ι : Type) [Fintype ι] := (width ι:ℝ)*4 + unitFee T ι

theorem multiplier_nn (T : Tuning M G) (ι : Type) [Fintype ι] :
    0 ≤ multiplier T ι := add_nonneg (by positivity) (unitFee_nn _ _)

theorem per_mode (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (hd : Cover s δ J) (N : ℕ) (hℓ : ℓ ≤ J) (a : Project.Index ℓ) :
    charges B T P s δ N J ℓ a ≤ multiplier T ι * tariff B P s (Project.quota s δ J ℓ) δ N ℓ a.val := by
  have ht := Project.quota_pos s hd.accuracy J ℓ
  have ht' := (Project.quota_le hd.positive hd.accuracy hℓ).trans hd.small
  rw [charges,multiplier,add_mul,mul_assoc ((width ι):ℝ) 4,mul_left_comm B.κ,
    mul_comm B.κ]
  exact add_le_add (mul_le_mul_of_nonneg_left (batch_charge B P s ht ht' δ N ℓ a.val)
    (Nat.cast_nonneg _)) (response_fee B T P s ht ht' δ N ℓ a.val)

#print axioms per_mode

end Billing
end Dark
end QuantumLearning.Stationary
