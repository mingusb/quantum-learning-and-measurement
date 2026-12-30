import ReceiverUnits
import ReceiverSchedule

/-!
# Normalized local precision of a class of reports
-/

noncomputable section
namespace QuantumLearning.Receiver

abbrev Experiments := (Direction → ℝ → ℝ) → ℝ → Prop

def informationSet (P : Experiments) (fit : Point) : Set ℝ :=
  {j | ∃ f s, P f s ∧ Selective f 1 ∧ j = 1 / (s - f (residual fit) 0^2)}

def best (P : Experiments) (fit : Point) := sSup (informationSet P fit)

def normalized (P : Experiments) (fit : Point) := Real.sqrt (best P fit) / reference

def Ceiling (P : Experiments) (fit : Point) (U : ℝ) :=
  ∀ f s, P f s → Selective f 1 → 1 ≤ (s - f (residual fit) 0^2) * U

variable {P : Experiments} {fit : Point} {U : ℝ}

theorem Ceiling.bounds (hc : Ceiling P fit U) (hu : 0 ≤ U) :
    ∀ j ∈ informationSet P fit, j ≤ U := by
  rintro j ⟨f,s,h,hs,rfl⟩
  have he := hc f s h hs
  have hv : 0 < s - f (residual fit) 0^2 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hu)) (zero_lt_one.trans_le he)
  rw [div_le_iff₀ hv,mul_comm]
  exact he

theorem Ceiling.best_le (hc : Ceiling P fit U) (hu : 0 ≤ U) : best P fit ≤ U := by
  rcases Set.eq_empty_or_nonempty (informationSet P fit) with he|hne
  · rw [best,he,Real.sSup_empty]
    exact hu
  · exact csSup_le hne (hc.bounds hu)

theorem Ceiling.le_best {j : ℝ} (hc : Ceiling P fit U) (hu : 0 ≤ U)
    (hj : j ∈ informationSet P fit) : j ≤ best P fit :=
  le_csSup ⟨U,fun _ => hc.bounds hu _⟩ hj

set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

theorem normalized_le {L D : ℕ} (hd : 0 < D) (h : best P fit ≤ precisionAt L D) :
    normalized P fit ≤ (L:ℝ) / D := by
  rw [normalized,div_le_iff₀ reference_pos,div_mul_eq_mul_div]
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) reference_pos.le) (Nat.cast_pos.mpr hd).le,h⟩

theorem le_normalized {L D : ℕ} (hd : 0 < D) (h : precisionAt L D ≤ best P fit) :
    (L:ℝ) / D ≤ normalized P fit := by
  rw [normalized,le_div_iff₀ reference_pos,div_mul_eq_mul_div]
  exact (Real.le_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) reference_pos.le)
    (Nat.cast_pos.mpr hd).le) ((sq_nonneg _).trans h)).mpr h

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Ceiling.bounds
#print axioms QuantumLearning.Receiver.Ceiling.best_le
#print axioms QuantumLearning.Receiver.Ceiling.le_best
#print axioms QuantumLearning.Receiver.normalized_le
#print axioms QuantumLearning.Receiver.le_normalized

