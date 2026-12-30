import ReceiverDecisionCutoffSeparation

/-!
# Beating a fair guess is equivalent to strict separation, whether or not the sign is known
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def Better (m : Mask) (δ : ℝ) (success : Sensor (Tape Grid) Bool → Tape Grid → Tape Grid → ℝ) :=
  ∃ p : ℝ, 1/2 < p ∧ ∃ R, apparatus.{0} R ∧ ∀ e ∈ tube δ, ∀ x ∈ sky m, p ≤ success R e x

def Identify (m : Mask) (δ : ℝ) := 0 < Family.least (tube δ) (sky m)

theorem exact_test (m : Mask) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 2) :
    (Better m δ average_success ↔ Identify m δ) ∧
    (Better m δ random_sign ↔ Identify m δ) ∧ (Better m δ either_sign ↔ Identify m δ) := by
  have hs := disk_nonempty hd
  have ha := disk_small m hu
  have hm := Family.minimax hs (disk_convex δ) ha
  have h₁ : Identify m δ → 0 < Real.sin (Family.least (tube δ) (sky m)) := by
    intro h
    obtain ⟨x,hx⟩ := hs
    exact Real.sin_pos_of_pos_of_lt_pi h
      (lt_of_le_of_lt ((Family.lower (sky m) hx).trans (ha x hx)) (by linarith only [Real.pi_pos]))
  have h₀ (hn : ¬ Identify m δ) : Family.least (tube δ) (sky m) = 0 :=
    le_antisymm (le_of_not_gt hn) Metric.infDist_nonneg
  by_cases h : Identify m δ
  · have a : 1/2 < Family.value (tube δ) (sky m) := by
      unfold Family.value
      linarith only [h₁ h]
    have b : 1/2 < Family.hidden (tube δ) (sky m) := by
      unfold Family.hidden
      linarith only [sq_pos_of_pos (h₁ h)]
    exact ⟨iff_of_true ⟨_,a,(hm _).1.mpr le_rfl⟩ h,
      iff_of_true ⟨_,b,(hm _).2.1.mpr le_rfl⟩ h,iff_of_true ⟨_,b,(hm _).2.2.mpr le_rfl⟩ h⟩
  · have a : Family.value (tube δ) (sky m) = 1/2 := by simp [Family.value,h₀ h]
    have b : Family.hidden (tube δ) (sky m) = 1/2 := by simp [Family.hidden,h₀ h]
    refine ⟨iff_of_false ?_ h,iff_of_false ?_ h,iff_of_false ?_ h⟩
    · rintro ⟨p,hp,hh⟩
      exact hp.not_ge (((hm p).1.mp hh).trans_eq a)
    · rintro ⟨p,hp,hh⟩
      exact hp.not_ge (((hm p).2.1.mp hh).trans_eq b)
    · rintro ⟨p,hp,hh⟩
      exact hp.not_ge (((hm p).2.2.mp hh).trans_eq b)

end QuantumLearning.Receiver.Decision.Drift.Cutoff

#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.exact_test

