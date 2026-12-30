import ReceiverSkyCubicGate

/-!
# An explicit initial angle and mixer for every width of the two arcs
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def beta (w : ℝ) := Real.arcsin (1/(2*w))/2
def interleaved (w : ℝ) (z : ℂ) :=
  twoWindows (Real.cos (beta w)) (Real.sin (beta w))
    (Real.sin (2*beta w)) (Real.cos (2*beta w)) z

def arcP (a : ℝ) (z : ℂ) := ‖(plusMinus (interleaved (crest a) z)) 0‖^2
def arcValue (a : ℝ) := (1+ripple (crest a) a)/2

theorem prepare_angle {w : ℝ} (h : 1/2 ≤ w) :
    Real.sin (2*beta w) = 1/(2*w) := by
  have hp : 0 < w := by linarith
  rw [beta,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.sin_arcsin (by linarith only [show 0 < 1/(2*w) by positivity])
    ((div_le_one (by positivity : 0 < 2*w)).mpr (by linarith))

theorem arc_bounded (a : ℝ) : unitProbability (arcP a) := by
  intro z hz
  have hh : ‖plusMinus (interleaved (crest a) z)‖=1 :=
    (pm_norm _).trans (two_windows_norm (Real.cos_sq_add_sin_sq _)
       (Real.sin_sq_add_cos_sq _) hz)
  have h := qubit_norm (plusMinus (interleaved (crest a) z))
  rw [hh,one_pow] at h
  exact ⟨sq_nonneg _,le_trans (le_add_of_nonneg_right (sq_nonneg _)) h.ge⟩

theorem arc_response {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (z : ℂ) (hz : ‖z‖=1) :
    arcP a z = (1+ripple (crest a) z.re)/2 := by
  have h := (crest_range ha hu).1
  have h₁ (t : ℝ) : 2*Real.cos t*Real.sin t = Real.sin (2*t) := by
    rw [Real.sin_two_mul];ring
  have h₂ (t : ℝ) : Real.cos t^2-Real.sin t^2 = Real.cos (2*t) := by
    rw [Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq t]
  rw [arcP,interleaved,two_windows_response (Real.cos_sq_add_sin_sq _)
    (Real.sin_sq_add_cos_sq _) (h₁ _) (h₂ _) hz,prepare_angle h.le,ripple]
  have hn : 0 < crest a := by linarith
  field_simp
  ring

theorem arcs_attained {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    separatesArcs a (arcP a) (arcValue a) := by
  intro z w hz hw h₁ h₂
  rw [arc_response ha hu z hz,arc_response ha hu w hw,arcValue]
  have h₃ := ripple_lower ha h₁ ((Complex.re_le_norm z).trans_eq hz)
  have h₄ := ripple_lower ha (show a ≤ -w.re by linarith)
    (le_trans (neg_le_abs _) ((Complex.abs_re_le_norm w).trans_eq hw))
  rw [ripple_sign] at h₄
  linarith only [h₃,h₄]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.prepare_angle
#print axioms QuantumLearning.Receiver.Decision.Sky.arc_bounded
#print axioms QuantumLearning.Receiver.Decision.Sky.arc_response
#print axioms QuantumLearning.Receiver.Decision.Sky.arcs_attained
