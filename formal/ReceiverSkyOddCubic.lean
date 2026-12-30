import ReceiverSkyEqualDisks

/-!
# The optimal bounded odd cubic on a pair of symmetric signal bands
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

def crest (a : ℝ) := Real.sqrt ((1+a+a^2)/3)
def ripple (w x : ℝ) := (3*w^2*x-x^3)/(2*w^3)

theorem crest_sq (a : ℝ) : (crest a)^2 = (1+a+a^2)/3 := by
  exact Real.sq_sqrt (by nlinarith [sq_nonneg (a+1/2)])

theorem crest_range {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    1/2 < crest a ∧ a ≤ crest a ∧ crest a ≤ 1 := by
  have hn : 0 ≤ crest a := Real.sqrt_nonneg _
  have hh := crest_sq a
  have hi := mul_nonneg ha (sub_nonneg.mpr hb)
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem ripple_is_cubic (w x : ℝ) :
    ripple w x = (3*w^2/(2*w^3))*x + (-1/(2*w^3))*x^3 := by
  unfold ripple
  ring

theorem ripple_top {w : ℝ} (hw : 0 < w) : ripple w w = 1 := by
  rw [ripple,div_eq_one_iff_eq (by positivity)]
  ring

theorem ripple_sign (w x : ℝ) : ripple w (-x) = -ripple w x := by
  unfold ripple
  ring

theorem ripple_factor (a x : ℝ) :
    ripple (crest a) x-ripple (crest a) a =
      (x-a)*(1-x)*(1+x+a)/(2*(crest a)^3) := by
  unfold ripple
  rw [← sub_div,crest_sq]
  ring

theorem ripple_edge (a : ℝ) : ripple (crest a) 1 = ripple (crest a) a := by
  apply sub_eq_zero.mp
  rw [ripple_factor]
  ring

theorem ripple_lower {a x : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hb : x ≤ 1) :
    ripple (crest a) a ≤ ripple (crest a) x := by
  rw [← sub_nonneg,ripple_factor]
  have hp : 0 ≤ x-a := sub_nonneg.mpr hx
  have hu : 0 ≤ 1-x := sub_nonneg.mpr hb
  have hh := ha.trans hx
  unfold crest
  positivity

/-- Contacts at a, at 1 and at the interior crest certify minimax optimality. -/
theorem best_cubic {a h c d : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hl : h ≤ c*a+d*a^3) (hr : h ≤ c*1+d*1^3)
    (hm : c*crest a+d*(crest a)^3 ≤ 1) :
    h ≤ ripple (crest a) a := by
  by_contra! bad
  by_cases hz : a = 0
  · simp [hz,ripple] at hl bad
    linarith
  have hp := lt_of_le_of_ne ha (Ne.symm hz)
  obtain ⟨hw,ha',hb'⟩ := crest_range ha hb
  have hpos : 0 < crest a := by linarith
  let f : ℝ → ℝ := fun x => c*x+d*x^3-ripple (crest a) x
  let m := d-(-1/(2*(crest a)^3))
  let n := c-3*(crest a)^2/(2*(crest a)^3)
  have hf (x : ℝ) : f x = x * (n+m*x^2) := by
    unfold f m n
    rw [ripple_is_cubic]
    ring
  have hv (x : ℝ) (hg : 0 < f x) (hx : 0 < x) : 0 < n+m*x^2 := by
    rw [hf] at hg
    exact pos_of_mul_pos_right hg hx.le
  have h₁ := hv a (sub_pos.mpr (bad.trans_le hl)) hp
  have h₂ := hv 1 (sub_pos.mpr ((ripple_edge a).trans_lt (bad.trans_le hr))) zero_lt_one
  have hh : 0 < n+m*(crest a)^2 := by
    rcases le_total 0 m with h|h
    · exact h₁.trans_le (add_le_add_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha' _) h) _)
    · exact h₂.trans_le (add_le_add_right
        (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hpos.le hb' _) h) _)
  have ht : 0 < f (crest a) := by rw [hf]; exact mul_pos hpos hh
  unfold f at ht
  rw [ripple_top hpos] at ht
  linarith only [ht,hm]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.crest_sq
#print axioms QuantumLearning.Receiver.Decision.Sky.crest_range
#print axioms QuantumLearning.Receiver.Decision.Sky.ripple_is_cubic
#print axioms QuantumLearning.Receiver.Decision.Sky.ripple_top
#print axioms QuantumLearning.Receiver.Decision.Sky.ripple_sign
#print axioms QuantumLearning.Receiver.Decision.Sky.ripple_factor
#print axioms QuantumLearning.Receiver.Decision.Sky.ripple_edge
#print axioms QuantumLearning.Receiver.Decision.Sky.ripple_lower
#print axioms QuantumLearning.Receiver.Decision.Sky.best_cubic
