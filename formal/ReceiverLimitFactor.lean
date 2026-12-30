import ReceiverLimitSum

/-!
# A signed bound for the slope change in each of the five blocks
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def count (r : Row) : ℤ :=
  if r.n = 46 then 100000-275*99999 else 600000*(r.n:ℤ)

def toll (r : Row) := (count r:ℝ)/100000

def extra (r : Row) := if r.n = 46 then r.left * toll r else r.right * toll r

def portion (r : Row) := (visibility r.n * r.lower / limit^r.n)^2

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem toll_price {a : ℝ} (hl : r.left ≤ a) (hu : a ≤ r.right) :
    a * toll r ≤ extra r := by
  by_cases hn : r.n = 46
  · rw [extra,ite_eq_left hn]
    exact mul_le_mul_of_nonpos_right hl (by norm_num [toll,count,hn])
  · rw [extra,ite_eq_right hn]
    exact mul_le_mul_of_nonneg_right hu (by simp [toll,count,hn]; positivity)

theorem slope_cost (hw : Window storeFit.center storedRadius w)
    (hd : 0 ≤ δ) (h : ps.all Pulse.valid = true)
    (hp : Envelope w r (old (field δ ps))) (hc : sumCost ps = count r) :
    original w (field δ ps) * (visibility (field δ ps).length * drift w (field δ ps)) ≤
      δ/1200*extra r*reference^2 := by
  obtain ⟨ha,hl,hu⟩ := weight_bounds hp
  have he := charge_all hw hd h
  rw [hc] at he
  have hf := mul_le_mul_of_nonneg_left he ha
  have hi := toll_price hl hu
  have hj : weight w (field δ ps) * drift w (field δ ps) ≤ allowance δ * extra r := by
    unfold toll at hi
    linarith only [hf,mul_le_mul_of_nonneg_left hi (allowance_nonneg hd)]
  have hr := reference_pos
  have hk : reference * weight w (field δ ps) =
      visibility (field δ ps).length ^ 2 * blockSpeed w (old (field δ ps)) := by
    rw [weight,mul_div_cancel₀ _ hr.ne']
  have hz := mul_le_mul_of_nonneg_left hj hr.le
  rw [← mul_assoc,hk] at hz
  unfold allowance at hz
  unfold original
  linarith only [hz]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.toll_price
#print axioms QuantumLearning.Receiver.Robust.slope_cost

