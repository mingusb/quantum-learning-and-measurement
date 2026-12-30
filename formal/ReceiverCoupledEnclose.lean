import ReceiverCoupledRule

/-!
# Integer enclosures for the residual length over the fitted window
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def denominator : ℕ := 10^11
def pad : ℕ := 2*storedRadius + 1

def covered (r : Row) (p : Point) (z : ℕ) : Bool :=
  decide (((z:ℤ)-1)^2 ≤ p.sq storeFit) &&
  decide (p.sq storeFit ≤ (z:ℤ)^2) &&
  decide (r.least * highScale + 1200*denominator*pad ≤ 1200*denominator*z)

def witnessed (r : Row) (e : Cell) : Bool :=
  covered r e.data.a e.rad.a && covered r e.data.b e.rad.b && covered r e.data.c e.rad.c

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}

theorem floor_cert {z : ℕ}
    (hz : r.least * highScale + 1200*denominator*pad ≤ 1200*denominator*z) :
    allowance r.floor + pad ≤ z := by
  have h : (r.least:ℝ)*highScale + 1200*denominator*pad ≤ 1200*denominator*z := by
    exact_mod_cast hz
  have hu := mul_le_mul_of_nonneg_left scale_bounds.2 (Nat.cast_nonneg r.least)
  norm_num only [denominator,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [allowance,Row.floor]
  linarith only [hu,h]

theorem central_length (p : Point) :
    p.length storeFit.center ^ 2 = (p.sq storeFit:ℝ) := by
  rw [Point.length_sq,Point.sq,Point.dx,Point.dy,Point.center]
  push_cast
  rfl

theorem bounded_length {p : Point} {z : ℕ} (hw : Window storeFit.center storedRadius w)
    (h : covered r p z = true) :
    (z:ℝ) ≤ p.length w + pad ∧ p.length w ≤ z + (pad:ℝ) ∧
    allowance r.floor ≤ p.length w := by
  simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hu⟩,hz⟩ := h
  have ha : (z:ℝ)-1 ≤ p.length storeFit.center := by
    apply le_of_sq_le_sq _ (p.length_nonneg _)
    rw [central_length]
    exact_mod_cast hl
  have hb : p.length storeFit.center ≤ (z:ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [central_length]
    exact_mod_cast hu
  have hw' : Window w storedRadius storeFit.center := by
    unfold Window
    rw [abs_sub_comm,abs_sub_comm storeFit.center.2]
    exact hw
  have hpad : (pad:ℝ) = 2*storedRadius+1 := by unfold pad; push_cast; rfl
  have ht : (z:ℝ) ≤ p.length w + pad := by linarith only [hpad,ha,p.increment hw']
  exact ⟨ht,by linarith only [hpad,hb,p.increment hw],by linarith only [ht,floor_cert hz]⟩

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.floor_cert
#print axioms QuantumLearning.Receiver.Robust.central_length
#print axioms QuantumLearning.Receiver.Robust.bounded_length

