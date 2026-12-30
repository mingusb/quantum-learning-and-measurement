import ReceiverCone

/-!
# A certificate excluding every point beyond a face
-/

noncomputable section
namespace QuantumLearning.Receiver

def decimals : ℕ := 10^28

structure Plane where
  scale : ℕ
  terms : List Term

def Plane.unit (p : Plane) : ℕ := decimals*p.scale^2

def Plane.above (p : Plane) (b : Face) (c : Point) (r u : ℕ) : Bool :=
  let a := b.advance c r
  let x := gradX p.terms a
  let y := gradY p.terms a
  decide (|(b.lateral x y)| < b.integer x y) &&
    decide ((u:ℤ)*p.unit + r*|(b.lateral x y)| < height p.terms a)

theorem outside_shift {x y g h r : ℝ} (hr : r ≤ x) (hy : |y| ≤ x) (hg : |h| ≤ g) :
    -(r*|h|) ≤ g*(x-r)+h*y := by
  have h0 : -(|h| * x) ≤ h*y := by
    apply neg_le.mp
    exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  linarith only [h0,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hr)]

theorem Plane.exclude {p : Plane} {b : Face} {c : Point} {r u : ℕ} {w : Fit}
    (h : p.above b c r u = true) (hw : b.cone c r w) :
    (u:ℝ)*p.unit < quadratic p.terms w := by
  let a := b.advance c r
  let x := gradX p.terms a
  let y := gradY p.terms a
  let m := b.integer x y
  let l := b.lateral x y
  have hc : |l| < m ∧ (u:ℤ)*p.unit + r*|l| < height p.terms a := by
    simpa only [above,Bool.and_eq_true,decide_eq_true_eq] using h
  have he : |(l:ℝ)| ≤ m := by exact_mod_cast hc.1.le
  have hh : (u:ℝ)*p.unit + r*|(l:ℝ)| < height p.terms a := by exact_mod_cast hc.2
  have ht := tangent p.terms a w
  rw [add_assoc,Face.coordinates b c r w] at ht
  have hs := outside_shift hw.1 hw.2 he
  exact lt_of_lt_of_le (by linarith only [hh,hs]) ht

def Plane.under (p : Plane) (Q : Fit → ℝ) :=
  ∀ w, quadratic p.terms w ≤ (p.unit:ℝ)*Q w

theorem four_faces {P : Face → Plane} {c : Point} {r u : ℕ} {Q : Fit → ℝ}
    (h : ∀ b, (P b).above b c r u = true) (hl : ∀ b, (P b).under Q)
    (w : Fit) (hw : ¬Inside c.center r w) : (u:ℝ) < Q w := by
  obtain ⟨b,hb⟩ := exterior hw
  have ht := (Plane.exclude (h b) hb).trans_le (hl b w)
  rw [mul_comm (u:ℝ)] at ht
  exact lt_of_mul_lt_mul_left ht (Nat.cast_nonneg _)

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.outside_shift
#print axioms QuantumLearning.Receiver.Plane.exclude
#print axioms QuantumLearning.Receiver.four_faces

