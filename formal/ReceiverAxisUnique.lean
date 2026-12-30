import ReceiverNonzero

/-!
# Uniqueness of the optimal sample orientations up to sign
-/

noncomputable section
namespace QuantumLearning.Receiver

def Axis.reverse (z : Axis) : Axis where
  x := -z.x
  y := -z.y
  valid := by simpa only [neg_sq] using z.valid

def Orientation.reverse (o : Orientation) : Orientation :=
  ⟨o.a.reverse,o.b.reverse,o.c.reverse⟩

theorem Orientation.reverse_rate (o : Orientation) (p : Panel) (d : Direction) :
    o.reverse.rate p d = -o.rate p d := by
  simp only [Orientation.reverse,Orientation.rate,Axis.reverse,Axis.rate]
  ring

theorem Axis.unique_along {w : Fit} {p : Point} (z : Axis) (hp : 0 < p.length w)
    (he : z.rate p (probe w) = p.length w) : z = p.along w := by
  rw [Axis.rate_probe] at he
  have ha := mul_le_mul_of_nonneg_right z.valid (sq_nonneg (p.length w))
  have hb := congrArg (fun x => x*p.length w) he
  have hs : (z.x*p.length w-p.dx w)^2 + (z.y*p.length w-p.dy w)^2 ≤ 0 := by
    nlinarith only [ha,hb,p.length_sq w]
  have hx : z.x = p.dx w / p.length w := by
    apply (eq_div_iff hp.ne').mpr
    nlinarith only [hs,sq_nonneg (z.y*p.length w-p.dy w)]
  have hy : z.y = p.dy w / p.length w := by
    apply (eq_div_iff hp.ne').mpr
    nlinarith only [hs,sq_nonneg (z.x*p.length w-p.dx w)]
  cases z
  simp only [Point.along,Axis.mk.injEq]
  exact ⟨hx,hy⟩

theorem Orientation.unique_along {w : Fit} {p : Panel} (o : Orientation)
    (hp : Separated w p) (he : o.rate p (probe w) = panelSpeed w p) :
    o = directions w p := by
  have ha := (le_abs_self _).trans (o.a.maximum p.a w)
  have hb := (le_abs_self _).trans (o.b.maximum p.b w)
  have hc := (le_abs_self _).trans (o.c.maximum p.c w)
  unfold Orientation.rate panelSpeed at he
  have h1 := o.a.unique_along hp.1 (by linarith only [he,ha,hb,hc])
  have h2 := o.b.unique_along hp.2.1 (by linarith only [he,ha,hb,hc])
  have h3 := o.c.unique_along hp.2.2 (by linarith only [he,ha,hb,hc])
  cases o
  simp only [directions,Orientation.mk.injEq]
  exact ⟨h1,h2,h3⟩

theorem Orientation.unique_axis {w : Fit} {p : Panel} (o : Orientation)
    (hp : Separated w p) (he : |o.rate p (probe w)| = panelSpeed w p) :
    o = directions w p ∨ o.reverse = directions w p := by
  rcases le_total 0 (o.rate p (probe w)) with h|h
  · rw [abs_of_nonneg h] at he
    exact .inl (o.unique_along hp he)
  · rw [abs_of_nonpos h] at he
    exact .inr (o.reverse.unique_along hp ((o.reverse_rate _ _).trans he))

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Orientation.reverse_rate
#print axioms QuantumLearning.Receiver.Axis.unique_along
#print axioms QuantumLearning.Receiver.Orientation.unique_along
#print axioms QuantumLearning.Receiver.Orientation.unique_axis

