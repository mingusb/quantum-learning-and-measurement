import ResetBridgeContinue

/-!
# Three explicit archive measurements and their certified returns
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


structure Move where
  t : Q
  q : Q
  u : Q
  w : Q
  v : Q
  a : Q
  b : Q

def low : Move :=
  ⟨eightPlaces 17659807,eightPlaces 47039556,eightPlaces 30674051,
    fine 367802807324645523,fine 291591843696410532,
    fine 401120921739918484,fine 481661313355840097⟩

def high : Move :=
  ⟨eightPlaces 1833952,eightPlaces 71385272,eightPlaces 1844508,
    fine 46040764575332328,fine 177483091719604211,
    fine 612574623285223902,fine 252820604488575056⟩

def middle : Move :=
  ⟨eightPlaces 11677330,eightPlaces 56809917,eightPlaces 14535178,
    fine 221411478035445375,fine 295460427897719021,
    fine 483410056335879112,fine 389610192832814795⟩

def Move.score (m : Move) := m.a+m.b

def Move.ok (m : Move) (r : Row) : Bool :=
  let h := (spin r.w.J).cos*m.t.x-m.q*m.u.x
  let p := 1-m.q
  let y := spin r.w.B
  (0:Q).lt m.t.x && (0:Q).le m.q && (0:Q).le p && (0:Q).le m.u.x && (0:Q).le h &&
    ((m.t.d-m.q*m.u.d).sq+h.sq+m.w.sq).le p.sq && (0:Q).le m.v &&
    (h*y.cos-m.w*y.sin).le m.v &&
    (m.a.sq+(factor r.l*(m.q*m.u.x)).sq).le m.q.sq &&
    (m.b.sq+(factor r.r*m.v).sq).le p.sq

theorem Move.checked {r : Row} (m : Move) (h : Fits r.task r.w r.left r.right)
    (hl : ∀ n ∈ r.l, n ≤ 86) (hr : ∀ n ∈ r.r, n ≤ 86) (he : m.ok r = true) :
    Achieves r.tree m.t.x.val m.score.val := by
  have hj := r.w.lt.le.trans h.count
  have hb : r.w.B ≤ 86 := (Nat.le_add_left _ _).trans h.count
  simp only [ok,Bool.and_eq_true,and_assoc,Q.lt_iff,Q.le_iff,Q.sq_val,Q.add_val,Q.sub_val,
    Q.mul_val,Q.x_val,Q.d_val,Q.zero,Q.one,k_value hj,(spin_values r.w.B).1,
    (spin_values r.w.B).2,factor_val hl,factor_val hr] at he
  obtain ⟨hx,hq,hp,hy,hh,hw,hv,hc,ha,ht⟩ := he
  rw [Q.x_val,score,Q.add_val]
  exact r.attain h.phase hb hx (circle _) hq hp hy (circle _) hh hw hv hc ha ht

set_option maxRecDepth 4096 in
theorem low_score : Achieves rowL.tree low.t.x.val low.score.val :=
  low.checked fitsL (by simp [rowL]) (by simp [rowL]) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem high_score : Achieves rowH.tree high.t.x.val high.score.val :=
  high.checked fitsH (by simp [rowH]) (by simp [rowH]) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem middle_score : Achieves rowC.tree middle.t.x.val middle.score.val :=
  middle.checked fitsC (by simp [rowC]) (by simp [rowC]) (by decide +kernel)

end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.low_score
#print axioms QuantumLearning.GatePair.Gap.Check.high_score
#print axioms QuantumLearning.GatePair.Gap.Check.middle_score
