import ResetBridgePulse

/-!
# Integer checks for deterministic and split continuation bounds
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


@[simp] lemma Q.zero : (0:Q).val = 0 := by simpa using Q.nat_val 0
@[simp] lemma Q.one : (1:Q).val = 1 := by simpa using Q.nat_val 1
@[simp] lemma Q.two : (2:Q).val = 2 := by simpa using Q.nat_val 2

def Q.x (q : Q) := (1-q.sq)*(1+q.sq).invPos
def Q.d (q : Q) := (2*q)*(1+q.sq).invPos

@[simp] lemma Q.x_val (q : Q) : q.x.val = X q.val := by
  have hp : 0 < (1+q.sq).val := by simp; positivity
  rw [Q.x,Q.mul_val,Q.inv_val hp]
  simp [X,div_eq_mul_inv]

@[simp] lemma Q.d_val (q : Q) : q.d.val = D q.val := by
  have hp : 0 < (1+q.sq).val := by simp; positivity
  rw [Q.d,Q.mul_val,Q.inv_val hp]
  simp [D,div_eq_mul_inv]

def factor (l : List ℕ) : Q := ((l.map fun n => (spin n).cos)).foldr (· * ·) 1

lemma factor_val {l : List ℕ} (h : ∀ n ∈ l, n ≤ 86) :
    (factor l).val = Tree.product pulse l := by
  induction l with
  | nil => simp [factor,Tree.product]
  | cons n l ih =>
    change ((spin n).cos * factor l).val = pulse.ks n * Tree.product pulse l
    rw [Q.mul_val,k_value (h n List.mem_cons_self),ih fun i hi => h _ (List.mem_cons_of_mem _ hi)]

structure Cost where
  A : Q
  B : Q
  E : Q

namespace Cost

def val (f : Cost) : Face := ⟨f.A.val,f.B.val,f.E.val⟩

def due (f : Cost) (d x : Q) := f.A-f.B*x-f.E*d
def pull (f : Cost) (k : Q) : Cost := ⟨f.A,f.B*k,f.E⟩

def dominates (f g : Cost) (c : Q) : Bool :=
  g.A.le f.A && ((f.B-g.B).sq+(f.E-g.E).sq+c.sq).le (f.A-g.A).sq

def dual (f g h : Cost) (n : ℕ) : Bool :=
  (0:Q).le g.B && h.dominates f 0 &&
    h.dominates (g.pull (spin n).cos) (g.B*(spin n).sin)

def tangent (f : Cost) (l : List ℕ) : Bool :=
  let k := factor l
  (0:Q).lt k && (0:Q).le f.A && f.E.eq 0 && (k.sq+f.B.sq).le (f.A*k).sq

def charge (f h : Cost) (j : ℕ) (a b u : Q) : Bool :=
  (f.B*(b-a).sq).le (2*b.x*(f.due u.d u.x-h.due u.d ((spin j).cos*u.x)))

@[simp] theorem due_val (f : Cost) (d x : Q) :
    (f.due d x).val = f.val.amount 1 d.val x.val := by
  simp [due,val,Face.amount]

@[simp] theorem pull_val (f : Cost) (k : Q) : (f.pull k).val = f.val.pull k.val := by
  simp [pull,val,Face.pull]

@[simp] theorem dominates_iff (f g : Cost) (c : Q) :
    f.dominates g c = true ↔ f.val.Dominates g.val c.val := by
  simp [dominates,Face.Dominates,val]

@[simp] theorem dual_iff (f g h : Cost) (n : ℕ) : f.dual g h n = true ↔
    Face.Dual (Real.cos (n*pulse.θ)) (Real.sin (n*pulse.θ)) f.val g.val h.val := by
  simp [dual,(spin_values n).1,(spin_values n).2,Face.Dual,and_assoc]
  rfl

theorem tangent_iff (f : Cost) (l : List ℕ) (h : ∀ n ∈ l, n ≤ 86) :
    f.tangent l = true ↔ Face.Tangent (Tree.product pulse l) f.val := by
  simp [tangent,Face.Tangent,val,factor_val h,and_assoc]

theorem charge_le {f h : Cost} {j : ℕ} (hj : j ≤ 86)
    {a b u : Q} (hb : 0 ≤ b.val) (hb' : b.val < 1) (he : f.charge h j a b u = true) :
    h.val.amount 1 (D u.val) (pulse.ks j*X u.val) ≤
      f.val.amount 1 (D u.val) (X u.val) - f.val.B*slack a.val b.val := by
  simp only [charge,Q.le_iff,Q.mul_val,Q.sq_val,Q.sub_val,Q.two,Q.x_val,Q.d_val,due_val,
    k_value hj] at he
  rw [le_sub_comm,slack,← mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num) (X_pos hb hb'))]
  exact he.trans_eq (mul_comm _ _)

end Cost
end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.Cost.dual_iff
#print axioms QuantumLearning.GatePair.Gap.Check.Cost.charge_le
