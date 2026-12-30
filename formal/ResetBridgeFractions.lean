import ResetBridgeSpread

/-!
# Kernel arithmetic for the six-order comparison

Fractions remain unnormalized. Every comparison reduces to one integer
inequality and is connected explicitly to its real interpretation.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


namespace Check


structure Q where
  num : ℤ
  den : ℕ
  pos : 0 < den

namespace Q

def val (a : Q) : ℝ := a.num / (a.den : ℝ)

instance (n : ℕ) : OfNat Q n := ⟨⟨n,1,by decide⟩⟩

instance : Add Q := ⟨fun a b =>
  ⟨a.num*b.den+b.num*a.den,a.den*b.den,Nat.mul_pos a.pos b.pos⟩⟩

instance : Sub Q := ⟨fun a b =>
  ⟨a.num*b.den-b.num*a.den,a.den*b.den,Nat.mul_pos a.pos b.pos⟩⟩

instance : Mul Q := ⟨fun a b =>
  ⟨a.num*b.num,a.den*b.den,Nat.mul_pos a.pos b.pos⟩⟩

instance : Neg Q := ⟨fun a => ⟨-a.num,a.den,a.pos⟩⟩

def sq (a : Q) := a*a

def le (a b : Q) : Bool := decide (a.num*b.den ≤ b.num*a.den)
def lt (a b : Q) : Bool := decide (a.num*b.den < b.num*a.den)
def eq (a b : Q) : Bool := decide (a.num*b.den = b.num*a.den)

def invPos (a : Q) : Q :=
  if h : 0 < a.num then ⟨a.den,a.num.toNat,by omega⟩ else 0

lemma den_pos (a : Q) : 0 < (a.den : ℝ) := Nat.cast_pos.mpr a.pos

@[simp] lemma nat_val (n : ℕ) : (OfNat.ofNat n : Q).val = (n:ℝ) := by
  change ((n:ℤ):ℝ)/(1:ℕ) = (n:ℝ)
  simp

@[simp] lemma add_val (a b : Q) : (a+b).val = a.val+b.val := by
  change (((a.num*b.den+b.num*a.den:ℤ):ℝ)/(a.den*b.den:ℕ)) = _
  push_cast
  rw [val,val]
  have ha := a.den_pos
  have hb := b.den_pos
  field_simp

@[simp] lemma sub_val (a b : Q) : (a-b).val = a.val-b.val := by
  change (((a.num*b.den-b.num*a.den:ℤ):ℝ)/(a.den*b.den:ℕ)) = _
  push_cast
  rw [val,val]
  have ha := a.den_pos
  have hb := b.den_pos
  field_simp

@[simp] lemma mul_val (a b : Q) : (a*b).val = a.val*b.val := by
  change (((a.num*b.num:ℤ):ℝ)/(a.den*b.den:ℕ)) = _
  push_cast
  rw [val,val,mul_div_mul_comm]

@[simp] lemma neg_val (a : Q) : (-a).val = -a.val := by
  change ((-a.num:ℤ):ℝ)/a.den = _
  rw [Int.cast_neg,neg_div,val]

@[simp] lemma sq_val (a : Q) : a.sq.val = a.val^2 := by rw [sq,mul_val,pow_two]

@[simp] lemma le_iff (a b : Q) : a.le b = true ↔ a.val ≤ b.val := by
  rw [le,decide_eq_true_eq,val,val,div_le_div_iff₀ a.den_pos b.den_pos,
    ← Int.cast_le (R := ℝ)]
  push_cast
  rfl

@[simp] lemma lt_iff (a b : Q) : a.lt b = true ↔ a.val < b.val := by
  rw [lt,decide_eq_true_eq,val,val,div_lt_div_iff₀ a.den_pos b.den_pos,
    ← Int.cast_lt (R := ℝ)]
  push_cast
  rfl

@[simp] lemma eq_iff (a b : Q) : a.eq b = true ↔ a.val = b.val := by
  rw [eq,decide_eq_true_eq,val,val,div_eq_div_iff a.den_pos.ne' b.den_pos.ne',
    ← Int.cast_inj (α := ℝ)]
  push_cast
  rfl

lemma inv_val {a : Q} (h : 0 < a.val) : a.invPos.val = 1/a.val := by
  have hp : 0 < a.num := by
    have hx := (lt_div_iff₀ a.den_pos).mp h
    rw [zero_mul] at hx
    exact Int.cast_pos.mp hx
  rw [invPos,dite_eq_left hp,val,val,one_div,inv_div]
  have hc := congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg hp.le)
  push_cast at hc
  simp [hc]

end Q
end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.Q.le_iff
#print axioms QuantumLearning.GatePair.Gap.Check.Q.lt_iff
#print axioms QuantumLearning.GatePair.Gap.Check.Q.inv_val
