import ResetBridgeFractions
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact rational coordinates of the repeated phase
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


namespace Check


def pulse : Angle where
  θ := 2*Real.arctan (94/19575)
  nonneg := mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (by norm_num))
  le := by
    linarith only [Real.arctan_le_self (by norm_num : (0:ℝ) ≤ 94/19575),Real.pi_gt_three]

lemma pulse_pos : 0 < pulse.θ := mul_pos (by norm_num) (Real.arctan_pos.mpr (by norm_num))

lemma pulse_short {n : ℕ} (h : n ≤ 86) : n*pulse.θ < Real.pi/2 := by
  have hh := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h : (n:ℝ) ≤ (86:ℕ)) pulse.nonneg
  simp only [pulse] at hh ⊢
  push_cast at hh
  linarith only [hh,Real.arctan_le_self (by norm_num : (0:ℝ) ≤ 94/19575),Real.pi_gt_three]

lemma pulse_circle (u : ℝ) :
    Real.cos (2*Real.arctan u) = X u ∧ Real.sin (2*Real.arctan u) = D u := by
  have hs := Real.tan_arctan u
  rw [Real.tan_eq_sin_div_cos,div_eq_iff (Real.cos_arctan_pos _).ne'] at hs
  have he := Real.cos_sq_add_sin_sq (Real.arctan u)
  rw [hs] at he
  rw [show 2*Real.arctan u = Real.arctan u + Real.arctan u by ring,
    Real.cos_add,Real.sin_add,hs,X,D]
  constructor <;> field_simp <;> nlinarith only [he,
    congrArg (fun t => u^2*t) he,congrArg (fun t => u*t) he]

structure Spin where
  c : ℤ
  s : ℤ
  d : ℕ
  pos : 0 < d

def Spin.cos (a : Spin) : Q := ⟨a.c,a.d,a.pos⟩
def Spin.sin (a : Spin) : Q := ⟨a.s,a.d,a.pos⟩

def base : Spin :=
  ⟨19575^2-94^2,2*94*19575,19575^2+94^2,by decide⟩

def Spin.turn (a b : Spin) : Spin :=
  ⟨a.c*b.c-a.s*b.s,a.s*b.c+a.c*b.s,a.d*b.d,Nat.mul_pos a.pos b.pos⟩

def spin : ℕ → Spin
  | 0 => ⟨1,0,1,by decide⟩
  | n+1 => (spin n).turn base

lemma turn_cos (a b : Spin) :
    (a.turn b).cos.val = a.cos.val*b.cos.val-a.sin.val*b.sin.val := by
  simp only [Spin.turn,Spin.cos,Spin.sin,Q.val]
  push_cast
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div]

lemma turn_sin (a b : Spin) :
    (a.turn b).sin.val = a.sin.val*b.cos.val+a.cos.val*b.sin.val := by
  simp only [Spin.turn,Spin.cos,Spin.sin,Q.val]
  push_cast
  rw [div_mul_div_comm,div_mul_div_comm,← add_div]

lemma base_values : base.cos.val = Real.cos pulse.θ ∧ base.sin.val = Real.sin pulse.θ := by
  simp only [pulse,(pulse_circle _).1,(pulse_circle _).2]
  norm_num [base,Spin.cos,Spin.sin,Q.val,X,D]

theorem spin_values (n : ℕ) :
    (spin n).cos.val = Real.cos (n*pulse.θ) ∧ (spin n).sin.val = Real.sin (n*pulse.θ) := by
  induction n with
  | zero => norm_num [spin,Spin.cos,Spin.sin,Q.val]
  | succ n ih =>
    rw [spin,turn_cos,turn_sin,base_values.1,base_values.2,ih.1,ih.2,
      Nat.cast_add_one,add_mul,one_mul,Real.cos_add,Real.sin_add]
    exact ⟨rfl,rfl⟩

theorem k_value {n : ℕ} (h : n ≤ 86) : (spin n).cos.val = pulse.ks n := by
  rw [(spin_values _).1,Angle.ks,capped,min_eq_right (pulse_short h).le]

end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.spin_values
#print axioms QuantumLearning.GatePair.Gap.Check.k_value
