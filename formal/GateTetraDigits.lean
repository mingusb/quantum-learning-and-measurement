import GateTetraChance

/-!
# Rational bounds for the one-device optimum and short certificates for its powers
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


def covers (x : ℝ) (n : ℕ) (l u : ℝ) : Prop := 0 ≤ l ∧ l ≤ x^n ∧ x^n ≤ u

lemma covers_first (x : ℝ) (h : 0 ≤ x) : covers x 1 x x := by
  simp [covers,h]

lemma covers_mul {x : ℝ} {m n : ℕ} {l u a b : ℝ} (h : covers x m l u)
    (k : covers x n a b) (r s : ℝ) (hr : 0 ≤ r) (hrl : r ≤ l*a) (hsu : u*b ≤ s) :
    covers x (m+n) r s := by
  rw [covers,pow_add]
  have hm := h.1.trans h.2.1
  have hn := k.1.trans k.2.1
  exact ⟨hr,hrl.trans (mul_le_mul h.2.1 k.2.1 k.1 hm),
    (mul_le_mul h.2.2 k.2.2 hn (hm.trans h.2.2)).trans hsu⟩

theorem optimum_digits :
    0.99984505079 < optimum ∧ optimum < 0.99984505080 := by
  have h := c_sq
  have h0 : 0 ≤ c := Real.sqrt_nonneg _
  norm_num [b,a] at h
  have hl : 0.4963678736638 < c := by nlinarith
  have hu : c < 0.4963678736640 := by nlinarith
  unfold optimum right
  norm_num [b,a]
  constructor <;> nlinarith

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.covers_first
#print axioms QuantumLearning.GateTetra.covers_mul
#print axioms QuantumLearning.GateTetra.optimum_digits

