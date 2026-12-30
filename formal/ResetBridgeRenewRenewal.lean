import ResetBridgeRenewGroups
open Matrix Finset _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge
open Precision Dyadic

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}
variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}

lemma charge_step {J S : ℝ} (hj : 0 ≤ J) (hs : 0 ≤ S) (hb : 0 < b)
    (hk : k = (b+1)/2) :
    √J / k * S ≤ √(J/b) * (2*S / √b) := by
  have hb' : (0:ℝ) < b := by positivity
  have hk' : 0 < k := by omega
  have hkb : (b:ℝ) ≤ 2*k := by exact_mod_cast (by omega : b ≤ 2*k)
  rw [Real.sqrt_div hj]
  calc
    _ ≤ √J / ((b:ℝ)/2) * S := by gcongr; linarith only [hkb]
    _ = _ := by
      have he := Real.sq_sqrt hb'.le
      field_simp
      rw [he]
      ring

theorem renewal (h : Readout V depth H) (s : Surface V f D) (v : E)
    (hl : ∀ z, 0 < depth z) (hm : ∀ z, depth z ≤ m) (hb : 0 < b) :
    √(earned (record H f) v) ≤ √(allInfo V f D v b / b) *
      (√(2 * mean (base H (f 0)) depth) + 2 * gain (base H (f 0)) depth m / √b) := by
  let k := (b+1)/2
  have hk : 0 < k := by unfold k; omega
  have hk' : k ≤ b := by unfold k; omega
  refine (decompose h s v hk hk' hm).trans ?_
  rw [_root_.mul_add,← Real.sqrt_mul (div_nonneg (J_nonneg s v b) (Nat.cast_nonneg b))]
  exact add_le_add (Real.sqrt_le_sqrt (initial h s hl v hb rfl))
    (charge_step (J_nonneg s v b) (gain_nonneg _ _ _) hb rfl)

lemma quadratic {S C : ℝ} (hc : 0 ≤ C) :
    (√(2*C) + 2*S / √b)^2 ≤ 6 * (C + S^2 / b) := by
  have hh : (2*S / √b)^2 = 4 * (S^2 / b) := by
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  nlinarith only [sq_nonneg (2*√(2*C)-2*S/√b),hh,Real.sq_sqrt (by positivity : 0 ≤ 2*C)]

theorem six (h : Readout V depth H) (s : Surface V f D) (v : E)
    (hl : ∀ z, 0 < depth z) (hm : ∀ z, depth z ≤ m) (hb : 0 < b) :
    earned (record H f) v ≤ 6 * (allInfo V f D v b / b) *
      (mean (base H (f 0)) depth + (gain (base H (f 0)) depth m)^2 / b) := by
  have hi := renewal h s v hl hm hb
  have hj := div_nonneg (J_nonneg s v b) (Nat.cast_nonneg b)
  have hi' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2
  rw [Real.sq_sqrt (earned_nonneg (record_law h s) v),mul_pow,Real.sq_sqrt hj] at hi'
  refine hi'.trans ?_
  rw [_root_.mul_assoc,mul_left_comm 6]
  exact mul_le_mul_of_nonneg_left (quadratic (mean_nonneg (h.nonneg s) _)) hj

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.renewal
#print axioms QuantumLearning.Reset.Renewal.six
