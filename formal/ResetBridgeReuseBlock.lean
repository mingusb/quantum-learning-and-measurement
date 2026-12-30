import ResetBridgeReuseOne

/-!
# Information of every possible future block at one calibrated length
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


theorem block_info (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hm : 0 < m) (hb : 0 < b) :
    jAll V m (blend X Y t) (Y-X) ≤ 10 * charge b m * proxy V X Y b^2 / tau t := by
  have hs := (Precision.design_bounds hv ht (along hx hy)
    (Archive.blend_derivative X Y t) hm).2
  rw [mul_assoc 10,div_eq_mul_inv,mul_assoc 10,← div_eq_mul_inv]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (max_le (proxy_one hv hx hy ht m b) (proxy_phase hv hx hy ht hm hb)) (by norm_num))

theorem calibrated (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hb : 0 < b) :
    jAll V b (blend X Y t) (Y-X) / b ≤ 10 * proxy V X Y b^2 / tau t := by
  have hh := block_info hv hx hy ht hb hb
  rw [charge_short hb le_rfl] at hh
  exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg b)).trans_eq (by field_simp)

theorem single_bound (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hm : 0 < m) (hb : 0 < b)
    {Ω : Type} [Fintype Ω] {H : Ω → Mat (Fin m → n)}
    (hh : ∀ y, (H y).PosSemidef) (hn : normalized V (∑ y, H y)) :
    fisher H (blend X Y t) (Y-X) ≤ 10 * charge b m * proxy V X Y b^2 / tau t := by
  obtain ⟨_,_,hu,hw⟩ := amplitude hx hy ht
  exact (fisher_le_jAll hv (along hx hy t ht) hu ⟨_,hw⟩ hh hn).trans
    (block_info hv hx hy ht hm hb)

end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.block_info
#print axioms QuantumLearning.Reset.Reuse.calibrated
#print axioms QuantumLearning.Reset.Reuse.single_bound
