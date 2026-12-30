import LearnBridgeAccurate
import LearnBridgeProjection

/-!
# Transfer from relative matrix order to all future tests
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last Lower
open scoped Kronecker

universe u

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y H : Mat (B × T × A)}

section
variable {D : Type*} [Fintype D] [DecidableEq D] {K M N : Mat D} {a δ : ℝ}

theorem mass_mono (hk : 0 ≤ K) (h : M ≤ N) : mass K M ≤ mass K N := by
  have h' := mass_nonneg (sub_nonneg.mpr h) hk
  rw [mass_sub, sub_nonneg, mass_comm M, mass_comm N] at h'
  exact h'

theorem mass_interval (hk : 0 ≤ K) (h : -(a • N) ≤ M ∧ M ≤ a • N) :
    |mass K M| ≤ a * mass K N := by
  have h₁ := mass_mono hk h.1
  have h₂ := mass_mono hk h.2
  rw [mass_comm K (-(a • N)), ← neg_smul, mass_smul, mass_comm N, neg_mul] at h₁
  rw [mass_comm K (a • N), mass_smul, mass_comm N] at h₂
  exact abs_le.mpr ⟨h₁, h₂⟩

omit [DecidableEq D] in
theorem real_normalized (M : Mat D) : normalized M = (Fintype.card D : ℝ)⁻¹ • M := by
  rw [← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rfl

def rescale (M : Mat D) := (Fintype.card D : ℝ) • M

theorem scaled_effect [Nonempty D] (hk : 0 ≤ K) (h : Accurate (normalized M) N δ) :
    |pair K (rescale N - M)| ≤ (8 * δ) * (pair K M + pair K 1) := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := by positivity
  have he : rescale N - M = (Fintype.card D : ℝ) • (N - normalized M) := by
    rw [smul_sub, real_normalized, smul_inv_smul₀ hd]
    rfl
  change |mass K (rescale N - M)| ≤ (8 * δ) * (mass K M + mass K 1)
  rw [he, mass_comm, mass_smul, mass_comm _ K, abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (mass_interval hk h) (by positivity :
      0 ≤ (Fintype.card D : ℝ))).trans_eq ?_
  rw [mass_comm K (reference _ _), reference, real_normalized, mass_add, mass_smul, mass_smul,
    mass_comm M, mass_comm 1, ← mul_add, mul_left_comm, mul_inv_cancel_left₀ hd]

end

theorem raw_strategy {δ : ℝ} (hx : pre.Deterministic X)
    (h : Accurate (normalized X) H δ) :
    pre.dist (rescale H) X ≤ 16 * δ := by
  apply strategy_le_iff.mpr
  intro E F hEF
  refine (add_le_add (scaled_effect hEF.1 h) (scaled_effect hEF.2.1 h)).trans ?_
  rw [← mul_add, add_add_add_comm, hEF.pair_sum hx, hEF.pair_sum (physical_one pre)]
  exact le_of_eq (by ring)

theorem all_tests {ε : ℝ} (hx : pre.Deterministic X)
    (h : Accurate (normalized X) H (ε/16)) :
    pre.dist X (nearest pre (rescale H)) / 2 ≤ ε := by
  linarith only [nearest_bound hx (rescale H), raw_strategy hx h]

theorem all_effects {ε : ℝ} (hx : pre.Deterministic X)
    (h : Accurate (normalized X) H (ε/16))
    {Ω : Type*} [Fintype Ω] (f : Ω → Mat (B × T × A)) (hf : Effects pre f) :
    (∑ y, |pair (f y) X - pair (f y) (nearest pre (rescale H))|) / 2 ≤ ε := by
  simp_rw [← pair_sub]
  exact (div_le_div_of_nonneg_right (hf.le _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (all_tests hx h)

#print axioms scaled_effect
#print axioms raw_strategy
#print axioms all_tests
#print axioms all_effects

end QuantumLearning.Block.Learn
