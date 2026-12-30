import BlockStrategy

/-!
# Distance between deterministic Choi matrices

The tester distance satisfies the triangle inequality and is at most two.
It separates Hermitian matrices because the normalized trace norm is a
lower bound. The upper bound by the full trace norm needs no dimension
factor in the paper's unnormalized convention.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {Ω : Type v} [Fintype Ω] {pre : Earlier T}
  {E F X Y : Mat (B × T × A)}

namespace Earlier

def dist (pre : Earlier T) (X Y : Mat (B × T × A)) : ℝ := strategyNorm pre (X - Y)

omit [Nonempty A] [Nonempty B] [DecidableEq B] in
theorem dist_symm (pre : Earlier T) (X Y : Mat (B × T × A)) :
    pre.dist X Y = pre.dist Y X := by
  suffices h : responses pre (X - Y) = responses pre (Y - X) from congrArg sSup h
  have he (E : Mat (B × T × A)) : |pair E (X - Y)| = |pair E (Y - X)| := by
    rw [pair_sub, pair_sub, abs_sub_comm]
  ext x
  simp only [responses, Set.mem_ofPred_eq, he]

theorem dist_triangle (pre : Earlier T) (X Y Z : Mat (B × T × A)) :
    pre.dist X Z ≤ pre.dist X Y + pre.dist Y Z := by
  apply strategy_le_iff.mpr
  intro E F h
  have le (K : Mat (B × T × A)) :
      |pair K (X - Z)| ≤ |pair K (X - Y)| + |pair K (Y - Z)| := by
    rw [pair_sub, pair_sub, pair_sub]
    exact abs_sub_le _ _ _
  rw [dist, dist]
  linarith only [le E, le F, h.le (X - Y), h.le (Y - Z)]

theorem dist_nonneg (pre : Earlier T) (X Y : Mat (B × T × A)) : 0 ≤ pre.dist X Y := by
  obtain ⟨_, E, F, h, _⟩ := responses_nonempty pre (X - Y)
  exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h.le _)

theorem dist_le_two (hx : pre.Deterministic X) (hy : pre.Deterministic Y) :
    pre.dist X Y ≤ 2 := by
  apply strategy_le_iff.mpr
  intro E F h
  have le {K : Mat (B × T × A)} (hk : 0 ≤ K) :
      |pair K (X - Y)| ≤ pair K X + pair K Y := by
    have hp : 0 ≤ pair K X := (Complex.nonneg_iff.mp (Registers.trace_positive hk hx.1)).1
    have hq : 0 ≤ pair K Y := (Complex.nonneg_iff.mp (Registers.trace_positive hk hy.1)).1
    rw [pair_sub]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hp, abs_of_nonneg hq])
  linarith only [le h.1, le h.2.1, h.pair_sum hx, h.pair_sum hy]

theorem trace_le_dist (hx : pre.Deterministic X) (hy : pre.Deterministic Y) :
    traceNorm (normalized X - normalized Y) ≤ pre.dist X Y := by
  have hh := strategy_lower pre (hx.1.isSelfAdjoint.sub hy.1.isSelfAdjoint)
  rwa [normalized, smul_sub] at hh

private theorem nondegenerate {D : Type*} [Fintype D] [DecidableEq D] {M : Mat D}
    (h : traceNorm M ≤ 0) : M = 0 := by
  have h₀ := (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg M))
  have hz : Matrix.trace (CFC.abs M) = 0 := by
    rw [← State.pos_value h₀.trace_nonneg]
    exact (congrArg Complex.ofReal (le_antisymm h (traceNorm_nonneg M))).trans Complex.ofReal_zero
  have hh := h₀.trace_eq_zero_iff.mp hz
  rw [← star_mul_self_eq_zero, ← CFC.abs_mul_abs, hh, zero_mul]

theorem dist_eq_zero_iff (hx : pre.Deterministic X) (hy : pre.Deterministic Y) :
    pre.dist X Y = 0 ↔ X = Y := by
  constructor
  · intro h
    have hh := sub_eq_zero.mp (nondegenerate ((trace_le_dist hx hy).trans h.le))
    exact smul_right_injective _ (show invCard (B × T × A) ≠ 0 by
      rw [invCard]
      exact inv_ne_zero (by exact_mod_cast Fintype.card_pos.ne')) hh
  · rintro rfl
    apply le_antisymm _ (pre.dist_nonneg _ _)
    exact strategy_le_iff.mpr fun _ _ _ => by simp [pair]

end Earlier
end Last

#print axioms Last.Earlier.dist_eq_zero_iff
#print axioms Last.Earlier.dist_triangle
#print axioms Last.Earlier.trace_le_dist

end QuantumLearning.Block

