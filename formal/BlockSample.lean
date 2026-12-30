import BlockScheme

/-!
# Coherent-block sample lower bound

Start with a fixed adaptive scheme of finite-dimensional quantum laboratories.
A lower bound for uniform binary Choi tests already forces the order
D³ / (√R ε²), where D = |B × P| and R is the maximum block size.
The same estimate holds when the sample budget is only in expectation.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable {R : ℕ} {Ω : Type v} [Fintype Ω] {p : Mat (Half B × P) → Ω → ℝ} {c : Ω → ℕ}
  {ε : ℝ} {Y : Ω → Mat (B × P)}

omit [DecidableEq B] [Nonempty B] in
theorem half_nonempty (hb : 2 ≤ Fintype.card B) : Nonempty (Half B) :=
  Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega)

omit [DecidableEq B] [DecidableEq P] [Nonempty B] [Nonempty P] in
theorem real_dimension (P : Type u) [Fintype P] (hb : 2 ≤ Fintype.card B) :
    (Fintype.card (B × P) : ℝ) ≤ 3 * (Fintype.card (Half B × P) : ℝ) := by
  exact_mod_cast dimension P hb

theorem information_needed (hb : 2 ≤ Fintype.card B) {L : ℝ}
    {q : Coordinates (Half B × P) κ} (hp : Regular q p L)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : Learns (split P (halves B)) p Y ε) :
    (Fintype.card (B × P) : ℝ) ^ 3 < 27 * L * (scale * ε) ^ 2 := by
  let : Nonempty (Half B) := half_nonempty hb
  have h := operational hp (doubles P (halves B)) (dimension P hb) he he' hs
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (real_dimension P hb) 3)
  rw [mul_pow]
  linarith only [h]

namespace Scheme

/-- Expected charge bound, allowing the number of specimens to depend on
outcomes both within each block and between blocks. -/
theorem lower_expected (h : Scheme B P R p c) (hb : 2 ≤ Fintype.card B)
    {N : ℝ} (hc : ∀ H, Admissible H → ∑ y, p H y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : Learns (split P (halves B)) p Y ε) :
    (Fintype.card (B × P) : ℝ) ^ 3 <
      324 * scale ^ 2 * N * Real.sqrt R * ε ^ 2 := by
  have hi := information_needed hb (h.expected (Coordinates.canonical _) hc) he he' hs
  convert hi using 1
  ring

/-- The block-size-dependent lower bound for pathwise sample budgets. -/
theorem lower (h : Scheme B P R p c) (hb : 2 ≤ Fintype.card B)
    {N : ℕ} (hc : ∀ y, c y ≤ N) (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : Learns (split P (halves B)) p Y ε) :
    (Fintype.card (B × P) : ℝ) ^ 3 <
      324 * scale ^ 2 * N * Real.sqrt R * ε ^ 2 := by
  have hi := information_needed hb (h.sample (Coordinates.canonical _) hc) he he' hs
  convert hi using 1
  ring

end Scheme
end Last

#print axioms Last.Scheme.lower
#print axioms Last.Scheme.lower_expected

end QuantumLearning.Block

