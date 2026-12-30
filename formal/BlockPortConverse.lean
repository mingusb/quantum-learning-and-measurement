import BlockNetwork
import BlockConverse

/-!
# Converse for interleaved experiments

The cap and the sample budget count fresh specimens. Any finite laboratory
memory size is permitted and the next specimen and port may depend on the
full record. Interleavings preserve the order of each specimen's own ports.
Both terms in the conclusion have absolute constants.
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
  {Ω : Type v} [Fintype Ω] {r : ℕ} {p : Mat (B × T × A) → Ω → ℝ}
  {c : Ω → ℕ} {ε : ℝ} {pre : Earlier T}
  {Z : Ω → Mat (B × T × A)}

namespace Network

theorem trace_expected (h : Network B (pre.start A) r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℝ} (hc : ∀ X, Device X → ∑ y, p X y * (c y : ℝ) ≤ N)
    (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : pre.TraceSuccess p Z ε) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    D ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 := by
  obtain ⟨a, ha, hcost⟩ := h.simulate
  refine ha.trace_expected hb ?_ he he' hs
  intro X hx
  refine le_trans ?_ (hc X hx)
  exact sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcost y) ((h.distribution hx).1 y)

theorem trace_lower (h : Network B (pre.start A) r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℕ} (hc : ∀ y, c y ≤ N) (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    (hs : pre.TraceSuccess p Z ε) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    D ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 := by
  obtain ⟨a, ha, hcost⟩ := h.simulate
  exact ha.trace_lower hb (fun y => (hcost y).trans (hc y)) he he' hs

theorem testing_lower (h : Network B (pre.start A) r p c) (hb : 2 ≤ Fintype.card B)
    {N : ℕ} (hc : ∀ y, c y ≤ N) (he : 0 < ε) (he' : scale * ε ≤ 1 / 2)
    {Y : Ω → Mat (B × T × A)} (hs : pre.Successful p Y ε) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 < 18 * scale ^ 2 * N * ε ^ 2 ∧
    D ^ 3 < 324 * scale ^ 2 * N * Real.sqrt r * ε ^ 2 := by
  obtain ⟨a, ha, hcost⟩ := h.simulate
  exact ha.testing_lower hb (fun y => (hcost y).trans (hc y)) he he' hs

end Network
end Last

#print axioms Last.Network.trace_expected
#print axioms Last.Network.trace_lower
#print axioms Last.Network.testing_lower

end QuantumLearning.Block

