import BlockCoherent
import BlockSmooth

/-!
# Cancellation for the uncut information estimate

Contraction of two distinct tangents has total mass zero. The stopped tree
proves this directly from the zero output trace of each tangent. No bound
on the coherent block size appears in the result.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower Registers

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P] [Fintype M] [DecidableEq M]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Ω I : Type v} [Fintype Ω] [Fintype I] [DecidableEq I]

namespace BlockRun

variable (r : BlockRun Ω I B P M) (H : Mat (Half B × P)) (ha : Admissible H)
    (q : Coordinates (Half B × P) κ)

private theorem pair_zero (m : Model (B × P) (Half B × P))
    (hs : ∀ G, traceOut (m.signed G) = 0) (hx : Device m.X) {i j : I} (hij : i ≠ j)
    (C E : Mat (Half B × P)) :
    let w := wires I (B × P)
    r.test.event univ (w.power m.S *
      (w.put i (m.tangent C) * w.put j (m.tangent E)) * w.power m.S) = 0 := by
  intro w
  rw [← w.pack_sparse i (m.tangent C), ← w.pack_sparse j (m.tangent E),
    Wires.power, Wires.pack_mul, Wires.pack_mul, Wires.pack_mul,
    Tester.event_apply, show w = wires I (B × P) from rfl, packed]
  simp only [r.test_eq]
  apply r.circuit.tail_zero
  · intro k _
    by_cases hki : k = i
    · subst k
      right
      simp [Wires.sparse, hij, m.sandwich_tangent, hs]
    by_cases hkj : k = j
    · subst k
      right
      simp [Wires.sparse, hij.symm, m.sandwich_tangent, hs]
    left
    simpa only [Model.X, Wires.sparse, ite_eq_right hki, ite_eq_right hkj, one_mul, mul_one]
      using hx
  · exact ⟨i, mem_univ _, by simp [Wires.sparse, hij, m.sandwich_tangent, hs]⟩

theorem single_swap : Coherent.Cancels (r.normalized H ha) := by
  let w := wires I (B × P)
  let m := family H ha
  have hs (G) : traceOut (m.signed G) = 0 := traceOut_signed (halves B) G
  intro i j hij
  have he : r.test.event univ (w.power m.S * swap m w i j * w.power m.S) = 0 := by
    simp only [swap, Finset.mul_sum, Finset.sum_mul, map_sum]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      r.pair_zero m hs (family_device H ha) hij _ _
  have hr := congrArg Complex.re he
  simp only [Tester.event_apply, Complex.re_sum, Complex.zero_re] at hr
  simp only [Tester.weighted_re]
  exact hr

theorem coherent :
    (r.experiment H ha q).info ≤ 2 * Fintype.card (Half B × P) *
      (r.experiment H ha q).mean (fun y => (r.live y).card) := by
  have hs (G) : traceOut ((family H ha).signed G) = 0 := traceOut_signed (halves B) G
  exact Coherent.fisher (r.normalized H ha) (r.single_swap H ha)
    (r.circuit.ignore r.test_eq hs) q

end BlockRun

end Last

#print axioms Last.BlockRun.single_swap
#print axioms Last.BlockRun.coherent

end QuantumLearning.Block

