import ResetBridgeFiniteSlots
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open Finset
variable {B P κ Ω I D T A : Type}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D]
  {n : ℕ} {ε η : ℝ}
  {H : Mat (Half B × P)} {ha : Admissible H}
  {t : Block.Tester Ω I (Mat D)} {w : Wires I (B × P) (Mat D)}
  {q : Coordinates (Half B × P) κ}
omit [Nonempty B] [Nonempty P]

variable {i j : I}

lemma pair_sandwich (w : Wires I (B × P) (Mat D)) (hij : i ≠ j)
    (m : Model (B × P) (Half B × P)) (C E : Mat (Half B × P)) :
    w.power m.S * (w.put i (m.tangent C) * w.put j (m.tangent E)) * w.power m.S =
      w.put i (m.signed C) * (w.put j (m.signed E) * twoRest w m.X i j) := by
  rw [← w.pack_sparse i (m.tangent C), ← w.pack_sparse j (m.tangent E)]
  simp only [Wires.power,Wires.pack_mul]
  rw [w.pack_erase (mem_univ i),
    w.pack_erase (show j ∈ univ.erase i from mem_erase.mpr ⟨hij.symm,mem_univ _⟩)]
  simp only [Wires.sparse,hij,hij.symm,↓reduceIte,one_mul,mul_one,m.sandwich_tangent]
  refine congrArg (fun Z => w.put i (m.signed C) * (w.put j (m.signed E) * Z)) ?_
  apply w.pack_congr
  intro k hk
  simp only [mem_erase,mem_univ,and_true] at hk
  simp [hk.1,hk.2,Model.X]

lemma Independent.zero (h : Independent t w) (aa : Admissible H) (hij : i ≠ j)
    (C E : Mat (Half B × P)) :
    let m := family H aa
    t.event univ (w.power m.S *
      (w.put i (m.tangent C) * w.put j (m.tangent E)) * w.power m.S) = 0 := by
  intro m
  rw [pair_sandwich w hij]
  exact h.double_zero hij (family_device H aa) C E

theorem Independent.cancels (h : Independent t w) (aa : Admissible H) :
    Coherent.Cancels (h.total aa) := by
  let m := family H aa
  intro i j hij
  have he : t.event univ (w.power m.S * Block.swap m w i j * w.power m.S) = 0 := by
    simp only [Block.swap, Finset.mul_sum, Finset.sum_mul, map_sum]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => h.zero aa hij _ _
  have hr := congrArg Complex.re he
  simp only [Tester.event_apply, Complex.re_sum, Complex.zero_re] at hr
  simp only [Tester.weighted_re]
  exact hr

theorem Independent.fisher (h : Independent t w) (aa : Admissible H)
    (q : Coordinates (Half B × P) κ) :
    t.fisher q (family H aa) w ≤ 2 * Fintype.card (Half B × P) * Fintype.card I := by
  have hg : Active.Ignores t (family H aa) w (fun _ => univ) :=
    fun _ _ hc => (hc (mem_univ _)).elim
  have hs := Coherent.fisher (h.total aa) (h.cancels aa) hg q
  simpa only [Active.cost,card_univ,← Finset.sum_mul,Tester.p_sum (h.total aa),one_mul]
    using hs

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.pair_sandwich
#print axioms QuantumLearning.Reset.FinitePorts.Independent.cancels
#print axioms QuantumLearning.Reset.FinitePorts.Independent.fisher
