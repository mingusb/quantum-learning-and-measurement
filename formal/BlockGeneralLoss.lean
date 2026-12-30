import BlockApproximation

/-!
# Lower bound for measurable laboratories

A Lipschitz loss which controls the binary tests suffices. For each
strictly larger threshold apply the finite replacement theorem and the
finite adaptive converse. Taking the right limit costs no constant.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

open Lower

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {p : Source B P → Set Ω → ℝ}

open Filter
open scoped Topology

private theorem recover {a b c d ε : ℝ} (he : scale * ε < 1 / 2)
    (h : ∀ e, ε < e → scale * e ≤ 1 / 2 → a < b * e ^ 2 ∧ c < d * e ^ 2) :
    a ≤ b * ε ^ 2 ∧ c ≤ d * ε ^ 2 := by
  have hi : Tendsto (fun e => e) (𝓝[>] ε) (𝓝 ε) := nhdsWithin_le_nhds
  have ha := (tendsto_const_nhds (x := scale) |>.mul hi).eventually_lt_const he
  have hb : ∀ᶠ e in 𝓝[>] ε, ε < e := eventually_mem_nhdsWithin
  have hh := (ha.and hb).mono (fun e hx => h e hx.2 hx.1.le)
  exact ⟨ge_of_tendsto ((hi.pow 2).const_mul b) (hh.mono fun _ hx => hx.1.le),
    ge_of_tendsto ((hi.pow 2).const_mul d) (hh.mono fun _ hx => hx.2.le)⟩

theorem Learner.tradeoff (h : Learner r n p) (hb : 2 ≤ Fintype.card B)
    {ε : ℝ} (he : 0 < ε) (he' : scale * ε < 1 / 2)
    (Y : Ω → Mat (B × P)) (loss : Source B P → Ω → ℝ)
    (hl : ∀ X Z y, loss X y ≤ ‖X.val - Z.val‖ + loss Z y)
    (hm : ∀ X e, MeasurableSet {y | loss X y ≤ e})
    (hs : ∀ X, 1 / 2 ≤ p X {y | loss X y ≤ ε})
    (hg : ∀ X y e, loss X y ≤ e → BinaryClose X.val (Y y) e) :
    let D : ℝ := Fintype.card (B × P)
    D ^ 2 ≤ 18 * scale ^ 2 * n * ε ^ 2 ∧
    D ^ 3 ≤ 324 * scale ^ 2 * n * Real.sqrt r * ε ^ 2 := by
  apply recover he'
  intro e ht ht'
  obtain ⟨R, hc, ha⟩ := h.approximate loss hl hm ht hs
  refine R.run.tradeoff (Y := Y ∘ R.output) hb hc (he.trans ht) ht' ?_
  intro X hx
  exact (ha ⟨X, hx⟩).mono fun a hh => hg ⟨X, hx⟩ (R.output a) _ hh

end Last

#print axioms Last.Learner.tradeoff

end QuantumLearning.Block

