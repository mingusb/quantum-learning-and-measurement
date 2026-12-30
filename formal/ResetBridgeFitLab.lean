import ResetBridgeFitQuadrature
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

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}


abbrev Eval (n α : Type) := Mat n → (α → ℝ) → ℝ
abbrev Model (V : Submodule ℝ (Mat n)) := {X // proc V X}

def ret (a : α) : Eval n α := fun _ f => f a
def mapped (p : Eval n α) (g : α → β) : Eval n β := fun X f => p X (fun a => f (g a))
def bind (p : Eval n α) (q : α → Eval n β) : Eval n β :=
  fun X f => p X (fun a => q a X f)
def draw (p : Mat n → Ω → ℝ) : Eval n Ω := fun X g => ∑ i, p X i * g i
def sample (H : Ω → Mat n) := draw (fun X i => rp (H i) X)
def phase (m : ℕ) (Z : Mat n) := draw (fun X i => prob (z Z X ^ m) i)

inductive Lab (V : Submodule ℝ (Mat n)) (R : ℕ) : {α : Type} → ℕ → Eval n α → Prop
  | pure {α : Type} (a : α) : Lab V R 0 (ret a)
  | single {Ω : Type} [Fintype Ω] {H : Ω → Mat n} (hr : 0 < R)
      (hp : ∀ i, (H i).PosSemidef) (ht : tester V (∑ i, H i)) :
      Lab V R 1 (sample H)
  | coherent {m : ℕ} {Z : Mat n} (hm : 0 < m) (hr : m ≤ R) (hz : cross V Z) :
      Lab V R m (phase m Z)
  | chain {α β : Type} {N M : ℕ} {p : Eval n α} {q : α → Eval n β}
      (hp : Lab V R N p) (hq : ∀ a, Lab V R M (q a)) :
      Lab V R (N + M) (bind p q)
  | cap {α : Type} {N M : ℕ} {p : Eval n α}
      (hp : Lab V R N p) (h : N ≤ M) : Lab V R M p

variable {p : Eval n α} {q : α → Eval n β}

omit [Nonempty n] in
theorem Lab.map (hp : Lab V R N p) (g : α → β) : Lab V R N (mapped p g) :=
  Lab.chain (M := 0) (q := fun a => ret (g a)) hp (fun _ => .pure _)

omit [Nonempty n] in
theorem Lab.change (hp : Lab V R N p) (h : N = M) : Lab V R M p := hp.cap h.le

omit [Nonempty n] in
lemma sample_law (hp : ∀ i, (H i).PosSemidef) (ht : tester V (∑ i, H i))
    (hx : proc V X) :
    (∀ i, 0 ≤ rp (H i) X) ∧ ∑ i, rp (H i) X = 1 := by
  refine ⟨fun i => rp_nonneg (hp i) hx.1, ?_⟩
  simp only [rp_comm _ X, ← rp_sum, ht.rp_eq hx]

omit [Nonempty n] in
lemma phase_law (hz : cross V Z) (hx : proc V X) (m : ℕ) :
    (∀ i, 0 ≤ prob (z Z X ^ m) i) ∧ ∑ i, prob (z Z X ^ m) i = 1 := by
  exact ⟨prob_nonneg (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz.disk hx)),
    prob_sum _⟩

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.Lab.map
#print axioms QuantumLearning.Reset.Reuse.Fit.phase_law
