import ResetBridgeRenewRatio
import StopBridgeFixedPrice
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}
open Prices Declared
variable {u : Prices.Tree} {a : Choices} {c : ℕ → Prices.Tree} {q : ℕ → ℝ}
  {p : Fin m → ℝ} {B : Multiset ℕ}

theorem schedules (hu : u.Whole m) : Schedules m u.allowed :=
  ⟨u.active,hu,fun _ h => Prices.Tree.positive h⟩

theorem declared_eq (u : Prices.Tree) : greatest u.allowed = u.declared :=
  u.declared_max.csSup_eq

theorem choice_after (a : Choices) (c : ℕ → Prices.Tree) (n : ℕ) :
    (after (Prices.Tree.node a c).allowed n).Nonempty ↔ n ∈ a.set := by
  constructor
  · rintro ⟨l,hl⟩
    exact ((Prices.Tree.cons_allowed _).mp hl).1
  intro hn
  obtain ⟨l,hl⟩ := (c n).active
  exact ⟨l,(Prices.Tree.cons_allowed _).mpr ⟨hn,hl⟩⟩

theorem after_eq (hn : n ∈ a.set) :
    after (Prices.Tree.node a c).allowed n = (c n).allowed := by
  ext l
  exact (Prices.Tree.cons_allowed l).trans (and_iff_right hn)

theorem reward_eq (m : ℕ) (a : Choices) (q : ℕ → ℝ) :
    gain (fun i : a.set => q i) (fun i => i.val) m ^ 2 = reward m a.set q := by
  unfold gain reward survival spanSum Prices.reach
  congr 1
  refine Finset.sum_congr rfl (fun j _ => congrArg Real.sqrt ?_)
  exact Finset.sum_coe_sort a.set (fun i => if j < i then q i else 0)

theorem policy_le (hu : (Prices.Tree.node a c).Whole m) (hq : Weights a.set q) :
    reward m a.set q + ∑ i ∈ a.set, q i * F (m-i) (c i).allowed ≤
      F m (Prices.Tree.node a c).allowed := by
  have hp : ∀ i : a.set, 0 ≤ q i := fun i => hq.nonneg i i.prop
  have ht : ∑ i : a.set, q i = 1 := (Finset.sum_coe_sort a.set q).trans hq.mass
  have hh := history (schedules hu) (depth := fun i : a.set => i.val) hp ht
    (fun i => (choice_after a c i).mpr i.prop)
  rw [reward_eq] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => by rw [atEnd,after_eq i.prop]

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.schedules
#print axioms QuantumLearning.Reset.Renewal.declared_eq
#print axioms QuantumLearning.Reset.Renewal.choice_after
#print axioms QuantumLearning.Reset.Renewal.after_eq
#print axioms QuantumLearning.Reset.Renewal.reward_eq
#print axioms QuantumLearning.Reset.Renewal.policy_le
