import ResetBridgeRenewTree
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

def permutations (B : Multiset ℕ) : Set (List ℕ) := {l | (l : Multiset ℕ) = B}

theorem realize_stock (hb : Positive B) (he : B.sum = m) :
    ∃ u : Prices.Tree, Stock B u ∧ u.allowed = permutations B ∧ u.Whole m := by
  obtain ⟨u,hu⟩ := hb.tree
  exact ⟨u,hu,Set.ext hu,he ▸ hu.whole⟩

theorem legal_stock (hb : Positive B) (he : B.sum = m) :
    Schedules m (permutations B) := by
  obtain ⟨u,_,ha,hu⟩ := realize_stock hb he
  exact ha ▸ schedules hu

theorem stock_energy (hb : Positive B) : greatest (permutations B) = energy B := by
  obtain ⟨u,hb,ha,_⟩ := realize_stock hb rfl
  rw [← ha,declared_eq,hb.fixed_cost]

theorem fixed_bound (hb : Positive B) (he : B.sum = m) :
    F m (permutations B) / greatest (permutations B) ≤ rho m := by
  obtain ⟨u,hb,ha,hu⟩ := realize_stock hb he
  rw [← ha,stopped_eq hu,declared_eq]
  exact (fixed_max m).2 ⟨B,u,he,hb,rfl⟩

theorem stock_phase (hm : 2 ≤ m) :
    Real.log m / 4 - 15/2 ≤ F m (permutations (sharpStock m)) /
      greatest (permutations (sharpStock m)) := by
  obtain ⟨u,hb,ha,hu⟩ := realize_stock (sharp_positive hm) (sharp_sum m)
  rw [← ha,stopped_eq hu,declared_eq]
  exact sharp_ratio hm hb

theorem stock_sharp (hm : 2 ≤ m) :
    |F m (permutations (sharpStock m)) / greatest (permutations (sharpStock m)) -
      Real.log m / 4| ≤ 15/2 := by
  refine abs_le.mpr ⟨by linarith only [stock_phase hm],?_⟩
  have hh := (abs_le.mp (fixed_sharp hm)).2
  linarith only [hh,fixed_bound (sharp_positive hm) (sharp_sum m)]

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.realize_stock
#print axioms QuantumLearning.Reset.Renewal.legal_stock
#print axioms QuantumLearning.Reset.Renewal.stock_energy
#print axioms QuantumLearning.Reset.Renewal.fixed_bound
#print axioms QuantumLearning.Reset.Renewal.stock_phase
#print axioms QuantumLearning.Reset.Renewal.stock_sharp
