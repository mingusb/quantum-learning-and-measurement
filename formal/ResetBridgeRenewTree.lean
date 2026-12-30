import ResetBridgeRenewWeights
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

theorem stopped_eq (hu : u.Whole m) : F m u.allowed = u.stopped := by
  induction u generalizing m with
  | endRun =>
    have hm := hu [] (by simp [Prices.Tree.allowed])
    rw [← hm,List.sum_nil,F_zero,Prices.Tree.stop_value]
  | node a c ih =>
    have he (q : ℕ → ℝ) :
        ∑ i ∈ a.set, q i * F (m-i) (c i).allowed =
        ∑ i ∈ a.set, q i * (c i).stopped := by
      exact Finset.sum_congr rfl fun i hi => by rw [ih i (hu.child hi).2]
    apply le_antisymm
    · have hm : 0 < m := (a.positive _ a.last_mem).trans_le hu.limit
      obtain ⟨p,hp,hf⟩ := (bellman (active (schedules hu) hm)).1
      rw [hf,duration_objective hp,he]
      exact Prices.Tree.policy a c hu.limit (duration_weights hp)
    obtain ⟨q,hq,hf⟩ := Prices.Tree.bellman a c hu.limit
    rw [hf,← he]
    exact policy_le hu hq

theorem realize (hl : Schedules m L) :
    ∃ u : Prices.Tree, u.allowed = L ∧ u.Whole m ∧
      F m L = u.stopped ∧ greatest L = u.declared := by
  have hf : Prices.Family m L := ⟨hl.nonempty,hl.total,hl.positive⟩
  obtain ⟨u,rfl⟩ := hf.realized
  exact ⟨u,rfl,hl.total,stopped_eq hl.total,declared_eq _⟩

theorem phase_optimal (hl : Schedules m L) :
    ∃ u : Prices.Tree, u.allowed = L ∧ u.Whole m ∧ greatest L = u.declared ∧
      IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
        StopBridge.Physical u.layout P ∧ StopFilter.information (observe 1 P) = z} (F m L) := by
  obtain ⟨u,hu,hw,hs,hd⟩ := realize hl
  exact ⟨u,hu,hw,hd,hs.symm ▸ u.optimal⟩

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.stopped_eq
#print axioms QuantumLearning.Reset.Renewal.realize
#print axioms QuantumLearning.Reset.Renewal.phase_optimal
