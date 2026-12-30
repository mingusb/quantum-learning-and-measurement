import ResetBridgeRenewLogarithmic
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

open QuantumLearning.CombFactor

theorem memory_threshold {p : List Port} (h : Access p)
    (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hξ : 0 < ξ) (hξ' : ξ < 1/2)
    (hr : 0 < R) (he : 0 < ε) (hs : ε ≤ 1/40)
    (hl : Schedules m L) (hb : F m L / m ≤ R) :
    lowerFactor ξ * m / ε^2 ≤ classicalCalls (portSpace p) L R ε ξ ∧
    classicalCalls (portSpace p) L R ε ξ ≤ stoppedCalls (portSpace p) L R ε ξ ∧
    stoppedCalls (portSpace p) L R ε ξ ≤ (2 * ceilingFactor (portSpace p) ξ) * m / ε^2 := by
  have hu : price m R L ≤ 2*m := by
    rcases Nat.eq_zero_or_pos m with hm|hm
    · subst m
      simp [price,F_zero]
    exact sufficient_memory hm hr hb
  have hh := (stopcost h ha ho hξ hξ').2.2 R ε hr he hs m L hl
  obtain ⟨ha',hb',hc'⟩ := stopped_interval hh
  refine ⟨?_,hb',hc'.trans ?_⟩
  · exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (price_ge m R L) (lower_positive hξ').le) (sq_nonneg _)) ha'
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hu (ceiling_positive (portSpace p) ξ).le).trans_eq (by ring))
    (sq_nonneg _)

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.memory_threshold
