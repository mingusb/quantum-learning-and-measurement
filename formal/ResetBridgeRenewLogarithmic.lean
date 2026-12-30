import ResetBridgeRenewStockCost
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

open Filter QuantumLearning.CombFactor

theorem logarithmic_cost {p : List Port} (h : Access p)
    (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      Positive (sharpStock m) ∧ (sharpStock m).sum = m ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1/512 →
        boundedCost (portSpace p) (permutations (sharpStock m)) 1 ε ξ
          (c * Real.log m) (C * Real.log m)) ∧
      (∀ B : Multiset ℕ, Positive B → B.sum = m →
        ∀ (R : ℕ) (ε : ℝ), 0 < R → 0 < ε → ε ≤ 1/512 →
          stoppedCalls (portSpace p) (permutations B) R ε ξ /
            declaredCalls (portSpace p) (permutations B) R ε ξ ≤ C * Real.log m) := by
  let _ := history_nonempty p ha ho
  obtain ⟨_,hu⟩ := h.rotor ha ho
  have hv := portSpace_traceless p
  have hc := div_pos (lower_positive hξ') (upper_positive (portSpace p) ξ)
  have hC := div_pos (ceiling_positive (portSpace p) ξ) (lower_positive hξ')
  refine ⟨_,_,div_pos hc (show (0:ℝ) < 16 by norm_num),hC,?_⟩
  have ht : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop 60)] with m hm hh
  change 60 ≤ Real.log m at hh
  have hlo : Real.log m/16 ≤ Real.log m/8 - 15/4 := by linarith
  have hhi : Real.log m/4 + 15/2 ≤ Real.log m := by linarith
  refine ⟨sharp_positive hm,sharp_sum m,?_,?_⟩
  · intro ε he hs
    obtain ⟨hp,hl,hm',hh⟩ := sharp_cost hv hu hm he hs hξ hξ'
    refine ⟨hp,?_,hm',hh.trans (mul_le_mul_of_nonneg_left hhi hC.le)⟩
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hlo hc.le).trans hl)
  intro B hb hw R ε hr he hs
  exact (fixed_cost hv hu hm hb hw hr he hs hξ hξ').2.2.2.trans
    (mul_le_mul_of_nonneg_left hhi hC.le)

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.logarithmic_cost
