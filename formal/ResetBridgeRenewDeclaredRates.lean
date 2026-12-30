import ResetBridgeRenewDeclared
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

lemma switch_weight (hc : (1-2*ξ)^2 * weight R l ≤ 4096 * N * ε^2)
    (hw : w ≤ 2 * weight R l) : (1-2*ξ)^2 * w ≤ 8192 * N * ε^2 := by
  linarith only [hc,mul_le_mul_of_nonneg_left hw (sq_nonneg (1-2*ξ))]

theorem declared_rate (hv : traceless V) (h : Rotor V M) (hl : Schedules m L)
    (hr : 0 < R) (he : 0 < ε) (hs : ε ≤ 1/512) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    Records.Rates V L R ε ξ (declaredPrice m R L) := by
  obtain ⟨l,ha,hw⟩ := declared_witness hl R
  have ht := declared_paths hl R
  refine Records.rates_of_sharp ?_ he
    (fun _ hn => switch_weight (Records.required hn h ha hr he hs hξ'.le) hw)
  rcases declared_range hl R with hz|hz
  · rw [hz] at ht ⊢
    exact without_paths hv hr he.le hξ.le ht
  refine sharp_of_bounds he (by linarith) hz
    (with_paths hv hr he hξ (by linarith) (by linarith) ht) ?_
  rintro N ⟨Q,hq,hQ⟩
  exact switch_weight (hQ.required hq h.flag h ha hr he hs hξ'.le) hw

open QuantumLearning.CombFactor

theorem declared_cost {p : List Port} (h : Access p) (ha : inputDim p ≠ 0)
    (ho : outputDim p ≠ 0) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    0 < lowerFactor ξ ∧ 0 < upperFactor (portSpace p) ξ ∧
      ∀ (R : ℕ) (ε : ℝ), 0 < R → 0 < ε → ε ≤ 1/512 →
        ∀ (m : ℕ) (L : Set (List ℕ)), Schedules m L →
          Records.Rates (portSpace p) L R ε ξ ((m:ℝ) + greatest L / R) := by
  let _ := history_nonempty p ha ho
  obtain ⟨_,hu⟩ := h.rotor ha ho
  exact ⟨lower_positive hξ',upper_positive _ _,fun _ _ hr he hs _ _ hl =>
    declared_rate (portSpace_traceless _) hu hl hr he hs hξ hξ'⟩

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.switch_weight
#print axioms QuantumLearning.Reset.Renewal.declared_rate
#print axioms QuantumLearning.Reset.Renewal.declared_cost
