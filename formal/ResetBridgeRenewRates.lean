import ResetBridgeRenewSufficient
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

structure Rates (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (R : ℕ) (ε ξ w : ℝ) : Prop where
  lab : sInf (labCosts V L R ε ξ) ∈ labCosts V L R ε ξ
  attained : sInf (stopCosts V L R ε ξ) ∈ stopCosts V L R ε ξ
  classical : sInf (classicalStopCosts V L R ε ξ) ∈ classicalStopCosts V L R ε ξ
  lower : lowerFactor ξ * w / ε^2 ≤ sInf (classicalStopCosts V L R ε ξ)
  middle : sInf (classicalStopCosts V L R ε ξ) ≤ sInf (stopCosts V L R ε ξ)
  finite : sInf (stopCosts V L R ε ξ) ≤ sInf (labCosts V L R ε ξ)
  upper : ((sInf (labCosts V L R ε ξ) : ℕ) : ℝ) ≤ ceilingFactor V ξ * w / ε^2

omit [Nonempty A] in
theorem of_bounds (he : 0 < ε)
    (hh : ∃ N ∈ labCosts V L R ε ξ, (N:ℝ) ≤ ceilingFactor V ξ * w / ε^2)
    (hc : ∀ N ∈ classicalStopCosts V L R ε ξ, (1-2*ξ)^2 * w ≤ 8192 * N * ε^2) :
    Rates V L R ε ξ w := by
  obtain ⟨N,hN,hu⟩ := hh
  have ha := Nat.sInf_mem (Set.nonempty_of_mem hN)
  have hm := Nat.sInf_mem (Set.nonempty_of_mem (lab_subset ha))
  have ht := Nat.sInf_mem (Set.nonempty_of_mem (classic_subset hm))
  exact ⟨ha,hm,ht,lower_scale he (hc _ ht),Nat.sInf_le (classic_subset hm),
    Nat.sInf_le (lab_subset ha),(Nat.cast_le.mpr (Nat.sInf_le hN)).trans hu⟩

theorem stop_rate (hv : traceless V) (h : Rotor V M) (hl : Schedules m L)
    (hr : 0 < R) (he : 0 < ε) (hs : ε ≤ 1/40) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    Rates V L R ε ξ (price m R L) := by
  refine of_bounds he (affordable hv hr he (by linarith) hξ (by linarith) hl) ?_
  intro N hN
  have ht := required hN h hl hr he hs hξ'.le
  linarith only [ht,show 0 ≤ (N:ℝ)*ε^2 by positivity]

open QuantumLearning.CombFactor

theorem stopcost {p : List Port} (h : Access p) (ha : inputDim p ≠ 0)
    (ho : outputDim p ≠ 0) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    0 < lowerFactor ξ ∧ 0 < ceilingFactor (portSpace p) ξ ∧
      ∀ (R : ℕ) (ε : ℝ), 0 < R → 0 < ε → ε ≤ 1/40 →
        ∀ (m : ℕ) (L : Set (List ℕ)), Schedules m L →
          Rates (portSpace p) L R ε ξ ((m:ℝ) + F m L / R) := by
  let _ := history_nonempty p ha ho
  obtain ⟨_,hu⟩ := h.rotor ha ho
  exact ⟨lower_positive hξ',ceiling_positive _ _,fun _ _ hr he hs _ _ hl =>
    stop_rate (portSpace_traceless _) hu hl hr he hs hξ hξ'⟩

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.of_bounds
#print axioms QuantumLearning.Reset.Renewal.stop_rate
#print axioms QuantumLearning.Reset.Renewal.stopcost
