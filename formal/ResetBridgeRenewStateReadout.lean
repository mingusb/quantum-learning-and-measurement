import ResetBridgeRenewDetect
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

open Testing.State

theorem Future.state_readout (h : Future (states A) L P) (hs : Schedules m L) :
    ∃ G : Ω → Mat (Fin m → A), POVM G ∧
      ∀ y ρ, P y (Testing.State.process ρ) = rp (G y) (copies m ρ) := by
  obtain ⟨H,hp,hn,rfl⟩ := h.test hs
  let a := (Fintype.card (Fin m → A) : ℂ)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun y => a • H y,⟨fun y => (hp y).smul (by unfold a; positivity),?_⟩,?_⟩
  · rw [← Finset.smul_sum,joint_flat.mp hn]
    exact smul_inv_smul₀ ha _
  intro y ρ
  simp only [outcomes,id_eq,scale_copies]
  simp only [Testing.State.process,rp,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem Broad.state_readout (h : Broad (states A) L P) (hs : Schedules m L) :
    ∃ G : Ω → Mat (Fin m → A), POVM G ∧
      ∀ y ρ, ρ.PosSemidef → ρ.trace = 1 →
        P y (Testing.State.process ρ) = rp (G y) (copies m ρ) := by
  obtain ⟨Q,hq,he⟩ := h.finite hs
  obtain ⟨G,hG,hd⟩ := hq.state_readout hs
  exact ⟨_,hG,fun y ρ hp ht => (he _ _ (process_valid hp ht)).symm.trans (hd y ρ)⟩

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.Future.state_readout
#print axioms QuantumLearning.Reset.Renewal.Broad.state_readout
