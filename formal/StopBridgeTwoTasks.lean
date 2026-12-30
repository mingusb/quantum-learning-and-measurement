import StopBridgeTwoRotations

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

def stateLoss {m : ℕ} (n : ℕ) (U : Mat D) (K : Matrix (B × ι) (Slots m D) ℂ)
    (S : Simulator D Unit B) (V : Mat D) :=
  traceNorm (copies n (installed S m U V) - copies n (state K V)) / 2

def channelLoss {m : ℕ} (n : ℕ) (U : Mat D) (K : Matrix (B × ι) (Slots m D × A) ℂ)
    (S : Simulator D A B) (V : Mat D) :=
  distance (many n (S.install m U V)) (many n (output K V))

def Around (U : Mat D) (δ : ℝ) (V : Mat D) := Vᴴ * V = 1 ∧ ‖V - U‖ ≤ δ

theorem common_lower (hm : 2 ≤ m) :
    ∃ K : Matrix (Qubit × Qubit) (Slots m Qubit × Qubit) ℂ, ChannelTest K ∧
      JointTester (fun _ : Unit => (channelSlice K plus)ᴴ * channelSlice K plus) ∧
      ∀ (n : ℕ) (δ : ℝ), 0 < n → 0 ≤ δ →
        (∀ S : Simulator Qubit Unit Qubit, ∃ V, Around 1 δ V ∧
          stateScale m n δ / 38880 ≤ stateLoss n 1 (channelSlice K plus) S V) ∧
        (∀ S : Simulator Qubit Qubit Qubit, ∃ V, Around 1 δ V ∧
          channelScale m n δ / 38880 ≤ channelLoss n 1 K S V) := by
  obtain ⟨K,hk,he⟩ := two_tester m
  refine ⟨K,hk,hk plus plus_unit,fun n δ hn hd => ⟨fun S => ?_,fun S => ?_⟩⟩
  · obtain ⟨V,hv,hb,hh⟩ := obstruction_state hm hn hd S
    refine ⟨V,⟨hv,hb⟩,?_⟩
    rw [stateLoss,plus_output,he V hv]
    have hr : echoTwoPlus (choiOp (echoTwo m V)) = echoPlusOut (echoTwo m V) :=
      echoTwoPlus_choi _
    rw [hr]
    exact hh
  · obtain ⟨V,hv,hb,hh⟩ := obstruction_channel hm hn hd S
    refine ⟨V,⟨hv,hb⟩,?_⟩
    rw [channelLoss,he V hv]
    exact hh

#print axioms common_lower
end Phase.Radius
