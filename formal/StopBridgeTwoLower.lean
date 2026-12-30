import StopBridgeAmplification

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

def channelScale (m n : ℕ) (δ : ℝ) := min 1 ((n : ℝ)*((m : ℝ)*δ)^2)
def stateScale (m n : ℕ) (δ : ℝ) := min 1 (Real.sqrt n*((m : ℝ)*δ)^2)

theorem amplify_scale (hn : 0 < n) (m : ℕ) (δ : ℝ) {d : ℝ}
    (hd : min 1 (((m : ℝ)*δ)^2) / 3888 ≤ d) :
    channelScale m n δ / 38880 ≤ min 1 ((n : ℝ)*d) / 10 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : channelScale m n δ ≤ 1 := min_le_left _ _
  have h3 : channelScale m n δ ≤ (n : ℝ) * min 1 (((m : ℝ)*δ)^2) := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _),mul_one]
    exact le_min (h2.trans h1) (min_le_right _ _)
  rw [div_le_div_iff₀ (by norm_num) (by norm_num),min_mul_of_nonneg _ _
    (by norm_num : (0:ℝ) ≤ 38880)]
  exact le_min (by linarith only [h2]) (by
    linarith only [h3,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n)])

abbrev Qubit := Fin 2

theorem two_channel_lower (hm : 2 ≤ m) (hn : 0 < n) {δ : ℝ} (hd : 0 ≤ δ)
    (F : Mat (Qubit × Qubit) →ₗ[ℂ] Mat (Qubit × Qubit))
    (hf : ∀ C, Channel C → Channel (F C)) :
    ∃ V : Mat Qubit, Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      channelScale m n δ / 38880 ≤
        echoHalfDiamond (echoChannelCopies n (F (choiOp (pureGate m 1 V))))
          (echoChannelCopies n (choiOp (echoTwo m V))) := by
  obtain ⟨V,hv,hb,he⟩ := echoTwoChannelLower hm hd F hf
  have hg := pureGate_unitary (m:=m) (U:=1) (by simp) hv
  refine ⟨V,hv,hb,(amplify_scale hn m δ he).trans ?_⟩
  exact channel_amplification (hf _ (unitary_channel _ hg)) (echoTwo_unitary m hv) n

theorem two_state_lower (hm : 2 ≤ m) (hn : 0 < n) {δ : ℝ} (hd : 0 ≤ δ)
    (F : Mat (Qubit × Qubit) →ₗ[ℂ] Mat Qubit)
    (hf : ∀ W : Mat Qubit, Wᴴ*W = 1 → (F (choiOp W)).PosSemidef ∧ (F (choiOp W)).trace = 1) :
    ∃ V : Mat Qubit, Vᴴ*V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      stateScale m n δ / 38880 ≤
        traceNorm (copies n (F (choiOp (pureGate m 1 V))) - copies n (echoPlusOut (echoTwo m V)))/2 :=
  echoTwoStateLower hm hn hd F hf

#print axioms two_channel_lower
#print axioms two_state_lower
end Phase.Radius
