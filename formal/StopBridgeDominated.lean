import StopBridgeChannelInstall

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

theorem opnorm_le_trace (X : Mat D) : ‖X‖ ≤ traceNorm X := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg' X)
  intro x hx
  change ‖act X x‖ ≤ _
  by_cases hz : act X x = 0
  · rw [hz,_root_.norm_zero]
    exact norm_nonneg' _
  let y := (‖act X x‖ : ℂ)⁻¹ • act X x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜:=ℂ) hz
  have hn : ‖ketBra x y‖ ≤ 1 := norm_contraction (ketBra_contract hx hy)
  have hb := witness_trace X hn
  have he : (ketBra x y * X).trace = ⟪y,act X x⟫_ℂ := by
    rw [Matrix.trace_mul_comm,ketBra,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,
      EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [he] at hb
  have hp := norm_ne_zero_iff.mpr hz
  unfold y at hb
  rw [inner_smul_left,map_inv₀,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,norm_mul,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),sq,← mul_assoc,inv_mul_cancel₀ hp,one_mul] at hb
  exact hb

omit [Fintype B] [DecidableEq B] in
lemma apply_bell (C : Mat (B × A)) : applyWith C (choiOp 1) = C := by
  ext i j
  simp [applyWith,choiOp,choiKet,Matrix.vecMulVec_apply,Matrix.one_apply]

theorem Uniform.choi {C T : Mat (B × A)} {ε : ℝ} (h : Uniform C T ε) :
    ‖C - T‖ ≤ 2 * ε * traceNorm (choiOp (1 : Mat A)) := by
  have b := h A (choiOp 1)
  rw [apply_bell,apply_bell] at b
  linarith only [b, opnorm_le_trace (C - T)]

def SecondOrder (U : Mat D) (F G : Mat D → Mat B) : Prop :=
  ∃ c : ℝ, ∀ V : Mat D, Vᴴ * V = 1 → ‖F V - G V‖ ≤ c * ‖V - U‖^2

lemma second_order_self (U : Mat D) (F : Mat D → Mat B) :
    SecondOrder U F F := by
  exact ⟨0,fun _ _ => by simp⟩

theorem Approximates.second {U : Mat D} {S : Simulator D A B} {T : Mat D → Mat (B × A)}
    (h : Approximates m U S T) :
    SecondOrder U (S.install m U) T := by
  refine ⟨3 * (m:ℝ)^2 * traceNorm (choiOp (1 : Mat A)),fun V hv => ?_⟩
  exact (h V hv).choi.trans_eq (by unfold localCost; ring)

#print axioms opnorm_le_trace
#print axioms Approximates.second
end Phase.Radius
