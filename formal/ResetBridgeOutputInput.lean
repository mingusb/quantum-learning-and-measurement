import ResetBridgeOutputPerpendicular
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Phase.Metrology
variable {W : Matrix b (Slots m n × a) ℂ}
  {L : Matrix (n × r) a ℂ} {J : Matrix (b × Fin m) (n × r) ℂ}
variable {T S A : Ket b} {x : Ket a}

omit [DecidableEq b] in
theorem unit_act {G : Matrix b a ℂ} (hg : Gᴴ * G = 1) (hx : ‖x‖ = 1) :
    ‖act G x‖ = 1 := by
  have h := act_isometric hg x x
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),h,inner_self_eq_norm_sq,hx]

omit [DecidableEq a] [DecidableEq b] [DecidableEq d] [Fintype b] in
theorem act_assoc (G : Matrix b d ℂ) (M : Matrix d a ℂ) (x : Ket a) :
    act (G * M) x = act G (act M x) := by
  simp only [act,WithLp.ofLp_toLp,Matrix.mulVec_mulVec]

theorem selected_input (hd : Dilation W U L J) (hm : 0 < m) (ht : ChannelTest W)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hx : ‖x‖ = 1) :
    ‖act (selected U L J V) x‖ ≤ 1 ∧
    1 - ‖act (selected U L J V) x‖^2 ≤ ((m:ℝ) * ‖V-U‖)^2 ∧
    ‖act (selected U L J V) x - act (channelOutput W V) x‖ ≤
      (m:ℝ) * (m-1) * ‖V-U‖^2 := by
  let P := prepared L (pureGate m U V)
  have hp : ‖act P x‖ = 1 :=
    unit_act (prepared_unit (hd.encoder hm ht hu) (pureGate_unitary hu hv)) hx
  have he := echo_energy (residual_sum (hd.defect hm).1) (act P x)
  rw [← act_assoc,← act_assoc,hp,one_pow] at he
  have hr := channel_eval_le (residual (selection J) * P) x
  rw [hx,mul_one] at hr
  refine ⟨?_,?_,?_⟩
  · rw [selected,feed_apply,act_assoc]
    exact (echo_contract (hd.defect hm).1 _).trans_eq hp
  · change 1 - ‖act (selection J * P) x‖^2 ≤ _
    rw [← he,add_sub_cancel_left]
    exact pow_le_pow_left₀ (norm_nonneg _) (hr.trans (residual_bound hd hm ht hu hv)) _
  · rw [← channel_act_sub]
    exact (channel_eval_le _ x).trans (by rw [hx,mul_one]; exact selected_taylor hd hm ht hu hv)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.unit_act
#print axioms QuantumLearning.Reset.Output.act_assoc
#print axioms QuantumLearning.Reset.Output.selected_input
