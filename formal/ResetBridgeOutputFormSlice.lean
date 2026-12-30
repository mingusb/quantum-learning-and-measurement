import ResetBridgeOutputFunctional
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

omit [DecidableEq b] in
theorem form_kernel (ht : ChannelTest W) (hm : 0 < m) (hu : Uᴴ * U = 1) (x : Ket a)
    {C : Mat (n × n)} (hc : traceOut C = 0) : form W U x C = 0 := by
  obtain ⟨_,hg⟩ := form_reduction ht hm hu x
  rw [hg,hc,Matrix.mul_zero,Matrix.trace_zero]

theorem form_channel (ht : ChannelTest W) (hm : 0 < m) (hu : Uᴴ * U = 1) (x : Ket a)
    {C : Mat (n × n)} (hc : Channel C) : form W U x C = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨_,hg⟩ := form_reduction ht hm hu x
  obtain ⟨_,_,_,_,hl,hd⟩ := average_dilation hm ht hu
  have hi : Isometric (coherent W U U) := by
    rw [Isometric,coherent_gram hd,hu,Matrix.one_kronecker_one,Matrix.mul_one,hl]
  have he : form W U x C = form W U x (choiOp U) := by
    rw [hg,hg,hc.2,(unitary_channel U hu).2]
  rw [he,form_pure]
  have h := act_isometric hi x x
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  rw [Complex.ofReal_pow,Complex.ofReal_pow]
  exact h

theorem form_outer (ht : ChannelTest W) (hm : 0 < m) (hu : Uᴴ * U = 1) (x : Ket a)
    (X Y : Mat n) (he : Xᴴ * X = Yᴴ * Y) :
    form W U x (choiOp X) = form W U x (choiOp Y) := by
  obtain ⟨_,_,_,_,_,hd⟩ := average_dilation hm ht hu
  have hi : ⟪act (coherent W U X) x,act (coherent W U X) x⟫_ℂ =
      ⟪act (coherent W U Y) x,act (coherent W U Y) x⟫_ℂ := by
    rw [act_inner,act_inner,coherent_gram hd,coherent_gram hd,he]
  rw [form_pure,form_pure]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hi
  rw [Complex.ofReal_pow,Complex.ofReal_pow]
  exact hi

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.form_kernel
#print axioms QuantumLearning.Reset.Output.form_channel
#print axioms QuantumLearning.Reset.Output.form_outer
