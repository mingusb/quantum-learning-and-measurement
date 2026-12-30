import ResetBridgeOutputSelected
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

theorem chord_remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hb : ChordBound m U V f) {D : E} (hd : HasDerivAt f D 0) :
    ‖f 1 - f 0 - D‖ ≤ (m : ℝ) * (m-1) * ‖V-U‖^2 / 2 := by
  obtain ⟨g,k,hg,hk⟩ := hb
  let B : ℝ := m * ((m:ℝ)-1) * ‖V-U‖^2
  have hl (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖g t - D‖ ≤ B*t := by
    rw [hd.unique (hg 0).1]
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := k) (C := B) (fun x _ => (hg x).2.hasDerivWithinAt)
      (fun x hx => (hk x hx).2) (Set.left_mem_Icc.mpr zero_le_one) ht
    rwa [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).2.continuousAt
  have hi := hc.intervalIntegrable (μ := volume) 0 1
  have he : ∫ t : ℝ in 0..1, g t - D = f 1 - f 0 - D := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hg t).1) hi,
      intervalIntegral.integral_const,sub_zero,one_smul]
  rw [← he]
  apply (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => B*t)
    zero_le_one (Eventually.of_forall fun t ht => hl t ⟨ht.1.le,ht.2⟩)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)).trans_eq
  rw [intervalIntegral.integral_const_mul,integral_id]
  unfold B
  ring

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.chord_remainder
