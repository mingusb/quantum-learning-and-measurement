import ResetBridgeFinitePartition
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}
variable {q : List Port} {H' K' : Sq (a :: p) ℂ}
  {i : a.input} {o : a.output}
open scoped Classical
open MeasureTheory
variable {δ : ℝ} {Y' : I → Sq p ℂ}
open scoped ENNReal
variable {s : Set I} {u : I → Ω}

open Filter

theorem JointMeasure.lower (J : JointMeasure p n I)
    (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0) (hn : core p ≠ [])
    (he : 0 < ε) (he' : ε < smallError)
    (hy : ∀ y, Physical p (Y' y)) (hm : Measurable Y')
    (hs : ∀ X (hx : Physical p X), (1:ℝ)/2 ≤
      (J.law X hx).real {y | Forecast p X (Y' y) ε}) :
    ((inputDim (core p) * outputDim (core p) : ℕ) : ℝ)^2 ≤
      72 * Block.Lower.scale^2 * n * ε^2 := by
  let C := 72 * Block.Lower.scale^2 * n
  have ht : Tendsto (fun δ : ℝ => C*(ε+δ)^2) (𝓝[>] 0) (𝓝 (C*ε^2)) := by
    have hh : Continuous (fun δ : ℝ => C*(ε+δ)^2) := by fun_prop
    simpa only [add_zero] using hh.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  have hu : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < smallError - ε :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr he'))
  filter_upwards [self_mem_nhdsWithin,hu] with δ hd hδ
  change 0 < δ at hd
  obtain ⟨Ω,_,F,Y,hf,hY,hc⟩ := J.approximate (ε := ε) hi ho hy hm hd
  exact (hf.lower hi ho hn (add_pos he hd) (by linarith) hY
    (fun X hx => (hs X hx).trans (hc X hx))).le

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.JointMeasure.lower
