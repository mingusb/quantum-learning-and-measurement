import ResetBridgeFiniteApprox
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

lemma near (hz : Physical p Z) (hw : Physical p W) :
    Forecast p Z W ‖Z-W‖ := by
  refine ⟨single_law hz.proc,single_law hw.proc,
    (accuracy_iff (single_law hz.proc) (single_law hw.proc)).mpr ?_⟩
  rintro Ω _ _ ⟨H,hp,ht,rfl⟩
  have hh (y : Ω) : |rp (H y) W - rp (H y) Z| ≤ (H y).trace.re * ‖Z-W‖ := by
    rw [abs_sub_comm,← rp_sub]
    exact Block.Lower.effect_pair (Matrix.nonneg_iff_posSemidef.mpr (hp y)) _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hh y)
  rw [← Finset.sum_mul,← Complex.re_sum,← Matrix.trace_sum,ht.trace,Complex.one_re,
    one_mul] at hs
  unfold variation
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans hs

lemma Forecast.approx {C : Sq p ℂ} (h : Forecast p Z W ε) (hw : Physical p W)
    (hc : Physical p C) (hd : ‖W-C‖ ≤ δ) :
    Forecast p Z C (ε+δ) := by
  have he := near hw hc
  refine ⟨h.actual,he.model,?_⟩
  intro r hr
  rw [add_comm]
  exact (abs_sub_le _ (r W) _).trans
    (add_le_add ((he.accurate r hr).trans hd) (h.accurate r hr))

lemma event_continuous {r : Sq p ℂ → ℝ}
    (hr : Event (CalibrationDecisions.single (portSpace p)) r) : Continuous r := by
  obtain ⟨Ω,_,_,d,⟨H,_,_,rfl⟩,_,rfl⟩ := hr
  unfold Reuse.expect
  exact continuous_finsetSum _ fun y _ =>
    continuous_const.mul (pairMap (H y)).toContinuousLinearMap.continuous

lemma forecast_measurable (hz : Physical p Z) (hy : ∀ y, Physical p (Y' y))
    (hm : Measurable Y') : MeasurableSet {y | Forecast p Z (Y' y) ε} := by
  let B := CalibrationDecisions.single (portSpace p)
  have he : {y | Forecast p Z (Y' y) ε} =
      Y' ⁻¹' (⋂ r : {r | Event B r}, {W | |r.val W - r.val Z| ≤ ε}) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter]
    exact ⟨fun h r => h.accurate _ r.property, fun h =>
      ⟨single_law hz.proc,single_law (hy y).proc,fun r hr => h ⟨r,hr⟩⟩⟩
  rw [he]
  exact hm (isClosed_iInter (fun r => isClosed_le
    ((event_continuous r.property).sub continuous_const).abs continuous_const)).measurableSet

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.near
#print axioms QuantumLearning.Reset.FinitePorts.Forecast.approx
#print axioms QuantumLearning.Reset.FinitePorts.event_continuous
#print axioms QuantumLearning.Reset.FinitePorts.forecast_measurable
