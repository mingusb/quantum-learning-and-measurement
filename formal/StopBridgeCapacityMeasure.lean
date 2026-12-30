import StopBridgeCapacityFinal
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
open MeasurablePolicy MeasureTheory
open QuantumLearning.Reset.Reuse.Records
variable {M : Report (Entry D A)} {Q : M.events.X → Ω → Θ → ℝ}
variable {F : ∀ i : M.events.X, Ω → Mat (M.system i).X}
theorem last_sample (hx : ∀ θ, (X θ).PosSemidef) (ha : Allowed M)
    (hh : ∀ i, M.events.good i → POVM (F i))
    (hm : M.Measurable (measured f X M F)) :
    Plan f Ω [] X (M.expected (measured f X M F)) := by
  obtain ⟨I,hI,b,w,hb,hw,he,ht⟩ := sample_policy M.integrable M.events.full
    (measured_integrable hx hh hm) (stage_fg f (coordinates_fg X))
    (fun i _ => measured_span f X M F i)
  let H (y : Ω) := ∑ i, w i • (M.map (b i)).pull (F (b i) y)
  have hp (y) : (H y).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ =>
      ((M.map (b i)).pull_psd ((hh _ (hb i)).positive y)).smul (hw i).le
  have hc : Admissible (∑ y, H y) := by
    unfold H
    rw [sum_comm]
    simp only [← Finset.smul_sum,Operation.pull_sum,(hh _ (hb _)).total,he]
    exact ha
  convert final_effects (f:=f) (X:=X) hp hc using 1
  change Aggregate M.events.mass _ = _
  rw [← ht]
  funext y θ
  simp only [marginal,measured_pull,statistics,H]
  rw [show rp (∑ i, w i • (M.map (b i)).pull (F (b i) y)) _ =
      pairMap (source (f θ) (X θ)) (∑ i, w i • (M.map (b i)).pull (F (b i) y)) from
    rp_comm _ _,map_sum]
  exact sum_congr rfl fun i _ =>
    (congrArg (w i * ·) (rp_comm _ _)).trans (map_smul (pairMap _) _ _).symm

theorem Program.final_measurement (hx : ∀ θ, (X θ).PosSemidef) (ha : Allowed M)
    (hh : ∀ i, M.events.good i → POVM (F i))
    (hm : M.Measurable (measured f X M F)) :
    Program f Ω [] X (M.expected (measured f X M F)) :=
  (last_sample hx ha hh hm).program

#print axioms last_sample
#print axioms Program.final_measurement
end Phase.MemorySchedule.Capacity
