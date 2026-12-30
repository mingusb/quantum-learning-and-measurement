import StopBridgeMeasuredLayout
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
open WordFamily StopHull StopTail
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq α] {T : Layout E}
omit [Fintype β] [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem push_scale (C : Operation α β) (k : ℝ) (X : E → Mat α) :
    C.push ∘ (fun x => k • X x) = fun x => k • C.push (X x) :=
  funext fun x => map_smul C.map k (X x)

omit [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem marginal_scale [Fintype ι] (k : ℝ) (P : ι → Ω → E → ℝ) :
    (fun y x => k * marginal P y x) = marginal (fun i y x => k * P i y x) :=
  funext fun _ => funext fun _ => Finset.mul_sum _ _ _

theorem scale (h : Archive Ω T X P) (k : ℝ) :
    Archive Ω T (fun x => k • X x) (fun y x => k * P y x) := by
  induction h with
  | @measure α _ _ X H hh =>
    have he : (fun y x => k * rp (H y) (X x)) =
        (fun y x => rp (H y) (k • X x)) :=
      funext fun y => funext fun x => (map_smul (pairMap (H y)) k (X x)).symm
    rw [he]
    exact .measure _ hh
  | @process α I _ _ _ A _ _ C t X P hc _ ih =>
    rw [marginal_scale]
    refine .process hc fun i => ?_
    rw [push_scale]
    exact ih i
  | @step α _ _ b A _ _ C child X P hc _ ih =>
    rw [marginal_scale]
    refine .step hc fun i => ?_
    simp only [smul_kronecker]
    exact ih i

theorem distribution (h : Archive Ω T X P) (hx : ∀ x, (X x).PosSemidef) : Distribution X P := by
  induction h with
  | measure _ hh => exact Distribution.read hh hx
  | @process α I _ _ _ A _ _ C t X P hc _ ih =>
    exact Distribution.process hc fun i => ih i fun x => (C i).push_psd (hx x)
  | @step α _ _ b A _ _ C child X P hc _ ih =>
    refine Distribution.step (Z:=b.output C) ?_ fun i => ih i (fun x => (hx x).kronecker ?_)
    · exact fun x => hc _ fun j => Unitary.physical ((b.gates j).unitary x)
    · simpa only [line,one_smul] using (b.output_regular C x i).psd 1

#print axioms scale
#print axioms distribution
end MeasurablePolicy
end QuantumLearning.StopBridge
