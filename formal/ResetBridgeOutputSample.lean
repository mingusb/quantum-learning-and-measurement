import Mathlib.MeasureTheory.SpecificCodomains.Pi
import ResetBridgeOutputDensity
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
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}

omit [DecidableEq b]
omit [IsProbabilityMeasure μ] in
theorem Density.sampled (hd : Density μ P) {x : κ → W} {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : ∑ i, w i • key (P (x i)) = ∫ y, key (P y) ∂μ) :
    Stage (sample P x w) := by
  rw [stage_iff,key_sample P x hw,he]
  exact hd.normal

theorem Density.cubature (hd : Density μ P) {g : W → κ → Mat d}
    (hg : ∀ i, Integrable (fun y => g y i) μ) :
    ∃ (k : ℕ) (z : Fin k → W) (w : Fin k → ℝ), (∀ j, 0 ≤ w j) ∧
      Stage (sample P z w) ∧ ∀ i, ∑ j, w j • g (z j) i = ∫ y, g y i ∂μ := by
  have hi := hd.mass.prodMk ((integrable_pi_iff (f := g)).mpr hg)
  obtain ⟨k,z,w,hw,_,he⟩ := Block.Cubature.quadrature hi
  refine ⟨k,z,w,hw,hd.sampled hw ?_,?_⟩
  · let L := ContinuousLinearMap.fst ℝ (Mat (Entry n a)) (κ → Mat d)
    have hh := congrArg L he
    rw [map_sum,← L.integral_comp_comm hi] at hh
    simp only [map_smul] at hh
    exact hh
  intro i
  let L : Mat (Entry n a) × (κ → Mat d) →L[ℝ] Mat d :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hh := congrArg L he
  rw [map_sum,← L.integral_comp_comm hi] at hh
  simp only [map_smul] at hh
  exact hh

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Density.sampled
#print axioms QuantumLearning.Reset.Output.Density.cubature
