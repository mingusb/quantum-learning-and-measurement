import LearnBridgeWeakEscape

/-! Unit point masses. Spectral support bounded by one has a uniform tail.
Allowing the line to range over all real frequencies destroys that property. -/

open MeasureTheory

noncomputable section
namespace QuantumLearning.PaperWitness.SpectralMass

open Stationary Calibration

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def line (r : ℝ) : Spectrum Unit 1 where
  ν := Measure.dirac r
  finite := inferInstance
  mass := by simp [Measure.real]
  vector _ _ := EuclideanSpace.single () 1
  strong _ := stronglyMeasurable_const
  normalized := Filter.Eventually.of_forall fun _ => by simp

theorem unit_mass (r : ℝ) : (line r).ν.real Set.univ = 1 := by
  simp [line,Measure.real]

def bounded (x : Set.Icc (-1:ℝ) 1) := line x.val

theorem tail : Escape bounded 1 := by
  intro ε he
  refine ⟨3,by norm_num,?_⟩
  intro x w hw
  have hx : x.val ∉ Set.Icc (w-1) (w+1) := by
    intro h
    obtain ⟨a,b⟩ := x.property
    obtain ⟨c,d⟩ := h
    rcases le_abs.mp hw with hw | hw <;> linarith
  simp [bounded,line,Measure.real,Measure.dirac_apply' _ measurableSet_Icc,hx,he.le]

theorem finite_calibration :
    UniformCalibration (Lab.experiments 1 bounded) (Lab.distance 1 bounded) := by
  have : Nonempty (Set.Icc (-1:ℝ) 1) := ⟨⟨0,by norm_num⟩⟩
  exact (Stationary.Subsequence.escape bounded zero_lt_one zero_lt_one).mpr tail

theorem escapes : ¬ Escape line 1 := by
  intro ht
  obtain ⟨K,hK,h⟩ := ht (1/2) (by norm_num)
  have hx : K ∈ Set.Icc (K-1) (K+1) := ⟨by linarith,by linarith⟩
  have bad := h K K (le_abs_self _)
  norm_num [line,Measure.real,Measure.dirac_apply' _ measurableSet_Icc,hx] at bad

theorem impossible :
    ¬ UniformCalibration (Lab.experiments 1 line) (Lab.distance 1 line) :=
  fun hc => escapes ((Stationary.Subsequence.escape line zero_lt_one zero_lt_one).mp hc)

#print axioms unit_mass
#print axioms tail
#print axioms finite_calibration
#print axioms escapes
#print axioms impossible

end QuantumLearning.PaperWitness.SpectralMass
