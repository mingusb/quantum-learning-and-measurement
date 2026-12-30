import StopBridgePhaseAverage

/-! A two-output, degree-one polynomial. The probabilities interchange at z = −1. -/

open MeasureTheory Phase.Certification Phase.Certification.Integrated
open Phase.Certification.Integrated.Average
open scoped Topology ComplexConjugate ENNReal

noncomputable section
namespace QuantumLearning.PaperWitness.Averaging

def A (y : Bool) : ℂ := if y then 1 else 0
def B (_ : Unit) (y : Bool) (z : ℂ) := if y then (1+z)/2 else (1-z)/2

theorem anchor (y : Bool) : B () y 1 = A y := by
  cases y <;> norm_num [B,A]

theorem sphere (z : ℂ) (hz : ‖z‖ = 1) : ∑ y, ‖B () y z‖ ^ 2 = 1 := by
  have h := congrArg (fun r : ℝ => r^2) hz
  norm_num [Complex.sq_norm,Complex.normSq_apply] at h
  norm_num [Fintype.sum_bool,B,norm_div,div_pow,Complex.sq_norm,Complex.normSq_apply]
  linarith

theorem changed :
    altLaw B () (-1) false = 1 ∧ squareLaw A false = 0 :=
  by norm_num [altLaw,B,squareLaw,A]

theorem distance_exact (z : ℂ) : Average.distance A B () z = 1/2 * ‖z-1‖^2 := by
  have ht : B () true z - A true = (z-1)/2 := by simp [A,B]; ring
  have hf : B () false z - A false = -((z-1)/2) := by simp [A,B]; ring
  rw [Average.distance,Fintype.sum_bool,ht,hf,norm_neg,norm_div]
  norm_num
  ring

theorem admissible : Assumptions (Measure.dirac ()) A B (1/2) := by
  refine ⟨by norm_num,?_,?_,fun _ y => anchor y,?_⟩
  · intro x y
    cases y <;> unfold B <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  · intro y z
    exact measurable_const
  intro z _
  rw [lintegral_dirac,distance_exact]

theorem average :
    (∫⁻ x, ∫⁻ t in Set.Icc (3:ℝ) 4,
      divergence (squareLaw A) (altLaw B x (circle (1/100*t))) ∂volume ∂(Measure.dirac ())) ≤
      ENNReal.ofReal (1800 * (1/2) * (1/100)^2) :=
  admissible.phase_average (by norm_num)

#print axioms anchor
#print axioms sphere
#print axioms changed
#print axioms distance_exact
#print axioms admissible
#print axioms average

end QuantumLearning.PaperWitness.Averaging
