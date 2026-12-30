import LearnBridgeCqCoin

/-!
# Reading the finite memory after a record-dependent decoding channel
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

variable (L : Post H I) (ω : Ω) (v : Joint E H)

def release := State.point ω (L.out (density v)) (L.out_pos (Density.positive v).nonneg)

theorem release_total : (release L ω v).total = ‖v‖^2 := by
  rw [release,State.point_total,L.trace,Density.trace,Complex.ofReal_re]

theorem release_half {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (w : Joint F H) (he : ‖v‖ = ‖w‖) :
    half (release (Post.identity H) ω v) (release (Post.identity H) ω w) = Density.half v w := by
  rw [release,release,point_half ω _ _ (by rw [Post.trace,Post.trace,Density.trace,Density.trace,he]),
    Post.identity_out,Post.identity_out]
  rfl

namespace Test
variable (D : Test Ω I J)

def read := chart H (L.pull (D.ask (D.split.label ω)))

omit [Fintype J] in
theorem read_pos : 0 ≤ D.read L ω := map_nonneg _ (L.pull_pos (D.lo _))

omit [Fintype J] in
theorem read_le : D.read L ω ≤ 1 := by
  have h := map_nonneg (chart H) (sub_nonneg.mpr (L.pull_le (D.hi (D.split.label ω))))
  rw [map_sub,map_one,sub_nonneg] at h
  exact h

def detector := Readout.two (D.read_pos L ω) (D.read_le L ω)

theorem value_release : D.value (release L ω v) = reduced v (D.read L ω) := by
  rw [release,D.point,read,← Density.pair_reduced]
  exact congrArg Complex.re (L.evaluate _ _)

omit [Fintype J] in
theorem other_read : D.other.read L ω = 1 - D.read L ω := by
  change chart H (L.pull (1-D.ask (D.split.label ω))) = _
  have h (B : Mat I) : L.pull (1-B) = 1-L.pull B := by
    simp only [Post.pull,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,Matrix.mul_one,L.total]
  rw [h,map_sub,map_one]
  rfl

theorem coin_release : D.coin (release L ω v) = (D.detector L ω).localLaw v := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [coin_single,value_release,Detector.local_apply _ _ (measurableSet_singleton b),
    ← Readout.reduced_effect]
  have h : Readout.effect ((D.detector L ω).branch {b}) = (D.select b).read L ω := by
    rw [detector,Readout.two,Readout.sqrt_effect
      (Readout.chosen_pos (D.read_pos L ω) (D.read_le L ω) _)]
    cases b <;> simp [Readout.chosen,select,other_read]
  rw [h]

#print axioms release_total
#print axioms release_half
#print axioms coin_release

end Test
end Cq
end QuantumLearning.Control
