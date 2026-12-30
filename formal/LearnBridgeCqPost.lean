import LearnBridgeCqTrace

/-!
# Finite-register output channels in Kraus form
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

open Matrix

structure Post (H I : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype I] [DecidableEq I] where
  label : Type
  [finite : Fintype label]
  branch : label → Matrix I (Ix H) ℂ
  total : ∑ i, (branch i)ᴴ * branch i = 1

attribute [instance] Post.finite

namespace Post
variable (L : Post H I)

def out (A : Mat (Ix H)) := ∑ i, L.branch i * A * (L.branch i)ᴴ

def pull (B : Mat I) := ∑ i, (L.branch i)ᴴ * B * L.branch i

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem out_pos {A : Mat (Ix H)} (ha : 0 ≤ A) : 0 ≤ L.out A :=
  sum_nonneg fun _ _ =>
    ((Matrix.nonneg_iff_posSemidef.mp ha).mul_mul_conjTranspose_same _).nonneg

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem pull_pos {B : Mat I} (hb : 0 ≤ B) : 0 ≤ L.pull B :=
  sum_nonneg fun _ _ =>
    ((Matrix.nonneg_iff_posSemidef.mp hb).conjTranspose_mul_mul_same _).nonneg

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem pull_one : L.pull 1 = 1 := by simpa [pull] using L.total

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem pull_le {B : Mat I} (hb : B ≤ 1) : L.pull B ≤ 1 := by
  have h := L.pull_pos (sub_nonneg.mpr hb)
  simp only [pull,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib] at h
  rw [← L.pull_one]
  exact sub_nonneg.mp h

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem evaluate (A : Mat (Ix H)) (B : Mat I) :
    (B * L.out A).trace = (L.pull B * A).trace := by
  rw [out,pull,Matrix.mul_sum,Matrix.sum_mul,trace_sum,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem trace (A : Mat (Ix H)) : (L.out A).trace = A.trace := by
  simpa [L.pull_one] using L.evaluate A 1

def identity (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Post H (Ix H) where
  label := Unit
  branch _ := 1
  total := by simp

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem identity_out (A : Mat (Ix H)) : (identity H).out A = A := by
  change (∑ _ : Unit, (1:Mat (Ix H)) * A * (1:Mat (Ix H))ᴴ) = A
  simp

#print axioms evaluate
#print axioms trace

end Post
end Cq
end QuantumLearning.Control
