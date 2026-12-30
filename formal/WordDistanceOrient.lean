import WordDistanceReal

/-!
# Directing each imaginary contribution
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


variable {ι : Type} {n : ι → Type} [Fintype ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y Z F : ∀ i, Mat (n i)}
    {t E r : ℝ}

def delta (X Y : ∀ i, Mat (n i)) : ∀ i, Mat (n i) := fun i => Y i - X i

theorem orient (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : Z ∈ Stream.phaseSet V (segment X Y t)) :
    ∃ W, W ∈ Stream.phaseSet V (segment X Y t) ∧
      Stream.listLoss (segment X Y t) W = Stream.listLoss (segment X Y t) Z ∧
      Stream.listSlope (delta X Y) Z ≤ Stream.listSlope (delta X Y) W ∧
      (∀ i, (X i * W i).trace.im ≤ 0) ∧ (∀ i, 0 ≤ (Y i * W i).trace.im) := by
  choose W hw he hs using fun i => directed (hx i) (hy i) (hz.1 i) ht (hz.2.1 i)
  have hm : Stream.listLoss (segment X Y t) W = Stream.listLoss (segment X Y t) Z := by
    simp only [Stream.listLoss,rp,segment,he]
  have ho (i : ι) : (segment X Y t i * W i).trace.im = 0 :=
    (congrArg Complex.im (he i)).trans (hz.2.1 i)
  have hb (i : ι) : (X i * W i).trace.im ≤ 0 ∧ 0 ≤ (Y i * W i).trace.im := by
    have h := ho i
    have hn := (abs_nonneg _).trans_eq (hs i).symm
    rw [Matrix.sub_mul,trace_sub,Complex.sub_im] at hn
    simp only [segment,blend,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
      Complex.add_im,Complex.smul_im,smul_eq_mul] at h
    constructor
    · nlinarith only [h,mul_nonneg ht.1 hn]
    · nlinarith only [h,mul_nonneg (sub_nonneg.mpr ht.2) hn]
  refine ⟨W,⟨hw,ho,hm.trans_le hz.2.2⟩,hm,?_,fun i => (hb i).1,fun i => (hb i).2⟩
  exact Finset.sum_le_sum (fun i _ => (le_abs_self _).trans_eq (hs i).symm)

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.orient

