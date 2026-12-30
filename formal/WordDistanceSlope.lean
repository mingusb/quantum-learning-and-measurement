import WordDistanceOrient

/-!
# A phase slope bounded by the binary gap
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

theorem Gap.slope (h : Gap V X Y E) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hf : ∀ i, tester (V i) (F i))
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Z ∈ Stream.phaseSet V (segment X Y t))
    (hm : 0 ≤ 1 - Stream.listLoss (segment X Y t) Z - E) :
    (1 - Stream.listLoss (segment X Y t) Z - E) * Stream.listSlope (delta X Y) Z ≤ E := by
  obtain ⟨W,hw,he,hs,hx',hy'⟩ := orient hx hy ht hz
  refine (mul_le_mul_of_nonneg_left hs hm).trans ?_
  rw [← he] at hm ⊢
  have hb := product_lower_all hm hy'
    (fun i => (Complex.re_le_norm _).trans ((hw.1 i).disk (hy i))) (h.right hx hy hf ht hw)
  have ha := product_lower_all (z := fun i => conj (X i * W i).trace) hm
    (fun i => by rw [Complex.conj_im]; exact neg_nonneg.mpr (hx' i))
    (fun i => by rw [Complex.conj_re]; exact (Complex.re_le_norm _).trans ((hw.1 i).disk (hx i)))
    (fun J => by rw [← map_prod,Complex.conj_re]; exact h.left hx hy hf ht hw J)
  have hh := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (h.symm W hw.1))
  rw [Complex.sub_im] at hh
  rw [← map_prod,Complex.conj_im] at ha
  simp only [Complex.conj_im, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff] at ha
  simp only [Stream.listSlope,delta,Matrix.sub_mul,trace_sub,Complex.sub_im,
    Finset.sum_sub_distrib,mul_sub]
  exact (sub_le_sub hb ha).trans hh

theorem small_constant {y E : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2) (hE : E ≤ 2/7) :
    (1-y/3)^3 ≤ 875/324 * (1-y-E) := by
  have h : (1-y/3)^3 ≤ 1 - 91/108 * y := by
    have h0 : 0 ≤ y * (1/2-y) * (17/2-y) :=
      mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy')) (by linarith only [hy'])
    linarith only [h0]
  linarith only [h,hy',hE]

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.Gap.slope
#print axioms QuantumLearning.WordDistance.small_constant

