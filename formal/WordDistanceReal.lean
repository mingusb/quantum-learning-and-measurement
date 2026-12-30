import WordDistanceSegments

/-!
# Endpoint products remain in a common right half plane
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

omit [Fintype ι] in
theorem defect (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hi : ∀ i, (a i).im = 0)
    (J : Finset ι) : 1 - (∏ i ∈ J, a i).re ≤ ∑ i ∈ J, (1 - (a i).re) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hn ih =>
    have hd : (∏ j ∈ J, a j).re ≤ 1 := by
      apply (Complex.re_le_norm _).trans
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => ha j)
    rw [Finset.prod_insert hn,Finset.sum_insert hn,Complex.mul_re,hi,zero_mul,sub_zero]
    nlinarith only [ih,mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (ha i)))
      (sub_nonneg.mpr hd)]

theorem Gap.right (h : Gap V X Y E) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hf : ∀ i, tester (V i) (F i))
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Z ∈ Stream.phaseSet V (segment X Y t)) (J : Finset ι) :
    1 - Stream.listLoss (segment X Y t) Z - E ≤ (∏ i ∈ J, (Y i * Z i).trace).re := by
  have hd (i : ι) : proc (V i) (segment X Y t i) := (hx i).blend (hy i) ht.1 ht.2
  have hm : 1 - (∏ i ∈ J, (segment X Y t i * Z i).trace).re ≤
      Stream.listLoss (segment X Y t) Z :=
    (defect _ (fun i => (hz.1 i).disk (hd i)) hz.2.1 J).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        (hz.1 i).loss_nonneg (hd i))
  have he := (Complex.re_le_norm _).trans (h.part hx hy hf hz.1 ht J)
  rw [Complex.sub_re] at he
  linarith only [hm,he]

theorem Gap.left (h : Gap V X Y E) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hf : ∀ i, tester (V i) (F i))
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Z ∈ Stream.phaseSet V (segment X Y t)) (J : Finset ι) :
    1 - Stream.listLoss (segment X Y t) Z - E ≤ (∏ i ∈ J, (X i * Z i).trace).re := by
  have ht' : 1 - t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have he : segment X Y t = segment Y X (1-t) := by
    funext i
    simp only [segment,blend,sub_sub_cancel,add_comm]
  rw [he] at hz ⊢
  exact h.symm.right hy hx hf ht' hz J

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.defect
#print axioms QuantumLearning.WordDistance.Gap.right
#print axioms QuantumLearning.WordDistance.Gap.left

