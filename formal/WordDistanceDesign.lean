import WordDistanceSites

/-!
# Scores of optimal designs at intermediate mixtures
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


open Receiver.Decision WordFamily
open scoped Matrix.Norms.L2Operator
variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
    {t r : ℝ}

theorem diff (X Y : ∀ i, Mat (n i)) (t : ℝ) (i : ι) :
    HasDerivAt (fun x => segment X Y x i) (delta X Y i) t := by
  have h := hasDerivAt_id' t
  simpa only [segment,blend,delta,neg_one_smul,one_smul,sub_eq_neg_add] using!
    (((h.const_sub 1).smul_const (X i)).add (h.smul_const (Y i)))

omit [∀ i, Fintype (n i)] in
theorem process (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, proc (V i) (segment X Y t i) :=
  fun _ ht i => (hx i).blend (hy i) ht.1.le ht.2.le

theorem scale_pos (ht : t ∈ Ioo (0:ℝ) 1) : 0 < scale t :=
  lt_min zero_lt_one (lt_min (mul_pos (by norm_num) ht.1)
    (mul_pos (by norm_num) (sub_pos.mpr ht.2)))

variable [DecidableEq ι] [∀ i, Nonempty (n i)] {I : Finset ι}

theorem word (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) (1/100))
    (hh : ∀ d, Fixed (onWord I V) (onWord I X) (onWord I Y) d → d.h ≤ r) :
    scale t * score V (segment X Y t) (delta X Y) I ≤ 60*r := by
  have hx' : ∀ i : I, proc (onWord I V i) (onWord I X i) := fun i => hx i
  have hy' : ∀ i : I, proc (onWord I V i) (onWord I Y i) := fun i => hy i
  have hs := (scale_pos ht).le
  rw [WordFamily.score,mul_max_of_nonneg _ _ hs]
  apply max_le
  · obtain ⟨d⟩ := design hv ht (process hx hy) (diff X Y t) I
    have hl := fixed_local hx' hy' d.local_pos d.local_total ht hr hh
    rw [← Finset.sum_coe_sort I (fun i => jStar (V i) (segment X Y t i) (delta X Y i))]
    simp_rw [← d.site]
    exact hl
  · exact (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)).trans
      (fixed_phase (fun i => hv i) hx' hy' ⟨ht.1.le,ht.2.le⟩ hr hh)

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.diff
#print axioms QuantumLearning.WordDistance.process
#print axioms QuantumLearning.WordDistance.scale_pos
#print axioms QuantumLearning.WordDistance.word

