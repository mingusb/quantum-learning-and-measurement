import WordDistanceScalar

/-!
# Independent Fisher information on a fixed list
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


open Receiver.Decision

theorem local_info {m A : Type} [Fintype m] [DecidableEq m] [Fintype A]
    {X Y : Mat m} {V : Submodule ℝ (Mat m)} {G : A → Mat m} {t : ℝ}
    (hx : proc V X) (hy : proc V Y) (hg : ∀ y, (G y).PosSemidef)
    (hn : tester V (∑ y, G y)) (ht : t ∈ Ioo (0:ℝ) 1) :
    scale t * oneFisher G (blend X Y t) (Y-X) ≤
      56 * distSq (single X G) (single Y G) := by
  have hp := single_law hx hg hn
  have hq := single_law hy hg hn
  rw [show (56:ℝ) = 28*2 by norm_num,mul_assoc,← root_sum hp hq,
    oneFisher,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have he : rp (G y) (blend X Y t) =
      (1-t)*single X G y + t*single Y G y := by
    simp only [single,rp,blend,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,
      Complex.add_re,Complex.smul_re,smul_eq_mul]
  have hd : rp (G y) (Y-X) = single Y G y - single X G y := by
    rw [single,single,rp,rp,rp,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [he,hd]
  exact local_bound (hp.1 y) (hq.1 y) ht
open Receiver.Decision

variable {ι : Type} {n : ι → Type} [Fintype ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y Z F : ∀ i, Mat (n i)}
    {t E r : ℝ}

variable [DecidableEq ι] {A : Type} [Fintype A]
  {H : A → Mat (∀ i, n i)} {G : ∀ i, n i → Mat (n i)}

theorem fixed_local (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hg : ∀ i y, (G i y).PosSemidef) (hn : ∀ i, tester (V i) (∑ y, G i y))
    (ht : t ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) (1/100))
    (hh : ∀ d, Fixed V X Y d → d.h ≤ r) :
    scale t * (∑ i, oneFisher (G i) (segment X Y t i) (delta X Y i)) ≤ 60*r := by
  let a := fun i => affinity (single (X i) (G i)) (single (Y i) (G i))
  have hu (i : ι) : a i ∈ Icc (0:ℝ) 1 :=
    ⟨affinity_nonneg _ _,affinity_le (single_law (hx i) (hg i) (hn i))
      (single_law (hy i) (hg i) (hn i))⟩
  have hd := hh _ (Or.inl ⟨G,hg,hn,rfl⟩)
  rw [factor hx hy hg] at hd
  change 1 - ∏ i, a i ≤ r at hd
  have he : 99/100 ≤ ∏ i, a i := by linarith only [hd,hr.2]
  have hi := mul_le_mul_of_nonneg_right he
    (Finset.sum_nonneg (s := Finset.univ) (f := fun i => 1 - a i)
      (fun i _ => sub_nonneg.mpr (hu i).2))
  have hf := (hi.trans (loss_sum hu Finset.univ)).trans hd
  refine le_trans (b := 56 * ∑ i, (1 - a i)) ?_ (by linarith only [hf,hr.1])
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => local_info (hx i) (hy i) (hg i) (hn i) ht

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.local_info
#print axioms QuantumLearning.WordDistance.fixed_local

