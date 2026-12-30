import WordDistanceSlope

/-!
# From all fixed parity measurements to the optimal local phase score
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

theorem Gap.phase (h : Gap V X Y (Real.sqrt (8*r))) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hf : ∀ i, tester (V i) (F i))
    (ht : t ∈ Icc (0:ℝ) 1) (hz : Z ∈ Stream.phaseSet V (segment X Y t))
    (hr : r ∈ Icc (0:ℝ) (1/100)) :
    Stream.phaseScore (segment X Y t) (delta X Y) Z ≤ 875/324 * Real.sqrt (8*r) := by
  have hd (i : ι) : proc (V i) (segment X Y t i) := (hx i).blend (hy i) ht.1 ht.2
  have hl := Stream.listLoss_nonneg hd hz.1
  have hu := hz.2.2
  have he : Real.sqrt (8*r) ≤ 2/7 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith only [hr.2]
  have hb := h.slope hx hy hf ht hz (by linarith only [hu,he])
  unfold Stream.phaseScore
  by_cases hs : 0 ≤ Stream.listSlope (delta X Y) Z
  · refine (mul_le_mul_of_nonneg_right (small_constant hl hu he) hs).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (by linarith only [hu]) _) (le_of_not_ge hs)).trans (by positivity)

theorem Gap.sigma [∀ i, Nonempty (n i)] (h : Gap V X Y (Real.sqrt (8*r)))
    (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) (1/100)) :
    Stream.rSigma V (segment X Y t) (delta X Y) ^ 2 ≤ 60*r := by
  have hd (i : ι) : proc (V i) (segment X Y t i) := (hx i).blend (hy i) ht.1 ht.2
  obtain ⟨W,hw,he⟩ := (Stream.rSigma_greatest hv hd (delta X Y)).1
  have hs := h.phase hx hy (fun i => uniform_tester (hv i)) ht hw hr
  rw [he] at hs
  have hp := Stream.rSigma_nonneg (D := delta X Y) hv hd
    (fun i => (hy i).1.isHermitian.sub (hx i).1.isHermitian)
  refine (pow_le_pow_left₀ hp hs 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) hr.1)]
  linarith only [hr.1]

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.Gap.phase
#print axioms QuantumLearning.WordDistance.Gap.sigma

