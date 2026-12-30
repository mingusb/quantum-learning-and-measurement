import ReceiverDecisionColumns

/-!
# The two columns define one complete quantum measurement
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {A : Type*} [Fintype A] {p q : A → ℝ} {t r : ℝ}

theorem second_input (hq : Law q) (p : A → ℝ) (h : r^2 + residual r^2 = 1)
    (hs : Real.sin t ≠ 0) (i : A) :
    intensity (Real.sqrt (p i)) (rcol p q t r i) 0 (scol q t r i)
      (Real.cos t) (Real.sin t) = q i := by
  simp only [intensity,rcol,scol,div_mul_cancel₀ _ hs,zero_mul,zero_add]
  have he : Real.sqrt (p i) * Real.cos t +
      (r * Real.sqrt (q i) - Real.cos t * Real.sqrt (p i)) = r * Real.sqrt (q i) := by ring
  rw [he,mul_pow,mul_pow,← add_mul,h,one_mul,Real.sq_sqrt (hq.1 i)]

theorem distribution (hp : Law p) (b d : A → ℝ)
    (hb : (∑ i, Real.sqrt (p i)*b i) = 0) (x y : ℝ) :
    (∑ i, intensity (Real.sqrt (p i)) (b i) 0 (d i) x y) =
      x^2 + y^2 * (∑ i, ((b i)^2+(d i)^2)) := by
  calc
    _ = (∑ i, p i)*x^2 + (∑ i, Real.sqrt (p i)*b i)*(2*x*y) +
          y^2 * (∑ i, ((b i)^2+(d i)^2)) := by
        rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold intensity
        linear_combination x^2 * Real.sq_sqrt (hp.1 i)
    _ = _ := by rw [hp.2,hb,one_mul,zero_mul,add_zero]

theorem complete_columns (hp : Law p) (hq : Law q)
    (hr : r^2 + residual r^2 = 1) (hh : r*affinity p q = Real.cos t)
    (hs : Real.sin t ≠ 0) (x y : ℝ) :
    (∑ i, intensity (Real.sqrt (p i)) (rcol p q t r i) 0 (scol q t r i) x y) =
      x^2+y^2 := by
  have hk := distribution hp _ (scol q t r) (cross_zero hp hh)
  have hu := hk (Real.cos t) (Real.sin t)
  simp only [second_input hq p hr hs,hq.2] at hu
  have hm : (∑ i, (rcol p q t r i ^ 2 + scol q t r i ^ 2)) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    linarith only [hu,Real.cos_sq_add_sin_sq t]
  rw [hk,hm,mul_one]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.second_input
#print axioms QuantumLearning.Receiver.Decision.distribution
#print axioms QuantumLearning.Receiver.Decision.complete_columns

