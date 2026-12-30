import StopBridgeChain

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι Ω : Type} [Fintype ι] [Fintype Ω]
  {Q : ι → E → ℝ} {P : Ω → E → ℝ}
  {Y : ι → ℝ} {Z : Ω → ℝ} {g h : E →L[ℝ] ℝ}

def independent {E : Type} (Q : ι → E → ℝ) (P : Ω → E → ℝ) :=
  chain Q (fun _ => P)

def statistic (Y : ι → ℝ) (Z : Ω → ℝ) (r c : ℝ) (p : Σ _ : ι, Ω) :=
  r * Y p.1 + c * Z p.2

theorem Law.independent (hq : Law Q) (hp : Law P) : Law (independent Q P) :=
  hq.chain fun _ => hp

theorem pair_first (hp : Law P)
    (hy : Moments Q Y g) (hz : Moments P Z h) (r c : ℝ) :
    ∑ p, statistic Y Z r c p * independent Q P p 0 = 0 := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i, ∑ y, (r * (Y i * Q i 0) * P y 0 + c * Q i 0 * (Z y * P y 0)) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun y _ =>
        by unfold statistic independent chain; ring
    _ = _ := by
      simp only [sum_add_distrib, ← Finset.mul_sum, hp.total, hz.centered, hy.centered,
        mul_one,mul_zero,add_zero]

theorem pair_second (hq : Law Q) (hp : Law P)
    (hz : Moments P Z h) (Y : ι → ℝ) (r c : ℝ) :
    second (statistic Y Z r c) (independent Q P) =
      r^2 * second Y Q + c^2 * second Z P := by
  rw [second,Fintype.sum_sigma]
  calc
    _ = ∑ i, ∑ y, (r^2 * (Y i ^ 2 * Q i 0) * P y 0 +
        (2*r*c*Y i*Q i 0) * (Z y * P y 0) + (c^2 * (Z y^2 * P y 0)) * Q i 0) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun y _ =>
        by unfold statistic independent chain; ring
    _ = _ := by
      simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.total, hq.total,
        hz.centered,mul_one,mul_zero,add_zero,second]

theorem pair_response (hq : Law Q) (hp : Law P)
    (hy : Moments Q Y g) (hz : Moments P Z h) (r c : ℝ) (v : E) :
    ∑ p, statistic Y Z r c p * deriv (line v (independent Q P p)) 0 =
      (r • g + c • h) v := by
  rw [Fintype.sum_sigma]
  let a := fun i => deriv (line v (Q i)) 0
  let b := fun y => deriv (line v (P y)) 0
  calc
    _ = ∑ i, ∑ y, (r * (Y i * a i) * P y 0 + r * Y i * Q i 0 * b y +
        c * a i * (Z y * P y 0) + c * (Z y * b y) * Q i 0) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
      unfold independent
      rw [(hq.chain_diff (fun _ => hp) v ⟨i,y⟩).deriv]
      unfold statistic a b
      ring
    _ = _ := by
      simp only [a,b,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
        hq.total,hp.total,hp.stationary,hz.centered,hz.response,hy.response,
        mul_one,mul_zero,add_zero]
      rfl

theorem Moments.independent (hq : Law Q) (hp : Law P)
    (hy : Moments Q Y g) (hz : Moments P Z h) {r c : ℝ} (hc : r^2+c^2 ≤ 1) :
    Moments (independent Q P) (statistic Y Z r c) (r • g + c • h) := by
  refine ⟨pair_first hp hy hz r c, ?_, pair_response hq hp hy hz r c⟩
  rw [pair_second hq hp hz]
  exact (add_le_add (mul_le_of_le_one_right (sq_nonneg _) hy.budget)
    (mul_le_of_le_one_right (sq_nonneg _) hz.budget)).trans hc

#print axioms pair_first
#print axioms pair_second
#print axioms pair_response
#print axioms Moments.independent
end QuantumLearning.StopBridge
