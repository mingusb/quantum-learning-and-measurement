import StopBridgeRisk

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  {w : ι → ℝ} {P : ∀ i, Ω i → E → ℝ} {Y : ∀ i, Ω i → ℝ}
  {g : ι → E →L[ℝ] ℝ}

def mixed {E : Type} (w : ι → ℝ) (P : ∀ i, Ω i → E → ℝ) (z : Σ i, Ω i) (x : E) :=
  w z.1 * P z.1 z.2 x

def tagged (Y : ∀ i, Ω i → ℝ) (z : Σ i, Ω i) := Y z.1 z.2

omit [Fintype ι] in
theorem Law.mix_diff (hl : ∀ i, Law (P i)) (w : ι → ℝ) (v : E) (z : Σ i, Ω i) :
    HasDerivAt (line v (mixed w P z)) (w z.1 * deriv (line v (P z.1 z.2)) 0) 0 :=
  ((hl z.1).smooth v |>.diff z.2).hasDerivAt.const_mul _

theorem Law.mix (hl : ∀ i, Law (P i)) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    Law (mixed w P) := by
  constructor
  · intro v
    exact ⟨fun z t => mul_nonneg (hw z.1) (((hl z.1).smooth v).nonneg z.2 t),
      fun z => (mix_diff hl w v z).differentiableAt⟩
  · intro x
    rw [Fintype.sum_sigma]
    simp only [mixed, ← Finset.mul_sum, fun i => (hl i).total, mul_one, ht]

theorem Moments.mix (hl : ∀ i, Law (P i)) (hm : ∀ i, Moments (P i) (Y i) (g i))
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    Moments (mixed w P) (tagged Y) (∑ i, w i • g i) := by
  constructor
  · rw [Fintype.sum_sigma]
    simp only [mixed, tagged, mul_left_comm (Y _ _) (w _), ← Finset.mul_sum,
      fun i => (hm i).centered, mul_zero, sum_const_zero]
  · rw [second, Fintype.sum_sigma]
    simp only [mixed, tagged, mul_left_comm ((Y _ _) ^ 2) (w _), ← Finset.mul_sum]
    exact (sum_le_sum fun i _ =>
      mul_le_of_le_one_right (hw i) (hm i).budget).trans_eq ht
  · intro v
    change _ = ContinuousLinearMap.apply ℝ ℝ v (∑ i, w i • g i)
    rw [Fintype.sum_sigma, map_sum]
    simp only [(Law.mix_diff hl w v _).deriv, tagged, mul_left_comm (Y _ _) (w _),
      ← Finset.mul_sum, fun i => (hm i).response]
    rfl

/-- A family of experiments, with an arbitrary finite output alphabet. -/
abbrev Procedures (E : Type) := ∀ (Z : Type) [Fintype Z], (Z → E → ℝ) → Prop

/-- The choice of design is recorded before making any calls. -/
inductive Draw (D : Procedures E) :
    (Z : Type) → [Fintype Z] → (Z → E → ℝ) → Prop
  | mix {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
      {w : ι → ℝ} {P : ∀ i, Ω i → E → ℝ}
      (hc : Fintype.card ι ≤ Module.finrank ℝ E + 1) (hw : ∀ i, 0 < w i)
      (ht : ∑ i, w i = 1) (hd : ∀ i, D (Ω i) (P i)) :
      Draw D (Σ i, Ω i) (mixed w P)

#print axioms Law.mix
#print axioms Moments.mix
end QuantumLearning.StopBridge
