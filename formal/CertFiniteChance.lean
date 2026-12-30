import CertFiniteProjection

/-!
# Uniform lower probabilities by testing against arbitrary nonnegative payoffs
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
variable {p q : ℝ} {P : ι → Prop}

def Often (p : ℝ) (P : ι → Prop) :=
  ∀ g : ι → ℝ, (∀ i, 0 ≤ g i) → (∀ i, P i → 1 ≤ g i) → p * Fintype.card ι ≤ ∑ i, g i

theorem Often.mono {Q : ι → Prop} (hp : Often p P) (hh : ∀ i, P i → Q i) : Often p Q :=
  fun g h hg => hp g h fun i hi => hg i (hh i hi)

theorem Often.lower (hp : Often p P) (hh : q ≤ p) : Often q P :=
  fun g h hg => (mul_le_mul_of_nonneg_right hh (by positivity)).trans (hp g h hg)

theorem Often.pay (hp : Often p P) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, P i → a ≤ g i) :
    p * Fintype.card ι * a ≤ ∑ i, g i := by
  rcases ha.eq_or_lt with e | e
  · rw [← e,mul_zero]
    exact Finset.sum_nonneg fun i _ => hg i
  · have h := hp (fun i => g i / a) (fun i => div_nonneg (hg i) ha)
      (fun i hi => (one_le_div e).mpr (hr i hi))
    rw [← Finset.sum_div] at h
    exact (le_div_iff₀ e).mp h

theorem Often.join {Q : ι × κ → Prop} (hp : Often p P) (hq : 0 ≤ q)
    (hh : ∀ i, P i → Often q (fun j => Q (i,j))) :
    Often (p*q) Q := by
  intro g h hg
  have he := hp.pay (fun i => ∑ j, g (i,j))
    (fun i => Finset.sum_nonneg fun j _ => h (i,j)) (mul_nonneg hq (Nat.cast_nonneg _))
    (fun i hi => hh i hi (fun j => g (i,j)) (fun j => h _) (fun j => hg _))
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  exact (le_of_eq (by ring)).trans he

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.Often.mono
#print axioms Phase.Certification.Finite.Often.lower
#print axioms Phase.Certification.Finite.Often.pay
#print axioms Phase.Certification.Finite.Often.join

