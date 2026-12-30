import ResetBridgeObstructRoot
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {f g : Ω → ℝ} {x y : Ω → ℝ}


def average (f x : Ω → ℝ) := ∑ i, f i * x i

lemma Mass.average (hf : Mass f) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    Compete.average f x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hf.1 i) (hx i).1
  · exact (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hf.1 i) (hx i).2)).trans_eq hf.2

lemma Mass.average_bit (hf : Mass f) (x : Ω → ℝ) (b : Bool) :
    bit (Compete.average f x) b = ∑ i, f i * bit (x i) b := by
  cases b
  · simp only [bit,Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one,Finset.sum_sub_distrib,
      hf.2,Compete.average]
  · rfl

theorem mix_aff (hf : Mass f) (hg : Mass g)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i, (√(f i) * √(g i)) * aff (bit (x i)) (bit (y i)) ≤
      aff (bit (average f x)) (bit (average g y)) := by
  simp only [aff,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  rw [hf.average_bit,hg.average_bit]
  refine le_trans ?_ (root_cs
    (fun i => mul_nonneg (hf.1 i) ((bit_mass (hx i)).1 b))
    (fun i => mul_nonneg (hg.1 i) ((bit_mass (hy i)).1 b)))
  apply Finset.sum_le_sum
  intro i _
  rw [Real.sqrt_mul (hf.1 i), Real.sqrt_mul (hg.1 i)]
  exact le_of_eq (by ring)

theorem mix_root (hf : Mass f) (hg : Mass g)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) :
    Hsq (bit (average f x)) (bit (average g y)) ≤ Hsq f g +
      ∑ i, (√(f i) * √(g i)) * Hsq (bit (x i)) (bit (y i)) := by
  rw [(bit_mass (hf.average hx)).Hsq_eq (bit_mass (hg.average hy)), hf.Hsq_eq hg]
  have he (i) : Hsq (bit (x i)) (bit (y i)) = 2 - 2 * aff (bit (x i)) (bit (y i)) :=
    (bit_mass (hx i)).Hsq_eq (bit_mass (hy i))
  simp only [he,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  simp_rw [mul_left_comm (√_ * √_) 2,← Finset.mul_sum]
  have h := mix_aff hf hg hx hy
  unfold aff at h ⊢
  linarith only [h]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.mix_aff
#print axioms QuantumLearning.Reset.Reuse.Compete.mix_root
