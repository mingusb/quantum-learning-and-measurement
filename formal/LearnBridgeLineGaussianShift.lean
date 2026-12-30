import LearnBridgeLineMixed

/-!
# Exact Gaussian integration by parts for every unnormalized contour coefficient
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
variable {p j n m : ℕ}

theorem moment_flip (i : ι) (c d : ℝ → ℝ) (f : List (Stamp ι) → ℂ)
    (k p j : ℕ) (l : List (Stamp ι)) :
    moment i c d f k p j l = moment i d c f k j p l := by
  rw [moment,seeds,← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : mix c d x.swap = mix d c x := funext fun _ => add_comm _ _
  simp only [monomial,he,cross,Prod.fst_swap,Prod.snd_swap,mul_comm]

theorem normal_step (p : ℕ) :
    (∫ x, x^(p+1) ∂normal) = (p:ℝ) * ∫ x, x^(p-1) ∂normal := by
  cases p with
  | zero => simp [normal]
  | succ p => simpa only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using normal_rec p

theorem first_weight (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (k p j : ℕ) (l : List (Stamp ι)) :
    (p:ℂ) * moment i c d f (k+1) (p-1) j l =
      p * (moment i c d (push i c 1 f) k p j l +
        moment i c d (push i d 1 f) k (p-1) (j+1) l) := by
  cases p with
  | zero => simp
  | succ p => simp only [Nat.add_sub_cancel,moment_next i hc hd h]

theorem degree_weight (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (k p j : ℕ) (l : List (Stamp ι)) :
    (k:ℂ) * moment i c d f k p j l =
      k * (moment i c d (push i c 1 f) (k-1) (p+1) j l +
        moment i c d (push i d 1 f) (k-1) p (j+1) l) := by
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel,moment_next i hc hd h]

theorem gaussian_shift (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (k p j : ℕ) (l : List (Stamp ι)) :
    moment i c d f k (p+1) j l =
      p * moment i c d f k (p-1) j l + k * moment i c d (push i c 1 f) (k-1) p j l := by
  induction k generalizing p j B f with
  | zero =>
    rw [moment_zero,moment_zero,normal_step]
    push_cast
    ring
  | succ k ih =>
    have h₁ := push_test i hc h one_in
    have h₂ := push_test i hd h one_in
    rw [moment_next i hc hd h,ih h₁ (p+1) j,ih h₂ p (j+1),
      first_weight i hc hd h,push_swap i hc hd h 1]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have he := degree_weight i hc hd h₁ k p j l
    rw [add_mul (k:ℂ) 1,he]
    ring

#print axioms gaussian_shift
#print axioms moment_flip

end Expansion
end Lines
end QuantumLearning.Stationary
