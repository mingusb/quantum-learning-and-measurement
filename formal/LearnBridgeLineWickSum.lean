import LearnBridgeLineHeatAdvance

/-!
# Equality of the infinite Wick and Gaussian-line response series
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
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

open Wick.Receiver (stock)
variable [Fintype ι] (R : Receiver ι H G)
variable {M : ℝ} {z : Line}

def averaged (i : ι) (z : Line) (f : List (Stamp ι) → ℂ) (k : ℕ) :=
  mean i (cosine z (R.strength i)) (sine z (R.strength i)) f k []

theorem averaged_next (i : ι) (h : admissible M s z) (m k : ℕ) :
    averaged R i z (R.raw (spike i h) m) (k+2) =
      2 * averaged R i z (R.raw (spike i h) (m+1)) k / (k+2:ℂ) := by
  simp only [averaged,Receiver.raw_succ,heat_advance R i h (R.raw_test _ m)]
  exact mean_pair i (cosine_bound _ _) (sine_bound _ _) (R.raw_test _ _) _ _

theorem averaged_even (i : ι) (h : admissible M s z) (m k : ℕ) :
    averaged R i z (R.raw (spike i h) m) (2*k) =
      R.raw (spike i h) (m+k) [] / (k.factorial:ℂ) := by
  induction k generalizing m with
  | zero => simp [averaged,mean_zero]
  | succ k ih =>
    rw [Nat.mul_succ,averaged_next R i h,ih,show m+1+k=m+(k+1) by omega,
      Nat.factorial_succ]
    push_cast
    rw [show 2*(k:ℂ)+2=2*(k+1) by ring]
    field_simp

theorem averaged_odd (i : ι) (h : admissible M s z) (m k : ℕ) :
    averaged R i z (R.raw (spike i h) m) (2*k+1) = 0 := by
  induction k generalizing m with
  | zero =>
    rw [Nat.mul_zero,zero_add,averaged,mean,moment_one i (cosine_bound _ _)
      (sine_bound _ _) (R.raw_test _ _)]
    simp
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega,averaged_next R i h,ih,mul_zero,zero_div]

theorem wick_average (i : ι) (h : admissible M s z) :
    HasSum (averaged R i z R.word) (R.response (spike i h)) := by
  have he : HasSum (fun k => averaged R i z R.word (2*k)) (R.response (spike i h)) := by
    have hm (k : ℕ) : averaged R i z R.word (2*k) = R.term (spike i h) k := by
      simpa only [Receiver.raw_zero,zero_add,Receiver.term] using averaged_even R i h 0 k
    simp_rw [hm]
    exact (R.term_summable _).hasSum
  have ho : HasSum (fun k => averaged R i z R.word (2*k+1)) 0 := by
    have hm (k : ℕ) : averaged R i z R.word (2*k+1) = 0 := averaged_odd R i h 0 k
    simp_rw [hm]
    exact hasSum_zero
  simpa only [add_zero] using HasSum.even_add_odd (f := averaged R i z R.word) he ho

theorem wick_line (i : ι) (h : admissible M s z) :
    R.response (spike i h) = ∫ x,
      face R (directed R i (mix (cosine z (R.strength i)) (sine z (R.strength i)) x))
        1 [] ∂seeds :=
  (wick_average R i h).unique (integrated R i (cosine_bound _ _) (sine_bound _ _))

#print axioms wick_line
#print axioms wick_average

end Expansion
end Lines
end QuantumLearning.Stationary
