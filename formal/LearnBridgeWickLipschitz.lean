import LearnBridgeContourDuality

/-!
# Propagating a coefficient error through the unchanged pairs
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual

theorem insert_same (P : Spectrum ι M) (hf : Tested f B) (hg : Tested g C)
    (a b : Slot ι) (l : List (Stamp ι)) (h : ∀ r : List (Stamp ι), r.length = l.length + 2 → ‖f r - g r‖ ≤ d) :
    ‖insertPair P a b f l - insertPair P a b g l‖ ≤ M*d/2 := by
  rw [insertPair,insertPair,← integral_sub (hf.integrable P a b l) (hg.integrable P a b l)]
  refine (norm_setIntegral_le_of_norm_le_const
    (lt_top_iff_ne_top.mpr area_finite) (C := M*d) ?_).trans_eq ?_
  · intro z _
    dsimp only [integrand]
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (pair_bound _ _ _ _) (h _ rfl) (norm_nonneg _) P.nonneg
  rw [half_area]
  ring

theorem advance_same (P : Spectrum ι M) (hf : Tested f B) (hg : Tested g C)
    (l : List (Stamp ι)) (hd : 0 ≤ d) (h : ∀ r : List (Stamp ι), r.length = l.length + 2 → ‖f r - g r‖ ≤ d) :
    ‖R.advance P f l - R.advance P g l‖ ≤ growth M G * d := by
  unfold advance
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  have hm := P.nonneg
  exact (R.charge_sum (C := M*d/2) (by positivity)
    (fun v => insertPair P v.1 v.2 f l - insertPair P v.1 v.2 g l)
    (fun v => insert_same P hf hg _ _ _ h)).trans_eq (by unfold growth; ring)

theorem iterate_test (P : Spectrum ι M) (hf : Tested f B) (n : ℕ) :
    Tested ((R.advance P)^[n] f) (growth M G ^ n * B) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact R.advance_test P ih

theorem iterate_same (P : Spectrum ι M) (hf : Tested f B) (hg : Tested g C)
    (l : List (Stamp ι)) (hd : 0 ≤ d) (n : ℕ)
    (h : ∀ r : List (Stamp ι), r.length = l.length + 2*n → ‖f r - g r‖ ≤ d) :
    ‖(R.advance P)^[n] f l - (R.advance P)^[n] g l‖ ≤ growth M G ^ n * d := by
  induction n generalizing l with
  | zero => rw [pow_zero,one_mul]; exact h _ (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    have hm := growth_nonneg P G
    refine R.advance_same P (R.iterate_test _ hf _) (R.iterate_test _ hg _)
      l (by positivity) (fun r hr => ih r ?_)
    exact fun t ht => h _ (by omega)

#print axioms advance_same
#print axioms iterate_same

end Receiver
end Wick
end QuantumLearning.Stationary
