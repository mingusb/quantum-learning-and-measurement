import LearnBridgeBernoulliChecks

/-!
# Joint confidence from mean squared error
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration
open ProductTest

variable {n m : ℕ} {γ ε : ℝ} {X S : Type*}

def Accurate (p : Fin m → Set.Icc (0:ℝ) 1) (w : Data m n) (γ : ℝ) :=
  ∀ i, |frequency (w i) - (p i).val| ≤ γ

theorem of_small_error {p : Fin m → Set.Icc (0:ℝ) 1} {w : Data m n}
    (hc : 0 < γ) (he : error p w ≤ γ^2) : Accurate p w γ := by
  intro i
  have hi := single_le_sum (f := fun i => (frequency (w i) - (p i).val)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  apply le_of_sq_le_sq _ hc.le
  rw [sq_abs]
  exact hi.trans he

def success (p : Fin m → Set.Icc (0:ℝ) 1) (risk : Data m n → ℝ) (ε : ℝ) :=
  (sample p n).avg (fun w => if risk w ≤ ε then 1 else 0)

theorem confidence (p : Fin m → Set.Icc (0:ℝ) 1) (risk : Data m n → ℝ)
    (hc : 0 < γ) (hn : 0 < n) (hb : 3*(m : ℝ) ≤ n*γ^2)
    (h : ∀ w, Accurate p w γ → risk w ≤ ε) :
    2/3 ≤ success p risk ε := by
  let P := sample p n
  have hh (w : Data m n) : γ^2 - error p w ≤
      γ^2 * (if risk w ≤ ε then (1:ℝ) else 0) := by
    split
    · have hp : 0 ≤ error p w := sum_nonneg fun _ _ => sq_nonneg _
      linarith
    next hn =>
      have hz : ¬error p w ≤ γ^2 := fun he => hn (h w (of_small_error hc he))
      linarith
  have hs := P.mono hh
  rw [P.sub, P.const, P.left] at hs
  have h₁ := (error_bound p hn).trans ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    (show (m:ℝ) ≤ γ^2 / 3 * n by linarith))
  unfold success
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  exact le_trans (show γ^2 * (2/3) ≤ γ^2 - (sample p n).avg (error p) by linarith) hs

theorem large_enough (m : ℕ) (hc : 0 < γ) :
    ∃ n : ℕ, 0 < n ∧ 3*(m:ℝ) ≤ n*γ^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3*(m:ℝ)/γ^2)
  exact ⟨n, Nat.cast_pos.mp ((show (0:ℝ) ≤ 3*(m:ℝ)/γ^2 by positivity).trans_lt hn),
    ((div_lt_iff₀ (sq_pos_of_pos hc)).mp hn).le⟩

#print axioms confidence

end QuantumLearning.Calibration
