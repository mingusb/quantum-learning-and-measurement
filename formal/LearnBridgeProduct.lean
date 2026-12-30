import LearnBridgeChain
import LearnBridgePeel
import LearnBridgeExponent

/-!
# The product test on arbitrary finite probability spaces
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*}
  {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]
  [∀ i, Fintype (X i)] {P : ∀ i, Law (X i)}
  {A : Chain X E} {v : E 0} {w : E n} {c : ℝ}

theorem finite_product_pow (hn : 2 ≤ n) (ha : Contracts A)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ht : Tested P (coefficient A v w) c) :
    ((cube P).avg (fun x => coefficient A v w x ^ 2))^n ≤ loss n * c^2 := by
  induction n, hn using Nat.le_induction generalizing E c with
  | base =>
    apply loss_two (Law.nonneg _ (fun _ => sq_nonneg _))
    exact ht.bilinear (coefficient_cons A v w) (first_small ha hv)
      (run_bound (A := rest A) (fun i => ha i.succ) hw)
  | succ n hn ih =>
    let Q := cube (fun i : Fin n => P i.succ)
    let a : X 0 → E (0+1) := first A v
    let b := run (rest A) w
    let r := (cube P).avg (fun x => coefficient A v w x ^ 2)
    have he : energy (P 0) Q a b = r := (split_energy P (coefficient_cons A v w)).symm
    have hr : 0 ≤ r := Law.nonneg _ (fun _ => sq_nonneg _)
    rcases hr.eq_or_lt with hz | hr
    · change r^(n+1) ≤ _
      rw [← hz, zero_pow (by omega : n+1 ≠ 0)]
      exact mul_nonneg (loss_nonneg _) (sq_nonneg _)
    have hA : Contracts (rest A) := fun i => ha i.succ
    obtain ⟨f, hf, hp, hs⟩ := choose (first_small ha hv) (run_bound hA hw) hr he
    let u : E (0+1) := vector (P 0) a f
    let z : E (0+1) := ‖u‖⁻¹ • u
    have hz : ‖z‖ ≤ 1 := by
      have hu : 0 < ‖u‖ := hp
      rw [show z = ‖u‖⁻¹ • u from rfl, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹),
        inv_mul_cancel₀ hu.ne']
    have ht' : Tested (fun i : Fin n => P i.succ) (coefficient (rest A) z w)
        (‖u‖⁻¹ * c) := by
      intro g hg
      unfold coefficient
      simp_rw [show z = ‖u‖⁻¹ • u from rfl, real_inner_smul_left]
      exact ((ht.peel (coefficient_cons A v w) hf).smul
        (inv_nonneg.mpr (norm_nonneg _))) g hg
    have hi := ih hA hz hw ht'
    apply induction_step (by omega) hr hp hs.le
    unfold coefficient at hi
    simp_rw [show z = ‖u‖⁻¹ • u from rfl, real_inner_smul_left, mul_pow, Law.left] at hi
    rw [mul_pow _ c]
    exact hi

#print axioms finite_product_pow

end QuantumLearning.ProductTest
