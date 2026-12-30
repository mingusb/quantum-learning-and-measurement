import EchoMemoryPaths

/-!
# Branch counts and energy conservation through an adaptive circuit
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

section

variable {a b d ω : Type} [Fintype b] [Fintype d] [DecidableEq d] [Fintype ω]
  {η : ω → Type} [∀ x, Fintype (η x)] {c : ℂ}

lemma sum_through (L : Matrix d a ℂ) {r : Type} [Fintype r]
    (R : r → Matrix b d ℂ) (hr : (∑ h, (R h)ᴴ * R h) = c • (1 : Mat d)) :
    (∑ h, (R h * L)ᴴ * (R h * L)) = c • (Lᴴ * L) := by
  simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_sum]
  rw [← Finset.sum_congr rfl (fun h (_ : h ∈ Finset.univ) =>
    Matrix.mul_assoc (R h)ᴴ (R h) L),← Matrix.sum_mul,hr,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul]

lemma sum_paths (L : ω → Matrix d a ℂ) (R : ∀ x, η x → Matrix b d ℂ)
    (hr : ∀ x, (∑ h, (R x h)ᴴ * R x h) = c • (1 : Mat d)) :
    (∑ p : Σ x, η x, (R p.1 p.2 * L p.1)ᴴ * (R p.1 p.2 * L p.1)) =
      c • (∑ x, (L x)ᴴ * L x) := by
  rw [Fintype.sum_sigma,Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => sum_through (L x) (R x) (hr x)

end

variable {n a b ω : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [Fintype ω] {budget m : ℕ} {K : Paths n a b ω m}

/-- The sum over the complete, dependent set of paths preserves trace. -/
theorem Runs.nominal (hk : Runs n b budget K) :
    ∑ h, (K (fun _ => 1) h)ᴴ * K (fun _ => 1) h = 1 := by
  induction hk with
  | finish hL => exact hL.nominal
  | @step a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    have h := sum_paths (fun x => L x 1) (fun x => R x (fun _ => 1))
      (c := 1) (fun x => by rw [one_smul]; exact ih x)
    rw [one_smul,hL.nominal] at h
    exact h

variable {ι : Type} [Fintype ι] {Z : ι → Mat n} {c : ℂ}

/-- A scaled trace-preserving family can be inserted into any one call,
regardless of the number of possible preceding or following labels. -/
theorem Runs.balance (hk : Runs n b budget K)
    (hz : ∑ i, (Z i)ᴴ * Z i = c • (1 : Mat n)) (j : Fin m) :
    ∑ i, ∑ h, (K (place j (Z i)) h)ᴴ * K (place j (Z i)) h = c • (1 : Mat a) := by
  induction hk with
  | @finish a ω _ _ _ L hL =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa only [last,place_head] using hL Z c hz
  | @step a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [prepend,place_head,place_tail]
      apply Eq.trans _ (hL Z c hz)
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := sum_paths (fun x => L x (Z i)) (fun x => R x (fun _ => 1))
        (c := 1) (fun x => by rw [one_smul]; exact (hR x).nominal)
      rwa [one_smul] at h
    | succ j =>
      simp only [prepend,place_succ_head,place_succ_tail,Fintype.sum_sigma]
      rw [Finset.sum_comm]
      apply Eq.trans _ (congrArg (fun T => c • T) hL.nominal)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h := sum_through (L x 1)
        (fun p : ι × η x => R x (place j (Z p.1)) p.2)
        (c := c) (by rw [Fintype.sum_prod_type]; exact ih x j)
      rwa [Fintype.sum_prod_type] at h

theorem Runs.energy (hk : Runs n b budget K)
    (hz : ∑ i, (Z i)ᴴ * Z i = c • (1 : Mat n)) (j : Fin m) :
    ∑ i, ∑ h, hs (K (place j (Z i)) h) (K (place j (Z i)) h) =
      c * Fintype.card a := by
  have h := congrArg Matrix.trace (hk.balance hz j)
  simpa only [hs,trace_sum,trace_smul,smul_eq_mul,trace_one] using h

#print axioms Runs.nominal
#print axioms Runs.balance
#print axioms Runs.energy

end Phase.EchoMemory
