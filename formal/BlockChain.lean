import BlockFisher

/-!
# Orthogonality of score increments between adaptive blocks

This is a finite-probability chain rule with genuine directional derivatives.
Each continuation may have a different outcome type. A branch of zero mass
causes no zero-division proviso.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {κ Ω : Type*} [Fintype Ω]

/-- Data of an experiment at the point where Fisher information is computed.
Each coordinate is represented by a real path through that point. -/
structure Experiment (κ Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  path : Ω → κ → ℝ → ℝ
  increment : Ω → κ → ℝ
  nonneg : ∀ y, 0 ≤ p y
  total : ∑ y, p y = 1
  base : ∀ y a, path y a 0 = p y
  gradient : ∀ y a, HasDerivAt (path y a) (p y * increment y a) 0
  centered : ∀ a, ∑ y, p y * increment y a = 0

namespace Experiment

def stop (κ : Type*) : Experiment κ Unit where
  p _ := 1
  path _ _ _ := 1
  increment _ _ := 0
  nonneg _ := zero_le_one
  total := by simp
  base _ _ := rfl
  gradient _ _ := by simp only [mul_zero]; exact hasDerivAt_const _ _
  centered _ := by simp

variable (e : Experiment κ Ω) {Γ : Ω → Type*} [∀ y, Fintype (Γ y)]
  (f : ∀ y, Experiment κ (Γ y))

private theorem shifted (a : κ) (c : ℝ) : ∑ y, e.p y * (c + e.increment y a) = c := by
  simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, e.total, one_mul, e.centered, add_zero]

/-- Posterior-dependent choice of a new experiment, with the entire recorded
first outcome available in the continuation. -/
def thenRun : Experiment κ (Σ y, Γ y) where
  p z := e.p z.1 * (f z.1).p z.2
  path z a x := e.path z.1 a x * (f z.1).path z.2 a x
  increment z a := e.increment z.1 a + (f z.1).increment z.2 a
  nonneg z := mul_nonneg (e.nonneg _) ((f _).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    exact (sum_congr rfl fun y _ => by dsimp; rw [← Finset.mul_sum, (f y).total, mul_one]).trans e.total
  base z a := by rw [e.base, (f z.1).base]
  gradient z a := by
    have h := (e.gradient z.1 a).mul ((f z.1).gradient z.2 a)
    rw [e.base, (f z.1).base] at h
    convert h using 1
    ring
  centered a := by
    rw [Fintype.sum_sigma]
    simp only [mul_assoc, ← Finset.mul_sum, shifted, e.centered]

/-- Conditional centering of the second score kills the mixed term. -/
theorem shifted_sq (a : κ) (c : ℝ) :
    ∑ y, e.p y * (c + e.increment y a) ^ 2 =
      c ^ 2 + ∑ y, e.p y * (e.increment y a) ^ 2 := by
  have h (y : Ω) : e.p y * (c + e.increment y a) ^ 2 =
      e.p y * c ^ 2 + (2 * c) * (e.p y * e.increment y a) +
        e.p y * (e.increment y a) ^ 2 := by ring
  simp only [h, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, e.total, e.centered,
    one_mul, mul_zero, add_zero]

variable [Fintype κ]

/-- Trace of the classical Fisher matrix for the entire experiment. -/
def info : ℝ := ∑ y, ∑ a, (deriv (e.path y a) 0) ^ 2 / e.p y

theorem info_eq :
    e.info = ∑ y, e.p y * ∑ a, (e.increment y a) ^ 2 := by
  unfold info
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [(e.gradient y a).deriv]
  by_cases hy : e.p y = 0
  · simp [hy]
  · field_simp

@[simp] theorem info_stop : (stop κ).info = 0 := by simp [info_eq, stop]

theorem cumulative (c : κ → ℝ) :
    (∑ y, e.p y * ∑ a, (c a + e.increment y a) ^ 2) =
      (∑ a, c a ^ 2) + e.info := by
  rw [info_eq]
  simp only [Finset.mul_sum]
  rw [sum_comm, sum_comm (f := fun y a => e.p y * e.increment y a ^ 2)]
  simp only [shifted_sq, sum_add_distrib]

theorem chain_rule : (e.thenRun f).info = e.info + ∑ y, e.p y * (f y).info := by
  rw [info_eq, Fintype.sum_sigma]
  change ∑ y, ∑ z, e.p y * (f y).p z *
    ∑ a, (e.increment y a + (f y).increment z a) ^ 2 = _
  simp only [mul_assoc, ← Finset.mul_sum, cumulative, mul_add, sum_add_distrib]
  rw [e.info_eq]

theorem chain_bound {r s : ℝ} (hr : e.info ≤ r) (hs : ∀ y, (f y).info ≤ s) :
    (e.thenRun f).info ≤ r + s := by
  rw [chain_rule]
  apply add_le_add hr
  calc
    _ ≤ ∑ y, e.p y * s := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hs y) (e.nonneg y)
    _ = s := by rw [← Finset.sum_mul, e.total, one_mul]

end Experiment

#print axioms Experiment.chain_rule
#print axioms Experiment.chain_bound

end QuantumLearning.Block

