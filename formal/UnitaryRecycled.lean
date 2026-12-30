import UnitaryVacuum
import UnitaryRenewal

/-!
# Deterministic output, including nominally dark rows
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {p r h m : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
    {q : Fin h → ℝ} {R : Matrix (Fin r) (Fin h) ℝ} {G : Matrix (Fin h) (Fin p) ℝ}

/-- A fixed isometry reads a register which is reset whenever K loses
weight. The sum computes the state after discarding the reset record. -/
def repeatedLaw (K : MatrixPath r p) (M : Matrix (Fin h) (Direction r) ℝ)
    (m : ℕ) (θ : Fin p → ℝ) (w : Fin h) :=
  ∑ j ∈ Finset.range (m+1), renewed (survival K θ) m j * reading K M j θ w

structure Matches (q : Fin h → ℝ) (G : Matrix (Fin h) (Fin p) ℝ)
    (P : (Fin p → ℝ) → Fin h → ℝ) : Prop where
  positive : ∀ θ w, 0 ≤ P θ w
  total : ∀ θ, ∑ w, P θ w = 1
  nominal : P 0 = q
  diff : ∀ i w, HasDerivAt (fun t : ℝ => P (Pi.single i t) w) (G w i) 0

theorem Adapted.match_law (hk : Adapted K D) (hn : ∀ w, 0 ≤ q w) (hq : ∑ w, q w = 1)
    (hw : R * indicatorCov q * Rᵀ = 1) (m : ℕ) :
    Matches q (indicatorCov q * Rᵀ * (((2:ℝ)*m) • D)) (repeatedLaw K (outcomeRows q R) m) := by
  constructor
  · intro θ w
    exact Finset.sum_nonneg fun j _ => mul_nonneg
      (renewed_nonneg (survival_init K θ) (hk.survival_decreases θ) m j) (sq_nonneg _)
  · intro θ
    unfold repeatedLaw
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,read_sum (rows_orthogonal hn hq hw)]
    exact renewed_sum (survival_init K θ) m
  · ext w
    simp [repeatedLaw,renewed_nominal hk.survival_nominal,hk.read_nominal hn,ite_mul]
  intro i w
  have hd := HasDerivAt.fun_sum (u := Finset.range (m+1)) fun j _ =>
    (renewed_diff (z := fun t => survival K (Pi.single i t)) (hk.survival_diff i) m j).mul
      (hk.read_diff hn R j w i)
  simpa only [repeatedLaw,Pi.mul_apply,Pi.single_zero,renewed_nominal hk.survival_nominal,
    zero_mul,zero_add,ite_mul,one_mul,Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_self,
    ite_true] using hd

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.Adapted.match_law

