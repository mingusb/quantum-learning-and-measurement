import LearnBridgeQuiet

/-!
# Complete spin-only trials with local reset, suppression, and one reported bit
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- Finishing ignores all later interactions. An unmarked path resets the spin
in Z-plus and discards it. A marked path uses two possible schedules depending on
the sign coin, and a fair preparation coin for discard versus signed Y readout. -/
inductive Lab : ℝ → ℝ → Type
  | finish {l r : ℝ} (hl : l ≤ r) : Lab l r
  | skip {l b r : ℝ} (p : Path l b) (tail : Lab b r) : Lab l r
  | mark {l b r : ℝ} (s : Bool) (p q : Path l b) (tail : Lab b r) : Lab l r

def Lab.score (M : Bath E a) : {l r : ℝ} → Lab l r → Op E
  | _, _, .finish _ => 1
  | _, _, .skip p tail => discard (p.read M) (tail.score M)
  | _, _, .mark s p q tail => signed s (p.read M) (q.read M) (tail.score M)

theorem Lab.norm (L : Lab l r) (M : Bath E a) : ‖L.score M‖ ≤ 1 := by
  induction L with
  | finish _ => exact ContinuousLinearMap.norm_id_le
  | skip p _ ih => exact (discard_bound (p.bound M) _).trans ih
  | mark s p q _ ih => exact (signed_bound s (p.bound M) (q.bound M) _).trans ih

omit [CompleteSpace E] in
theorem expect_bound {v : E} (hv : ‖v‖ = 1) (D : Op E) : ‖expect v D‖ ≤ ‖D‖ := by
  rw [expect_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hv, one_mul]
  exact (D.le_opNorm v).trans_eq (by rw [hv,mul_one])

def Lab.bit (L : Lab l r) (imag : Bool) (M : Bath E a) :=
  coin imag (expect M.e (L.score M))

theorem Lab.bit_bounds (L : Lab l r) (imag : Bool) (M : Bath E a) :
    L.bit imag M ∈ Set.Icc (0:ℝ) 1 := by
  have hh := abs_le.mp ((abs_report imag (expect M.e (L.score M))).trans
    ((expect_bound M.unit _).trans (L.norm M)))
  unfold Lab.bit coin
  constructor <;> linarith

#print axioms Lab.norm
#print axioms Lab.bit_bounds

end QuantumLearning.Control.Spin
