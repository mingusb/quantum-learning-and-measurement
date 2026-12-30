import PaperAuditFifthPolynomial
import WordBinaryFamily
import StreamTestGrid

/-!
# A feasible price and angle from a physical binary test
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open WordFamily

variable {ι Ω : Type} {n : ι → Type} [Fintype Ω] [∀ i, Fintype (n i)]
  [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
  [∀ i, Nonempty (n i)] [Nonempty Ω]


/-- Keeping the cubic correction makes the comparison strongest for small biases. -/
def price (T : ℝ) := 1467/1000 * T * (1 - T^2/18)

theorem break_budget (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    (ht : 0 < familyT slots S X Y) :
    ∃ w : Ω, ∃ Z : ∀ i : slots w, Mat (n i), (∀ i : slots w, cross (S i) (Z i)) ∧
      (59/40 * familyT slots S X Y * (1 - (familyT slots S X Y)^2/18)) *
        allowance (onWord (slots w) X) (onWord (slots w) Y) Z <
      ‖Stream.binaryContrast (onWord (slots w) X) (onWord (slots w) Y) Z‖ := by
  obtain ⟨H,h,he⟩ := familyT_attained slots hv X Y
  have h1 := advantage_le_one h hx hy
  rw [he] at h1
  have hp : 0 < familyT slots S X Y * (1 - (familyT slots S X Y)^2/18) :=
    mul_pos ht (by nlinarith)
  let κ := 59/40 * familyT slots S X Y * (1 - (familyT slots S X Y)^2/18)
  have hk : 0 < κ := by unfold κ; linarith only [hp]
  by_contra! hn
  have hs (w : Ω) : Within (onWord (slots w) S) (onWord (slots w) X)
      (onWord (slots w) Y) κ := hn w
  have hb := test_upper h hv hx hy hk hs
  rw [he] at hb
  unfold κ at hb
  linarith only [hb,hp]

variable {V : Stream.Spaces n} {Z : ∀ i, Mat (n i)} {T : ℝ}

omit [DecidableEq ι] [∀ i, Nonempty (n i)] in
theorem angle [Fintype ι] (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hz : ∀ i, cross (V i) (Z i)) (ht : 0 < T) (hu : T ≤ 1)
    (hs : (59/40 * T * (1 - T^2/18)) * allowance X Y Z < ‖Stream.binaryContrast X Y Z‖) :
    ∃ j : Fin 32, price T * allowance X Y Z < (root32 j * Stream.binaryContrast X Y Z).re := by
  obtain ⟨j, hj⟩ := phase_rounding (Stream.binaryContrast X Y Z)
  refine ⟨j, lt_of_lt_of_le ?_ hj⟩
  have ht' : 0 < T * (1 - T^2/18) := mul_pos ht (by nlinarith)
  have h := mul_pos ht' (allowance_pos hx hy hz)
  have hcos := mul_le_mul_of_nonneg_right Stream.cos_grid_199.le
    (norm_nonneg (Stream.binaryContrast X Y Z))
  unfold price
  linarith only [hs,h,hcos]

#print axioms break_budget
#print axioms angle
end QuantumLearning.Fifth
