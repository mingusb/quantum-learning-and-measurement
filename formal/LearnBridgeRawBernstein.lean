import LearnBridgeDarkChernoff

/-!
# Bernstein concentration for the original untruncated rescaled proportion
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}



def raw (B : BinaryDevice) (w : Outcomes k) := (frequency w - B.b) / B.κ

theorem raw_error (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) (hk : 0 < k) (w : Outcomes k) :
    k*B.κ * (raw B w - p.val) = count w - k*(seen B p).val := by
  have hκ := B.contrast
  unfold raw frequency count seen
  dsimp
  field_simp
  ring

theorem raw_mgf (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (hk : 0 < k) :
    (shots B p k).avg (fun w => Real.exp (k * B.κ * x * |raw B w - p.val|)) ≤
      2 * Real.exp (k * B.κ * x * ((B.ρ+p.val)*(Real.exp x - 1))) := by
  refine le_trans ?_ ((absolute_mgf (seen B p) hx k).trans_eq ?_)
  · refine Law.mono _ fun w => Real.exp_le_exp.mpr ?_
    have hh := congrArg (fun t : ℝ => |t|) (raw_error B p hk w)
    simp only [abs_mul,Nat.abs_cast,abs_of_pos B.contrast] at hh
    linarith [congrArg (x*·) hh]
  rw [seen_value]
  ring_nf

theorem bernstein (B : BinaryDevice) (p : Set.Icc (0:ℝ) 1) (hk : 0 < k) (hx : 0 < x) :
    (shots B p k).avg (fun w => mark (x < |raw B w - p.val|)) ≤
      2 * Real.exp (-(k * B.κ * x^2 / (8*(B.ρ+p.val+x)))) := by
  let z := B.ρ + p.val
  have hz : 0 ≤ z := add_nonneg B.rho_nonneg p.property.1
  let a := x / (4*(z+x))
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : |a| ≤ 1 := by
    rw [abs_of_nonneg ha]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have h := Real.abs_exp_sub_one_le ha'
  rw [abs_of_nonneg ha] at h
  have hb : z * (Real.exp a - 1) ≤ x/2 := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hz).trans ?_
    unfold a
    field_simp
    nlinarith [mul_nonneg hx.le hz]
  have hκ := B.contrast
  have hy : 0 ≤ k*B.κ*a := by positivity
  refine le_trans (Law.mono _ fun w => mark_exp x hy |raw B w - p.val|) ?_
  rw [Law.left]
  refine (mul_le_mul_of_nonneg_left (raw_mgf B p ha hk) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  gcongr
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hy)).trans_eq ?_
  change -(_ * x) + _ * (x/2) = -(k * B.κ * x^2 / (8*(z+x)))
  unfold a
  field_simp
  ring

#print axioms raw_mgf
#print axioms bernstein

end Dark
end QuantumLearning.Stationary
