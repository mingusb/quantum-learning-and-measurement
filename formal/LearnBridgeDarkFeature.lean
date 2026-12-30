import LearnBridgeDarkSmall
import LearnBridgePilotMixture

/-!
# The two signed mode matrices as one bounded array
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

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

abbrev Index (ι : Type) := Bool × ι × ι
abbrev Feature (ι : Type) := Index ι → ℂ
abbrev Menu (ι : Type) := Bool × Station ι

def signed (n : ℤ) (e : Bool) := if e then -n else n

def target (P : Spectrum ι M) (n : ℤ) : Feature ι :=
  fun i => P.mode i.2.1 i.2.2 (signed n i.1)

theorem both_signed (P : Spectrum ι M) (n : ℤ) (e : Bool) :
    P.both (signed n e) = P.both n := by
  cases e <;> simp [signed,Spectrum.both,add_comm]

theorem entry_norm (P : Spectrum ι M) (i j : ι) (n : ℤ) :
    ‖P.mode i j n‖ ≤ P.both n := by
  rw [P.mode_gram]
  refine (norm_inner_le_norm _ _).trans ?_
  have h (i : ι) : ‖P.coefficient i n‖^2 ≤ P.power n := by
    rw [← P.power_trace n]
    exact single_le_sum (f := fun j => ‖P.coefficient j n‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [Spectrum.both]
  nlinarith [h i,h j,sq_nonneg (‖P.coefficient i n‖-‖P.coefficient j n‖),P.power_nonneg (-n)]

theorem target_bound (P : Spectrum ι M) (n : ℤ) :
    ‖target P n‖ ≤ P.both n := by
  refine (pi_norm_le_iff_of_nonneg (P.both_nonneg _)).mpr fun i => ?_
  exact (entry_norm P _ _ _).trans_eq (both_signed P n i.1)

def traceFactor (ι : Type) [Fintype ι] := 2 * (Fintype.card ι : ℝ)

theorem trace_bound (P : Spectrum ι M) (n : ℤ) :
    P.both n ≤ traceFactor ι * ‖target P n‖ := by
  have h (e : Bool) : P.power (signed n e) ≤ Fintype.card ι * ‖target P n‖ := by
    calc
      _ = ‖∑ i, P.mode i i (signed n e)‖ := by
        rw [P.mode_trace,Complex.norm_real,Real.norm_of_nonneg (P.power_nonneg _)]
      _ ≤ _ := (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
        norm_le_pi_norm (target P n) (e,i,i)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
  have he := add_le_add (h false) (h true)
  simpa [Spectrum.both,signed,traceFactor,two_mul,add_mul] using he

#print axioms target_bound
#print axioms trace_bound

end Dark
end QuantumLearning.Stationary
