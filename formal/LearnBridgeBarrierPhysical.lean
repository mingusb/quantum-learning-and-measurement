import LearnBridgeBarrierBound
import LearnBridgeOperationalLower
import LearnBridgeLabFit

/-!
# The quadratic first-crossing lower bound for actual detector sessions
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick
open scoped Classical
open Wick.Readout
variable {i : ι} {z z' : Line}

namespace Visible
variable (T : Tuning M G)

theorem physical_identification [Nonempty I] (hf : Lab.Solves ι M s G ε p B (batches+1) N)
    (hp : p ∈ Set.Icc (1/2:ℝ) 1) (hu : Located u) (hz : ∀ j, admissible M s (u j,a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) (hb : a ≤ 1) (hd : 0 < B.b) (i : ι) :
    depth (batches+1) (Fintype.card I) * Fintype.card I ≤
      46 * (Fintype.card I + N*(forwardFactor G * infoScale a B)) := by
  obtain ⟨_,P,good⟩ := hf.accurate.restrict i (atFreq hz)
  have hh : a ∈ Set.Icc (0:ℝ) 1 := ⟨(mul_pos (multiplier_pos T) he).le.trans ha,hb⟩
  have hj : 0 < (Fintype.card I : ℝ) := by positivity
  have hc := mul_nonneg (forwardFactor_pos G).le (info_nonneg hh.1 B)
  have hr := Hit.decoder (i := i) (G := G) (ε := ε) (atFreq hz)
    (fun j l hjl => separation_distinct T i (hz j) (hz l) (hu.2 l) (hu.2 j).le
      (fun heq => hjl (hu.1 heq)) he ha)
  have ht := Crossing.lower P hr (full_support G hd) (info_price G hu hh hd) hc
    (div_nonneg (mul_nonneg (Nat.cast_nonneg N) hc) hj.le)
    (le_of_eq (div_mul_cancel₀ _ hj.ne').symm) hp good
  refine (mul_le_mul_of_nonneg_right ht hj.le).trans_eq ?_
  rw [mul_assoc (46:ℝ),add_mul,div_mul_cancel₀ _ hj.ne',one_mul]

#print axioms physical_identification

end Visible
end Lines
end QuantumLearning.Stationary
