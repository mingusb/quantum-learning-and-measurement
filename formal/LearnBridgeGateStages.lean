import LearnBridgeGateLeak
import LearnBridgeDarkPremium

/-!
# Total expected preparation cost for all screening decisions
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0:ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}
variable {steps : Fin (L+1) → ℕ}

def sweep (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s δ : ℝ) (N J : ℕ) :=
  ∑ ℓ ∈ range (J+1), ∑ a : Project.Index ℓ,
    meanWork B T P s (Project.quota s δ J ℓ) a (inspection B s δ N J ℓ)

def sweepCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  principalCost T ι s j + leakageCost ι s

variable [Nonempty ι]

theorem sweepCost_nn (T : Tuning M G) (hm : 0 ≤ M) (hs : 0 < s) (j : ℕ) :
    0 ≤ sweepCost T ι s j :=
  add_nonneg (principalCost_nn T hm hs j) (leakageCost_nn _ _)

theorem expense (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s)
    (hd : Cover s δ J) (hj : Project.Strong s (2*j)) (N : ℕ) :
    sweep B T P s δ N J ≤ sweepCost T ι s j * gross B s δ J N := by
  have ha := principalCost_nn (ι:=ι) T P.nonneg hd.positive j
  have hb := leakageCost_nn ι s
  have hv := scanVolume_pos B hd.accuracy J N
  refine (sum_le_sum fun ℓ hℓ => decompose T P (approved B hd N
    (Nat.le_of_lt_succ (mem_range.mp hℓ)))).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (principal B T hp hd hj N) (extra_total ι hd)).trans ?_
  rw [sweepCost,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans (gross_ge _ _ _ _ _)) ha)
    (mul_le_mul_of_nonneg_left (gross_floor _ _ hd.accuracy _ _) hb)

#print axioms expense

end Gate
end Dark
end QuantumLearning.Stationary
