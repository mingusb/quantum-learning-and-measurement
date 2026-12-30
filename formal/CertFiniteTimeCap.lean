import CertFiniteLottery
import StopBridgeBudgetLower

/-!
# The largest permitted duration and the resolution scale
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open Integrated.Cuts
open Integrated.Cuts.Resources (cost score)
open Real
variable {d S ε η : ℝ} {k n L t : ℕ}

def duration (d S ε : ℝ) (n k : ℕ) :=
  min (1+⌊Risk.trimmed S n k / k⌋₊) ⌈d/((k:ℝ)*ε)⌉₊

theorem fit_duration (hn : 0 < n) (hs : 0 ≤ S) (hk : 0 < k)
    (hb : S ≤ ((n-1 : ℕ):ℝ) * k) :
    1 + ⌊S/k⌋₊ ≤ n := by
  have hp : 0 < (k:ℝ) := by positivity
  have he := (Nat.floor_le (div_nonneg hs hp.le)).trans ((div_le_iff₀ hp).mpr hb)
  have hh : ⌊S/(k:ℝ)⌋₊ ≤ n-1 := by exact_mod_cast he
  omega

theorem duration_pos (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    0 < duration d S ε n k :=
  lt_min (by omega) (Nat.ceil_pos.mpr (by positivity))

theorem duration_fits (hn : 0 < n) (hL : 0 < L) (hs : 0 ≤ S) (hk : 0 < k)
    (hb : S ≤ ((L-1:ℕ):ℝ) * k) :
    duration d S ε n k ≤ n ∧ duration d S ε n k ≤ L ∧
    ((duration d S ε n k - 1:ℕ):ℝ) * k ≤ S := by
  have hp : 0 ≤ Risk.trimmed S n k := le_min hs (by positivity)
  have h₁ : Risk.trimmed S n k ≤ S := min_le_left _ _
  have h₂ : Risk.trimmed S n k ≤ ((n-1:ℕ):ℝ)*k := min_le_right _ _
  have ht : duration d S ε n k ≤ 1 + ⌊Risk.trimmed S n k / k⌋₊ := min_le_left _ _
  refine ⟨ht.trans (fit_duration hn hp hk h₂),ht.trans (fit_duration hL hp hk (h₁.trans hb)),?_⟩
  have hl : duration d S ε n k - 1 ≤ ⌊Risk.trimmed S n k / k⌋₊ := by omega
  refine le_trans ?_ h₁
  rw [← le_div_iff₀ (by positivity : 0 < (k:ℝ))]
  exact le_trans (Nat.cast_le.mpr hl) (Nat.floor_le (div_nonneg hp (by positivity)))

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.fit_duration
#print axioms Phase.Certification.Finite.duration_pos
#print axioms Phase.Certification.Finite.duration_fits

