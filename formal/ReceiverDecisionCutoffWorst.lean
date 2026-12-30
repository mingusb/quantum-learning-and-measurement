import ReceiverDecisionCutoffSelect

/-!
# Exact upper and lower bounds for the maximum error over the grid
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def high (p : FitData) := (p.u:ℝ)/p.d
def low (p : FitData) (ys : List Sample) :=
  ((attest p ys).lo:ℝ) / ((p.u:ℝ)*total ys)

def accepts (p : FitData) (ys : List Sample) :=
  decide (0 < p.d) && decide (0 < p.u) && decide (0 < total ys) &&
  (attest p ys).ok && canceled (attest p ys).moments

theorem fits_lower {xs : List Sample} (p : FitData) (is : List (ℕ × ℕ))
    (hc : accepts p (selectRows xs is) = true) {z : Four ℂ} {M : ℝ}
    (hz : Fits p.m xs z M) : low p (selectRows xs is) ≤ M := by
  let ys := selectRows xs is
  change accepts p ys = true at hc
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hd,hu⟩,hw⟩,hok⟩,hl⟩ := hc
  have h₀ : (0:ℝ) < p.u := by exact_mod_cast hu
  have h₁ : (0:ℝ) < total ys := by exact_mod_cast hw
  have h : Guarantee p ys (attest p ys) := run_valid hd hok
  have hlow := h.lower z
  rw [annihilated _ hl,Complex.zero_re,sub_zero] at hlow
  change low p ys ≤ M
  rw [low,div_le_iff₀ (mul_pos h₀ h₁),mul_comm M,mul_assoc]
  exact hlow.trans (mul_le_mul_of_nonneg_left (cap_sum (restricted hz is)) h₀.le)

def mean : ℝ := base fine / 1200
def units : ℕ := 10^20
def cutoff (a : ℕ) := (a:ℝ)/units
def Thresholds (m : Mask) (a b : ℕ) : Prop :=
  (∀ z M, Fits m fine z M → cutoff a * mean ≤ M) ∧
    ∃ z, Fits m fine z (cutoff b * mean)

def compare (p : FitData) (ys : List Sample) (a b : ℕ) :=
  accepts p ys && fitsAll p fine &&
  decide ((a:ℤ)*recordHi*p.u*(total ys) ≤ (attest p ys).lo*1200*units) &&
  decide (p.u*1200*units ≤ b*recordLo*p.d)

end QuantumLearning.Receiver.Decision.Drift.Cutoff

#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.fits_lower

