import LearnBridgeMatchedComponent

/-!
# Exact response and uniform sensitivity of the resonant binary experiment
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
variable (T : Tuning M G) (i : ι) {z z' : Line}

def resonance (m : ℤ) :=
  (T.pair (i,false) (i,false)).pilot (Tuning.modulation (2*m) (i,false))

def responseAt (a : ℝ) := (1 - Real.exp (-(T.amp^2*a/2)))/2

theorem resonant_law (h : admissible M s z) (hm : 0 < m) (hn : 0 ≤ z.1) :
    (resonance T i m).probability (spike i h) =
      if z.1 = m then responseAt T z.2 else 0 := by
  rw [resonance,Budget.pilot_law,Path.oddMass,
    T.shift_norm _ _ _ (T.left (i,false) (i,false)),mul_pow,component_energy i h hm hn]
  unfold matched
  split
  · unfold responseAt
    ring_nf
  simp

theorem responsive (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    T.amp^2*(b-a)/8 ≤ responseAt T b - responseAt T a := by
  have hm := ha.trans (hab.trans hb)
  have h₁ : T.amp^2*b ≤ 1/16 := by
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg T.amp)).trans ?_
    have h := pow_le_pow_left₀ (show 0 ≤ T.amp*√M from mul_nonneg T.positive.le
      (Real.sqrt_nonneg M)) T.small 2
    rw [mul_pow,Real.sq_sqrt hm] at h
    linarith
  have h₂ : 1/2 ≤ Real.exp (-(T.amp^2*b/2)) :=
    by linarith [Real.add_one_le_exp (-(T.amp^2*b/2))]
  have h₄ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (T.amp^2*(b-a)/2))
    (Real.exp_pos (-(T.amp^2*b/2))).le
  rw [← Real.exp_add,show -(T.amp^2*b/2) + T.amp^2*(b-a)/2 = -(T.amp^2*a/2) by ring] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (sq_nonneg T.amp) (sub_nonneg.mpr hab))
  unfold responseAt
  linarith only [h₄,h₅]

theorem response_zero : responseAt T 0 = 0 := by simp [responseAt]

#print axioms resonant_law
#print axioms responsive

end Lines
end QuantumLearning.Stationary
