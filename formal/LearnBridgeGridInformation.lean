import LearnBridgeOperationalPacking

/-!
# Passing from the integer packing to the physical frequency width uniformly in depth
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
variable {J : ℕ} {T : Tuning M G} {c : ℝ}

namespace Visible
open Packing

def ratio (T : Tuning M G) (s : ℝ) := 2 * spacing T s

theorem ratio_one (T : Tuning M G) (s : ℝ) : 1 ≤ ratio T s := by
  unfold ratio
  linarith [spacing_one T s]

def gridCost (G p : ℝ) := 137 * (baseFactor G / (2*p-1)^2 + forwardFactor G)

theorem gridCost_nonneg (G p : ℝ) : 0 ≤ gridCost G p := by
  have h₁ := movement_nonneg G
  have h₂ := penalty_nonneg G
  have h₃ := forwardFactor_pos G
  unfold gridCost baseFactor
  positivity

def widthCost (T : Tuning M G) (s p : ℝ) :=
  ratio T s * (1 + Real.log (ratio T s)) * gridCost G p

theorem widthCost_nonneg (T : Tuning M G) (s p : ℝ) : 0 ≤ widthCost T s p := by
  have h₁ := ratio_one T s
  have h₂ := Real.log_nonneg h₁
  have h₃ := gridCost_nonneg G p
  unfold widthCost
  positivity

variable (h : Packing T s ε J)
    (hf : Restricted i M s G (some B) ε p (batches+1) N) (hp : 1/2 < p) (hb : 0 < B.b)
include h hf hp hb

theorem grid_information :
    depth (batches+1) (J:ℝ) * J ≤ gridCost G p * (N * infoScale (multiplier T * ε) B) := by
  have := h.nonempty
  have hi := hf.identify T hp.le (grid_located J) h.lines h.accuracy le_rfl h.unit hb
  have ha := hf.absorb T hp.le h.mass.le (grid_located J) h.lines h.accuracy le_rfl h.unit hb
  rw [Fintype.card_fin] at hi ha
  have hδ : 0 < 2*p-1 := by linarith
  have hh : (J:ℝ) ≤ baseFactor G / (2*p-1)^2 * (N * infoScale (multiplier T * ε) B) := by
    field_simp
    linarith
  unfold gridCost
  linarith only [hi,hh]

theorem width_information :
    depth (batches+1) (extent s ε) * extent s ε ≤
      widthCost T s p * (N * infoScale (multiplier T * ε) B) := by
  have ht := ratio_one T s
  have hlog := Real.log_nonneg ht
  have hc := depth_one (batches+1) h.card
  have hd := depth_one (batches+1) h.width
  have hj := depth_factor h.width h.card ht h.size batches
  have hd' : depth (batches+1) (extent s ε) ≤ (1+Real.log (ratio T s)) * depth (batches+1) J :=
    by nlinarith only [hj,hlog,hc]
  have he : extent s ε ≤ ratio T s * J := h.size
  refine (mul_le_mul hd' he (zero_le_one.trans h.width)
    (zero_le_one.trans (hd.trans hd'))).trans ?_
  refine le_trans (le_of_eq (by ring :
    (1+Real.log (ratio T s)) * depth (batches+1) J * (ratio T s * J) =
    ratio T s * (1+Real.log (ratio T s)) * (depth (batches+1) J * J))) ?_
  rw [widthCost,mul_assoc _ (gridCost _ _)]
  exact mul_le_mul_of_nonneg_left (grid_information h hf hp hb) (by positivity)

#print axioms grid_information
#print axioms width_information

end Visible
end Lines
end QuantumLearning.Stationary
