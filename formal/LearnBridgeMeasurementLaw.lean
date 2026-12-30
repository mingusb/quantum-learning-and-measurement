import LearnBridgeLineState

/-!
# Detector event probabilities and the density of their full record law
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

variable {i : ι} {z z' : Line}

namespace Archive
open QuantumLearning.Control.Feedback (Instrument)
open QuantumLearning.Control.Readout (state effect state_one state_effect)
open QuantumLearning.Control.Feedback (measurable_positive)
open QuantumLearning.Control.Readout (Detector sqrt_effect)
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Y : Type} [MeasurableSpace Y] (A : Detector Y H F) (D : Setting H G)
    [FiniteDimensional ℂ H] [Nontrivial H]

def read (z : Line) := A.law (average D z) fun L =>
  (average_effect D z L).symm ▸ integral_nonneg fun _ => sq_nonneg _

omit [Nontrivial H] in
theorem read_apply (z : Line) {s : Set Y} (hs : MeasurableSet s) :
    read A D z s =
      ENNReal.ofReal (∫ g, ‖A.branch s (D.out g z.1 (√z.2) 1)‖^2 ∂seeds) := by
  rw [read,Detector.law_apply _ _ _ hs,average_effect]

instance read_prob (z : Line) : IsProbabilityMeasure (read A D z) where
  measure_univ := by rw [read,Detector.law_univ,average_total,ENNReal.ofReal_one]

theorem weight_int (z : Line) :
    Integrable (weight (density A) D z) (control A) := by
  unfold weight
  simp_rw [← average_effect]
  exact (average D z).integrable_comp (density A).integrable

theorem read_density (z : Line) :
    read A D z = (control A).withDensity
      (fun y => ENNReal.ofReal (weight (density A) D z y)) := by
  ext s hs
  rw [read,Detector.law_apply _ _ _ hs,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (weight_int A D z).integrableOn
      (Eventually.of_forall fun y => weight_nonneg _ _ _ _)]
  unfold weight
  simp_rw [← average_effect]
  rw [(average D z).integral_comp_comm (density A).integrable.integrableOn,density_effect A hs]

theorem read_integral (z : Line) (f : Y → ℝ) :
    (∫ y, f y ∂read A D z) = ∫ y, weight (density A) D z y * f y ∂control A := by
  rw [read_density,integral_withDensity_eq_integral_toReal_smul₀
    (weight_int A D z).aemeasurable.ennreal_ofReal (Eventually.of_forall
      fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (weight_nonneg _ _ _ _),smul_eq_mul]

theorem read_integrable (z : Line) {f : Y → ℝ} (h : Integrable f (read A D z)) :
    Integrable (fun y => weight (density A) D z y * f y) (control A) := by
  rw [read_density] at h
  have h₁ := (integrable_withDensity_iff_integrable_smul₀
    (weight_int A D z).aemeasurable.real_toNNReal).mp h
  simpa only [NNReal.smul_def,Real.coe_toNNReal _ (weight_nonneg _ _ _ _),smul_eq_mul] using h₁

#print axioms read_apply
#print axioms read_density
#print axioms read_integrable

end Archive
end Lines
end QuantumLearning.Stationary
