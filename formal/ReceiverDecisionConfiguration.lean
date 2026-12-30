import ReceiverDecisionInteraction
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A confined separation and an arbitrary auxiliary Hilbert space
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory
open scoped InnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Geometry (ν : Measure Ω) where
  μ : ℝ
  b : ℝ
  x : Ω → ℂ
  mass_nonneg : 0 ≤ μ
  radius_nonneg : 0 ≤ b
  measurable : Measurable x
  support : ∀ᵐ i ∂ν, ‖x i‖ ≤ b

variable (g : Geometry ν)

def Geometry.price (E : ℂ) (i : Ω) : ℂ := (energy g.μ (g.x i) E:ℂ)

def Geometry.scale (Y : ℂ) : ℝ := g.μ * g.b^2 / 2 * ‖Y‖

lemma Geometry.scalar_bound (E : ℂ) :
    ∀ᵐ i ∂ν, ‖g.price E i‖ ≤ g.scale E := by
  filter_upwards [g.support] with i hi
  have h := energy_limit g.mass_nonneg hi E 0
  have hz : energy g.μ (g.x i) 0 = 0 := by simp [energy,quadrupole,projection]
  simpa only [price,Complex.norm_real,Real.norm_eq_abs,scale,hz,sub_zero] using h

lemma Geometry.multiplier_mem (E : ℂ) (v : Lp H 2 ν) :
    MemLp (fun i => g.price E i • v i) 2 ν := by
  have hc : Continuous (fun z : ℂ => (energy g.μ z E:ℂ)) := by
    unfold energy quadrupole projection
    fun_prop
  have hp : Measurable (g.price E) := hc.measurable.comp g.measurable
  refine MemLp.of_le_mul (c := g.scale E) (Lp.memLp v)
    (hp.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)) ?_
  filter_upwards [g.scalar_bound E] with i hi
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

def Geometry.act (E : ℂ) (v : Lp H 2 ν) := (g.multiplier_mem E v).toLp (fun i => g.price E i • v i)

lemma Geometry.act_apply (E : ℂ) (v : Lp H 2 ν) :
    ∀ᵐ i ∂ν, g.act E v i = g.price E i • v i :=
  (g.multiplier_mem E v).coeFn_toLp


end QuantumLearning.Receiver.Decision.Confined

#print axioms QuantumLearning.Receiver.Decision.Confined.Geometry.scalar_bound
#print axioms QuantumLearning.Receiver.Decision.Confined.Geometry.multiplier_mem
#print axioms QuantumLearning.Receiver.Decision.Confined.Geometry.act_apply

