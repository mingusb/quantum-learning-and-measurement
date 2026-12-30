import LearnBridgeChannelJet

/-!
# Norm control and integration for finite classical randomization
-/

open MeasureTheory Finset
noncomputable section
namespace QuantumLearning.Control

structure Lottery (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

namespace Lottery

variable {ι : Type*} [Fintype ι] (p : Lottery ι)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : ι → V} {c : ℝ}

def average (f : ι → V) := ∑ i, p.weight i • f i

theorem constant (c : V) : p.average (fun _ => c) = c := by
  rw [average, ← Finset.sum_smul, p.total, one_smul]

theorem add (f g : ι → V) : p.average (fun i => f i + g i) = p.average f + p.average g := by
  simp only [average, smul_add, sum_add_distrib]

theorem sub (f g : ι → V) : p.average (fun i => f i - g i) = p.average f - p.average g := by
  simp only [average, smul_sub, sum_sub_distrib]

theorem map (L : V →L[ℝ] W) (f : ι → V) :
    L (p.average f) = p.average (fun i => L (f i)) := by
  simp only [average, map_sum, map_smul]

theorem norm (hc : ∀ i, ‖f i‖ ≤ c) : ‖p.average f‖ ≤ c := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, p.weight i * c := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (p.nonneg i)]
      exact mul_le_mul_of_nonneg_left (hc i) (p.nonneg i)
    _ = c := by rw [← sum_mul, p.total, one_mul]

theorem norm_sub (hc : ∀ i, ‖f i - g i‖ ≤ c) : ‖p.average f - p.average g‖ ≤ c := by
  rw [← p.sub]
  exact p.norm hc

theorem integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ι → α → V}
    (hg : ∀ i, Integrable (g i) μ) :
    (∫ t, p.average (fun i => g i t) ∂μ) = p.average (fun i => ∫ t, g i t ∂μ) := by
  unfold average
  rw [integral_finsetSum (f := fun i t => p.weight i • g i t) _ (fun i _ => (hg i).smul (p.weight i))]
  simp only [integral_smul]

#print axioms norm_sub
#print axioms integral

end Lottery
end QuantumLearning.Control
