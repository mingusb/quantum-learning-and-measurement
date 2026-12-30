import LearnBridgeFockTail

/-!
# The Wick response is the expectation of the actual vacuum propagator
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)

def prepared := (spectral P R).propagator 1 (seed P R)

def finite (k : ℕ) := (spectral P R).approx k 1 (seed P R)

theorem finite_estimate (n : ℕ) :
    ‖inner ℂ (finite P R (2*n)) (send R.observe (finite P R (2*n))) -
      ∑ i ∈ range n, R.term P i‖ ≤ bound (2 * (scale M (2*n) * G)) (2*n) := by
  have h := Dyson.error (enlarged P R (2*n)) (2*n)
  rw [directed_enlarged,partial_exact _ _ le_rfl] at h
  exact h

theorem strong_vacuum : Tendsto (finite P R) atTop (𝓝 (prepared P R)) :=
  (spectral P R).converges zero_le_one _

theorem finite_readout :
    Tendsto (fun n : ℕ => inner ℂ (finite P R (2*n)) (send R.observe (finite P R (2*n))))
      atTop (𝓝 (inner ℂ (prepared P R) (send R.observe (prepared P R)))) := by
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  have ht := (strong_vacuum P R).comp he
  exact ht.inner (((send R.observe).continuous.tendsto _).comp ht)

theorem vacuum_response :
    inner ℂ (prepared P R) (send R.observe (prepared P R)) = R.response P := by
  have hz := squeeze_zero_norm (finite_estimate P R) (tail_tends P.nonneg G)
  have hu := (finite_readout P R).sub (R.term_summable P).hasSum.tendsto_sum_nat
  exact sub_eq_zero.mp (tendsto_nhds_unique hu hz)

theorem prepared_norm : ‖prepared P R‖ = ‖R.input‖ := by
  refine tendsto_nhds_unique (strong_vacuum P R).norm ?_
  simp only [finite,Tower.approx_iso _ _ zero_le_one,seed_norm,tendsto_const_nhds]

#print axioms vacuum_response
#print axioms prepared_norm

end Boson
end QuantumLearning.Stationary
