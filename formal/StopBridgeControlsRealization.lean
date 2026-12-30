import StopBridgeControlsEmbed
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
variable {Q : Event → ℝ → ℝ}
open scoped Classical
variable {H : Ω → Mat α} {g : Ω → ℝ}
theorem Can.atomic (h : Can flex B P) (g : Ω → ℝ) :
    Yields flex B (Controls.atomic P g) := by
  obtain ⟨α,_,_,X,hx,ht,hh⟩ := can_iff.mp h
  refine ⟨α,inferInstance,inferInstance,X,hx,ht,_,embed hh g,?_⟩
  exact (measure_atomic _ (distribution hh fun _ => hx).pos).symm

theorem Can.error (h : Can flex B P) (d : ℝ → ℝ) (g : Ω → ℝ) (x : ℝ) :
    Circle.error d (Controls.atomic P g) x = risk d P g x := by
  have hp := (h.model (Cap.total _)).nonneg
  unfold Circle.error Controls.atomic risk
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp i x),
      smul_eq_mul,mul_comm]
  exact fun i _ => (integrable_dirac eNorm_lt_top).smul_measure
    ENNReal.ofReal_ne_top

theorem upper : finiteSet d flex B ⊆ achievable d flex B := by
  rintro _ ⟨Ω,_,P,g,hp,hb⟩
  exact ⟨_,hp.atomic g,fun x => (hp.error d g x).trans_le (hb x)⟩

theorem equality (hd : Loss d) (hc : Circular d) (ht : Continuous d) (hB : Positive B) :
    sInf (achievable d flex B) = minimax d flex B :=
  sandwich hd hc ht hB (fun _ h => lower h) upper

#print axioms Can.atomic
#print axioms Can.error
#print axioms upper
#print axioms equality
end Controls
end QuantumLearning.StopBridge.Circle
