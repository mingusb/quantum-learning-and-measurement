import StopBridgeControlsNormalization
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
def Yields (flex : Bool) (B : Multiset ℕ) (μ : ℝ → Measure ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α)
    (hx : X.PosSemidef) (_ : X.trace = 1) (Q : Event → ℝ → ℝ)
    (h : Readout flex B (fun _ => X) Q), μ = (laws h fun _ => hx).measure

theorem Yields.output (h : Yields flex B μ) : Output flex B μ := by
  obtain ⟨α,_,_,X,hx,ht,Q,h,rfl⟩ := h
  have hl := laws h (fun _ => hx)
  refine ⟨fun x => hl.probability x ?_,fun q => can_iff.mp ?_⟩
  · exact (total h (fun _ => hx) x).trans (by rw [ht,Complex.one_re])
  have he : histogram hl.measure q = fun y => Q (cell q y) :=
    funext fun y => funext fun x => hl.real_eq x (cell q y)
  rw [he]
  exact ⟨α,inferInstance,inferInstance,X,hx,ht,project h q⟩

def achievable (d : ℝ → ℝ) (flex : Bool) (B : Multiset ℕ) :=
  {b | ∃ μ, Yields flex B μ ∧ ∀ θ, error d μ θ ≤ b}

theorem lower (h : b ∈ achievable d flex B) : Guarantees d flex B b := by
  obtain ⟨μ,hm,hb⟩ := h
  exact .inr ⟨μ,hm.output,hb⟩

theorem lower_bound (hd : Loss d) (ht : Continuous d)
    (hc : Cap B n) (h : b ∈ achievable d flex B) :
    1 / (1 + rate flex n * energy B) ≤ b :=
  (lower h).lower hd ht hc

#print axioms Yields.output
#print axioms lower
#print axioms lower_bound
end Controls
end QuantumLearning.StopBridge.Circle
