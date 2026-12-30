import StopBridgeControlsMove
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
def finiteSet (d : ℝ → ℝ) (flex : Bool) (B : Multiset ℕ) :=
  {b : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ) (g : Ω → ℝ),
    Can flex B P ∧ ∀ θ, risk d P g θ ≤ b}

theorem nonempty (hd : Loss d) (hB : Positive B) (flex : Bool) :
    (finiteSet d flex B).Nonempty := by
  have h := (Fixed.feasible hB flex 0).performs
  refine ⟨π^2,_,_,_,fun _ => 0,can_iff.mpr h,?_⟩
  exact fun θ => ((h.model (Cap.total _)).risk_sandwich hd _ θ).2.2

theorem finite_guarantee (h : b ∈ finiteSet d flex B) : Guarantees d flex B b := by
  obtain ⟨Ω,_,P,g,hp,hb⟩ := h
  exact (can_iff.mp hp).guarantees g hb

theorem output_set (hd : Loss d) (hc : Circular d) (ht : Continuous d)
    (h : Output flex B μ) (hb : ∀ θ, error d μ θ ≤ b)
    (he : 0 < ε) : b + ε ∈ finiteSet d flex B := by
  obtain ⟨Ω,_,q,g,hq⟩ := quantizer hc ht he
  refine ⟨Ω,inferInstance,_,g,can_iff.mpr (h.valid q),fun θ => ?_⟩
  have : IsProbabilityMeasure (μ θ) := h.probability θ
  have hi := hd.integrable ht (μ θ) θ
  obtain ⟨hf,he⟩ := q.payoff (fun i => d (g i-θ)) (μ θ)
  have hh := integral_mono hf (hi.add (integrable_const ε)) (fun x => hq x θ)
  simp only [Pi.add_apply] at hh
  rw [he,integral_add hi (integrable_const ε),integral_const,probReal_univ,one_smul] at hh
  exact hh.trans (add_le_add_left (hb θ) _)

theorem approximate (hd : Loss d) (hc : Circular d) (ht : Continuous d)
    (h : Guarantees d flex B b) (he : 0 < ε) : b + ε ∈ finiteSet d flex B := by
  rcases h with ⟨Ω,_,P,g,hp,hb⟩ | ⟨μ,hm,hb⟩
  · exact ⟨Ω,inferInstance,_,g,can_iff.mpr hp,fun θ => (hb θ).trans
      (le_add_of_nonneg_right he.le)⟩
  exact output_set hd hc ht hm hb he

#print axioms nonempty
#print axioms finite_guarantee
#print axioms output_set
#print axioms approximate
end Controls
end QuantumLearning.StopBridge.Circle
