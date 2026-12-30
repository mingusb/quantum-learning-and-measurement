import StopBridgeCircleInfo
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

variable {B : Multiset ℕ} {flex : Bool}
  {α : Type} [Fintype α] [DecidableEq α] {X : ℝ → Mat α}

open MeasureTheory
variable {d : ℝ → ℝ}

structure Output (flex : Bool) (B : Multiset ℕ) (μ : ℝ → Measure ℝ) : Prop where
  probability : ∀ θ, IsProbabilityMeasure (μ θ)
  valid : ∀ {Ω : Type} [Fintype Ω] (q : Bins Ω), Performs flex B (histogram μ q)

/-- Uniform risk guarantees, with the phase ranging over every real representative. -/
def Guarantees (d : ℝ → ℝ) (flex : Bool) (B : Multiset ℕ) (b : ℝ) :=
  (∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ) (g : Ω → ℝ),
    Performs flex B P ∧ ∀ θ, risk d P g θ ≤ b) ∨
  (∃ μ, Output flex B μ ∧ ∀ θ, error d μ θ ≤ b)

def minimax (d : ℝ → ℝ) (flex : Bool) (B : Multiset ℕ) := sInf {b | Guarantees d flex B b}

theorem Output.general {μ : ℝ → Measure ℝ} (h : Output flex B μ) (hc : Cap B L) :
    General μ (rate flex L * energy B) :=
  ⟨h.probability,fun q => (h.valid q).model hc⟩

theorem Guarantees.lower (h : Guarantees d flex B b) (hd : Loss d) (ht : Continuous d)
    (hc : Cap B L) :
    1 / (1 + rate flex L * energy B) ≤ b := by
  rcases h with ⟨Ω,_,P,g,hp,hb⟩ | ⟨μ,hm,hb⟩
  · exact (hp.model hc).worst_lower hd g hb
  exact (hm.general hc).worst_lower hd ht hb

theorem Guarantees.le (h : Guarantees d flex B b) (hd : Loss d) (ht : Continuous d) :
    minimax d flex B ≤ b :=
  csInf_le (s := {r | Guarantees d flex B r})
    ⟨_,fun _ hh => Guarantees.lower hh hd ht (Cap.total _)⟩ h

theorem Guarantees.minimax_bound (h : Guarantees d flex B b) (hd : Loss d) (ht : Continuous d)
    (hc : Cap B L) :
    1 / (1 + rate flex L * energy B) ≤ minimax d flex B :=
  le_csInf (s := {r | Guarantees d flex B r}) ⟨b,h⟩
    (fun _ hh => Guarantees.lower hh hd ht hc)

theorem Performs.guarantees (h : Performs flex B P) (g : Ω → ℝ)
    (hb : ∀ θ, risk d P g θ ≤ b) :
    Guarantees d flex B b := .inl ⟨Ω,inferInstance,P,g,h,hb⟩

theorem Performs.uniform (h : Performs flex B P) (g : Ω → ℝ) (hd : Loss d) :
    Guarantees d flex B (π^2) :=
  h.guarantees g (fun θ => ((h.model (Cap.total _)).risk_sandwich hd g θ).2.2)

theorem Performs.lower (h : Performs flex B P) (hd : Loss d) (ht : Continuous d)
    (hc : Cap B L) :
    1 / (1 + rate flex L * energy B) ≤ minimax d flex B :=
  (h.uniform (fun _ => 0) hd).minimax_bound hd ht hc

theorem Performs.upper (h : Performs flex B P) (hd : Loss d) (ht : Continuous d)
    (g : Ω → ℝ) (hb : ∀ θ, risk d P g θ ≤ b) :
    minimax d flex B ≤ b := (h.guarantees g hb).le hd ht

#print axioms Output.general
#print axioms Guarantees.minimax_bound
#print axioms Performs.upper
end QuantumLearning.StopBridge.Circle
