import StopBridgeCapacityPure
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {H : Type} [Fintype H] {I : H → Type} [∀ h, Fintype (I h)]
  {X : H → Params p → Ket A}
def evaluated (f : Θ → Mat D) (X : Θ → Mat A) (T : Operation (Entry D A) B)
    (θ : Θ) := T.push (source (f θ) (X θ))

def amplitude (f : Θ → Mat D) (x : Θ → Ket A) (T : Operation (Entry D A) B)
    (i : T.aux) (θ : Θ) : Ket B :=
  WithLp.toLp 2 (plug (T.op i) (f θ) *ᵥ (x θ).ofLp)

def branch (f : Θ → Mat D) (x : Θ → Ket A) (T : Operation (Entry D A) B)
    (i : T.aux) (θ : Θ) :=
  state (amplitude f x T i θ)

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [Fintype B] in
theorem refine_state (f : Θ → Mat D) (x : Θ → Ket A) (T : Operation (Entry D A) B)
    (θ : Θ) :
    evaluated f (state ∘ x) T θ = ∑ i, branch f x T i θ :=
  sum_congr rfl fun i _ => plug_state (T.op i) _ _

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] in
theorem refine_mass (f : Θ → Mat D) (x : Θ → Ket A) (T : Operation (Entry D A) B)
    (θ : Θ) :
    (evaluated f (state ∘ x) T θ).trace.re = ∑ i, ‖amplitude f x T i θ‖^2 := by
  rw [refine_state,Matrix.trace_sum,Complex.re_sum]
  exact sum_congr rfl fun i _ => state_trace _

variable (C : ∀ h, I h → Operation (Entry (Direction p) A) B)

def refineAmp (X : H → Params p → Ket A) (z : Σ h, Labels (C h)) :=
  amplitude (Star.U p) (X z.1) (C z.1 z.2.1) z.2.2

theorem refine_query (hx : Scheduled p ks X) (hc : ∀ h, Normalized (C h))
    (hk : Fintype.card B ≤ k+1) : Scheduled p (ks ++ [k]) (refineAmp C X) := by
  choose r L J _ h using fun a => (hc a).dilation
  have hb : finrank ℂ (Ket B) ≤ k+1 := by simpa only [Ket,finrank_euclideanSpace] using hk
  have hh := hx.call (B:=fun a => Labels (C a)) (W:=fun a => Ket (Fin (r a)))
    (fun a => encoder (h a).probe) (fun a => decoder (h a).readout) hb
  convert hh using 1
  funext z θ
  exact (instrument (h z.1) z.2 (X z.1 θ) θ).symm

#print axioms refine_state
#print axioms refine_mass
#print axioms refine_query
end Phase.MemorySchedule.Capacity
