import StopBridgeMeasuredStopped
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
open QuantumLearning.StopBridge.Dyadic
variable {A : Type} [Fintype A] [DecidableEq A] {V : Submodule ℝ (Mat A)}
  {f : E → Mat A} {F : Set (List ℕ)} {n m : ℕ}
namespace Stop
variable [Fintype ι] {d : ι → ℕ} {M : ∀ i, Report (Fin (d i) → A)}
def Durations (V : Submodule ℝ (Mat A)) (d : ι → ℕ) (M : ∀ i, Report (Fin (d i) → A)) :=
  ∀ Y : ℕ → Mat A, (∀ j, proc V (Y j)) →
    ∑ i, ((M i).effect * tape (d i) Y).trace = 1

theorem valid_iff {B : ι → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    {C : ∀ i, Operation (Fin (d i) → A) (B i)} (he : ∀ i, (C i).pull 1 = (M i).effect) :
    Valid V d C ↔ Durations V d M := by
  unfold Valid Durations
  simp only [Operation.trace_push,he]

theorem compress {M : Report (Fin n → A)} {G : M.events.X → Ω → E → ℝ}
    (hf : ∀ x, proc V (f x)) (hs : F.Finite)
    (hm : M.Measurable G) (hx : ∀ x, (X x).PosSemidef)
    (h : ∀ i, M.events.good i →
      Stopped V f Ω F (fun x => X x ⊗ₖ M.output (slots f n) i x) (G i)) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (D : Operation (Fin n → A) B),
      D.pull 1 = M.effect ∧ Stopped V f Ω F
        (fun x => X x ⊗ₖ D.push (slots f n x)) (M.expected G) := by
  refine M.compress (R:=@Stopped A _ _ E V f Ω _ F) (fun hc h => .process hc h)
    (fun h k _ => scale h k) hm hx
    (along_fg (rank f) ((coordinates_fg X).mul (rank f n)) hs) ?_ ?_ h
  · exact fun i hi => response (h i hi) ((contains X).tensor ((contains (slots f n)).push (M.map i)))
  · exact fun i hi => distribution (h i hi) hf
      (fun x => (hx x).kronecker ((M.map i).push_psd (copies_psd n (hf x).1)))

theorem step {G : ∀ i, (M i).events.X → Ω → E → ℝ}
    (hf : ∀ x, proc V (f x)) (hs : F.Finite)
    (hp : Durations V d M) (hl : ∀ i, (Declared.after F (d i)).Nonempty)
    (hm : ∀ i, (M i).Measurable (G i)) (hx : ∀ x, (X x).PosSemidef)
    (h : ∀ i j, (M i).events.good j → Stopped V f Ω (Declared.after F (d i))
      (fun x => X x ⊗ₖ (M i).output (slots f (d i)) j x) (G i j)) :
    Stopped V f Ω F X (marginal (fun i => (M i).expected (G i))) := by
  choose B f d D he hh using fun i =>
    compress hf (finite_after hs (d i)) (hm i) hx (h i)
  exact .step ((valid_iff he).mpr hp) hl hh

#print axioms valid_iff
#print axioms compress
#print axioms step
end Stop
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
