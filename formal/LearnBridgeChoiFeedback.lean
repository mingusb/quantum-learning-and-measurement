import LearnBridgeChoiFlow

/-!
# Intermediate Choi instruments as nodes of a feedback experiment
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

open Filter ProbabilityTheory Calibration
open scoped Topology
universe u
variable {X : Type*} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {M : X → Device.{u} a} {ν : Measure Y} {μ : X → Measure Ω}
  {l b r : ℝ}
  [CompleteSpace H] [FiniteDimensional ℂ H]
  [CompleteSpace G] [FiniteDimensional ℂ G]
  {v : ∀ x, Joint (M x).E H}

variable {ι : Type} [Fintype ι] [Nontrivial H]

theorem Tree.choi (hl : l ≤ b) (hr : b ≤ r) (S : Bath H 1)
    (P : Choi.Process Y ι H) (K : X → Kernel Y Ω)
    (tail : ∀ y, Tree M r b (fun x => send (P.stack y)
      (outgoing (M x).bath S l b (v x))) (fun x => K x y)) :
    Tree M r l v (fun x => K x ∘ₘ P.reference) :=
  Tree.branch hl hr v S P.instrument K tail

theorem choi_reduction {J : Type*} [Fintype J] (z : J → X)
    (hl : l ≤ b) (hr : b ≤ r) (S : Bath H 1)
    (P : Choi.Process Y ι H) (K : X → Kernel Y Ω)
    (tail : ∀ y, Tree M r b (fun x => send (P.stack y)
      (outgoing (M x).bath S l b (v x))) (fun x => K x y))
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ D : Dilation H, ∀ i, D.run (M (z i)).bath l r (v (z i)) =
      (K (z i) ∘ₘ P.reference).real s :=
  (Tree.choi hl hr S P K tail).reduce z hs

#print axioms Tree.choi
#print axioms choi_reduction

end Feedback
end QuantumLearning.Control
