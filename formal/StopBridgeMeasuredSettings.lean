import StopBridgeMeasuredChoice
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
namespace Settings
open WordFamily Exclusive Declared
variable {n m : ℕ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : I → Segment E} {s : Segment E}
omit [FiniteDimensional ℝ E] in
theorem model {u : E → I → ℝ} (hb : ∀ v, Bounded B v (u v))
    (hq : ∀ i, (Q i).FG)
    (h : ∀ i {α : Type} [Fintype α] [DecidableEq α] {X : E → Mat α},
      B i α X → Contains (Q i) X) : Model B Q := by
  refine ⟨hq,?_⟩
  intro i α _ _ X hx
  have hp (x : E) : (X x).PosSemidef := by
    simpa only [line,one_smul] using (hb x i hx).1.psd 1
  refine ⟨hp,fun x => ?_,h i hx⟩
  apply Complex.ext
  · simpa only [mass,line,one_smul,Complex.one_re] using (hb x i hx).2.1 1
  · exact (Complex.nonneg_iff.mp (hp x).trace_nonneg).2.symm

def Basis (σ : I → Segment E) := ∀ i, (all (σ i)).FG

def responses (σ : I → Segment E) (i : I) :=
  polynomial (all (σ i)) (σ i).length

theorem finite_basis (h : ∀ i, FiniteMenu (σ i)) : Basis σ :=
  fun i => finite (h i)

theorem joint_model (h : Basis σ) : Model (Joint σ) (responses σ) :=
  model (joint_bound σ) (fun i => polynomial_fg (h i) _)
    (fun i _ _ _ _ hx => joint (covers (σ i)) hx)

theorem flexible_model (h : Basis σ) : Model (Flexible σ) (responses σ) :=
  model (flexible_bound σ) (fun i => polynomial_fg (h i) _)
    (fun i _ _ _ _ hx => flexible (covers (σ i)) hx)

#print axioms model
#print axioms joint_model
#print axioms flexible_model
end Settings
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
