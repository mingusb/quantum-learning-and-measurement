import StopBridgeMeasuredEnvelope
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
variable [DecidableEq α] [Fintype ι]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation α (A i)} {good : ι → Prop} {G : ι → Ω → E → ℝ}
theorem Distribution.read {H : Ω → Mat α} (hh : POVM H) (hx : ∀ x, (X x).PosSemidef) :
    Distribution X (fun y x => rp (H y) (X x)) :=
  ⟨fun y x => rp_nonneg (hh.positive y) (hx x),fun x => hh.read_total (fun _ => X x) 0⟩

omit [DecidableEq α] [∀ i, DecidableEq (A i)] in
theorem Distribution.combine {Z : ∀ i, E → Mat (A i)}
    (ht : ∀ x, ∑ i, (Z i x).trace.re = (X x).trace.re)
    (h : ∀ i, Distribution (Z i) (G i)) : Distribution X (marginal G) := by
  refine ⟨fun y x => sum_nonneg fun i _ => (h i).pos y x,fun x => ?_⟩
  unfold marginal
  rw [sum_comm]
  exact (sum_congr rfl fun i _ => (h i).total x).trans (ht x)

theorem Distribution.process (hc : Complete C)
    (h : ∀ i, Distribution ((C i).push ∘ X) (G i)) : Distribution X (marginal G) :=
  combine (fun x => hc.mass_preserved (fun _ => X x) 0) h

omit [DecidableEq α] [∀ i, DecidableEq (A i)] in
theorem Distribution.step {Z : ∀ i, E → Mat (A i)}
    (ht : ∀ x, ∑ i, (Z i x).trace = 1)
    (h : ∀ i, Distribution (fun x => X x ⊗ₖ Z i x) (G i)) :
    Distribution X (marginal G) := by
  refine combine ?_ h
  intro x
  simp only [trace_kronecker,← Complex.re_sum,← Finset.mul_sum,ht,mul_one]

omit [DecidableEq α] in
theorem Distribution.preset (ht : ∀ x, (Y x).trace = 1)
    (h : Distribution (fun x => X x ⊗ₖ Y x) P) : Distribution X P := by
  refine ⟨h.pos,fun x => (h.total x).trans ?_⟩
  rw [trace_kronecker,ht,mul_one]

#print axioms Distribution.read
#print axioms Distribution.process
#print axioms Distribution.step
#print axioms Distribution.preset
end MeasurablePolicy
end QuantumLearning.StopBridge
