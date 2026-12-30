import StopBridgeMeasuredDeclared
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
variable [DecidableEq β]

/-- An output readout at the end of a declared experiment can be
absorbed into an allowed finite output map with exactly the same effect. -/
def Allowed (B : Declared.Blocks I E) (i : I) (Y : E → Mat β) (M : Report β) :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (C : Operation β A),
    C.pull 1 = M.effect → B i A (C.push ∘ Y)

theorem supply (hm : Model B Q) (hs : S.Finite)
    {M : Report β} {G : M.events.X → Ω → E → ℝ}
    (hx : ∀ x, (X x).PosSemidef) (hy : ∀ x, (Y x).PosSemidef)
    (ha : Allowed B i Y M) (hg : M.Measurable G)
    (h : ∀ j, M.events.good j → Declared.Protocol B Ω (Declared.after S i)
      (fun x => X x ⊗ₖ M.output Y j x) (G j)) :
    Declared.Protocol B Ω S X (M.expected G) := by
  have hfg := along_fg hm.rank ((coordinates_fg X).mul (coordinates_fg Y)) (finite_after hs i)
  obtain ⟨A,_,_,D,he,hd⟩ := M.compress (Y:=Y)
    (R:=@Declared.Protocol E I B Ω _ (Declared.after S i))
    (fun hc h => .process hc h) (fun h k _ => scale h k) hg hx hfg
    (fun j hj => response (h j hj) hm ((contains X).tensor ((contains Y).push (M.map j))))
    (fun j hj => distribution (h j hj) hm
      (fun x => (hx x).kronecker ((M.map j).push_psd (hy x)))) h
  exact .step i (ha D he) hd

#print axioms supply
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
