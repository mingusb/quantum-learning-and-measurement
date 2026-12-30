import StopBridgeMeasuredComplete
import StopBridgeDyadPrice
import ResetBridgeRenewDetect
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
def expand (Q : I → Submodule ℝ (E → ℝ)) :
    Submodule ℝ (E → ℝ) → List I → Submodule ℝ (E → ℝ)
  | W, [] => W
  | W, i :: l => expand Q (W * Q i) l

def along (Q : I → Submodule ℝ (E → ℝ)) (W : Submodule ℝ (E → ℝ))
    (S : Set (List I)) := ⨆ l : S, expand Q W l.val

theorem expand_fg (hq : ∀ i, (Q i).FG) (hw : W.FG) (l : List I) :
    (expand Q W l).FG := by
  induction l generalizing W with
  | nil => exact hw
  | cons i _ ih => exact ih (hw.mul (hq i))

theorem along_fg (hq : ∀ i, (Q i).FG) (hw : W.FG) (hs : S.Finite) :
    (along Q W S).FG := by
  let _ := hs.fintype
  exact Submodule.fg_iSup _ fun l => expand_fg hq hw l.val

theorem terminal (Q : I → Submodule ℝ (E → ℝ)) (W : Submodule ℝ (E → ℝ)) (h : [] ∈ S) :
    W ≤ along Q W S :=
  le_iSup (fun l : S => expand Q W l.val) ⟨[],h⟩

theorem advance (Q : I → Submodule ℝ (E → ℝ)) (W : Submodule ℝ (E → ℝ)) (S : Set (List I))
    (i : I) : along Q (W * Q i) (Declared.after S i) ≤ along Q W S :=
  iSup_le fun l => le_iSup (fun l : S => expand Q W l.val) ⟨i::l.val,l.prop⟩

theorem finite_after (hs : S.Finite) (i : I) : (Declared.after S i).Finite :=
  hs.preimage (show Set.InjOn (List.cons i) _ from fun _ _ _ _ h => (List.cons.inj h).2)

#print axioms along_fg
#print axioms advance
#print axioms finite_after
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
