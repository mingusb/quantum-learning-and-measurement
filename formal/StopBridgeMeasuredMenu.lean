import StopBridgeMeasuredPolynomial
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
def choi (a : Gate E) (x : E) := StopHull.Unitary.matrix (a.U x)

def Covers (s : Segment E) (W : Submodule ℝ (E → ℝ)) :=
  ∀ j < s.length, ∀ a ∈ (s.menu j).choices, Contains W (choi a)

def FiniteMenu (s : Segment E) := ∀ j < s.length, (s.menu j).choices.Finite

def all (s : Segment E) : Submodule ℝ (E → ℝ) :=
  ⨆ j : Fin s.length, ⨆ a : (s.menu j).choices, coordinates (choi a.val)

theorem finite (h : FiniteMenu s) : (all s).FG := by
  apply Submodule.fg_iSup
  intro j
  let _ := (h j j.prop).fintype
  exact Submodule.fg_iSup _ fun a => coordinates_fg (choi a.val)

theorem covers (s : Segment E) : Covers s (all s) := by
  intro j hj a ha L
  have hs : coordinates (choi a) ≤ (⨆ a : (s.menu j).choices, coordinates (choi a.val)) :=
    le_iSup (fun a : (s.menu j).choices => coordinates (choi a.val)) ⟨a,ha⟩
  have ht : (⨆ a : (s.menu j).choices, coordinates (choi a.val)) ≤ all s :=
    le_iSup (fun j : Fin s.length => ⨆ a : (s.menu j).choices, coordinates (choi a.val)) ⟨j,hj⟩
  exact ht (hs (contains (choi a) L))

theorem tensor {a : ι → Gate E} {T : Finset ι} (h : Covers s W)
    (ht : T.card ≤ s.length)
    (ha : ∀ i ∈ T, ∃ j < s.length, a i ∈ (s.menu j).choices) :
    Contains (polynomial W s.length)
      (fun x => Stream.tensor (onWord T (installed a x))) := by
  classical
  apply matrix
  intro u v L
  have hh (j : T) : Contains W (fun x => choi (a j.val) x (u j) (v j)) := by
    obtain ⟨k,hk,hj⟩ := ha j j.prop
    exact entry (h k hk _ hj) _ _
  have hm : (Finset.univ : Finset T).card ≤ s.length := by simpa only [card_univ,Fintype.card_coe]
  exact polynomial_mono W hm (product univ (fun j _ => hh j) L)

#print axioms finite
#print axioms covers
#print axioms tensor
end Settings
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
