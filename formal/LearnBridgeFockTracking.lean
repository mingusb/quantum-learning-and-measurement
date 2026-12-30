import LearnBridgeFockJoin

/-!
# Tracking a conditional history by one finite coherent program
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

open Wick During
open Wick.Readout (Budget)
open QuantumLearning.Control.Readout (Detector effect state)
open QuantumLearning.Control.Feedback (Instrument action_slide send_comp exitAt enter Stack small_comp)
variable {ι : Type} [Fintype ι] {M G s d : ℝ}
    (A : Budget ι G) (P : Spectrum ι M) (S : Program ι H)

variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {μ : X → Measure Ω} {ν : Measure Y}
    {v : Hold ι H} {V : ∀ x, Joint (Space (D x).Space) H} {A}
open ProbabilityTheory

def Tracked (D : X → Spectrum ι M) (A : Budget ι G) (t : ℝ)
    (v : Hold ι H) (V : ∀ x, Joint (Space (D x).Space) H) : Prop :=
  ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
    (_ : CompleteSpace L) (_ : FiniteDimensional ℂ L)
    (u : L) (S : Program ι L) (W : L →L[ℂ] H),
    ‖u‖ = 1 ∧
    (∀ e K, K.Pairwise (· ≤ ·) → v.ket e K = W (S.slice e 0 t K u)) ∧
    (∀ x, V x = send W (transit A (D x) S 0 t (atom (vacuum (D x).Space) u)))

namespace Tracked
variable (h : Tracked D A t v V)

def idle (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Program ι H where
  field _ _ := 0
  strong _ := stronglyMeasurable_const
  hermitian _ _ := by simp
  small _ _ := by simp

omit [Fintype ι] in
theorem trivial_slice (e : Bool) (L : List (Stamp ι)) :
    S.slice e t t L = 1 := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [Program.slice,ih]
    rcases u with ⟨_|⟨_,_⟩,_⟩ <;> simp [Program.single]

theorem start [FiniteDimensional ℂ H] {u : H} (hu : ‖u‖ = 1) :
    Tracked D A 0 (Hold.start u) (fun x => atom (vacuum (D x).Space) u) := by
  refine ⟨H,_,_,_,inferInstance,u,idle ι H,1,hu,?_,?_⟩
  · intro e K _
    rw [trivial_slice]
    rfl
  intro x
  rw [transit,Tower.travel_zero _ le_rfl,QuantumLearning.Control.Readout.send_one]
  rfl

include h in
omit [CompleteSpace H] [CompleteSpace F] in
theorem push (W : H →L[ℂ] F) :
    Tracked D A t (v.push W) (fun x => send W (V x)) := by
  obtain ⟨L,nL,iL,cL,dL,u,S,B,hu,hk,hv⟩ := h
  refine ⟨L,nL,iL,cL,dL,u,S,W.comp B,hu,?_,?_⟩
  · exact fun e K hs => congrArg W (hk e K hs)
  exact fun x => by dsimp only; rw [hv x,send_comp]

include h in
theorem advance [FiniteDimensional ℂ H] (ht : 0 ≤ t) (hr : t ≤ r) :
    Tracked D A r (v.advance S t r) (fun x => transit A (D x) S t r (V x)) := by
  obtain ⟨L,nL,iL,cL,dL,u,U,W,hu,hk,hv⟩ := h
  refine ⟨Dilation.Register L H,_,_,_,inferInstance,Dilation.store W u,
    Dilation.join U W S t,Dilation.extract W,((Dilation.store W).norm_map _).trans hu,?_,?_⟩
  · intro e K hs
    change S.slice e t r K (v.ket e K) = _
    rw [hk e K hs]
    exact (Dilation.sliced U W S ht hr hs e u).symm
  intro x
  dsimp only
  rw [hv x,← Dilation.evolved A (D x) U W S ht hr,send_atom]
  rfl

#print axioms start
#print axioms advance

end Tracked
end Boson
end QuantumLearning.Stationary
