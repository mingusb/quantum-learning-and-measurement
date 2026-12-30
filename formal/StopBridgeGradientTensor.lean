import StopBridgeFeedCall
import StopBridgeMeasuredComplete
import StopBridgeSlotSmooth
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
theorem gate (a : Gate E) :
    DifferentiableAt ℝ (fun x => Unitary.matrix (a.U x)) 0 :=
  ((Phase.Radius.smooth_choi (a.U 0)).comp 0 a.tangent.differentiableAt).const_smul
    (Fintype.card a.space : ℂ)

omit [DecidableEq α] in
theorem entry (hx : DifferentiableAt ℝ X 0) (i j : α) :
    DifferentiableAt ℝ (fun x => X x i j) 0 :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.differentiableAt.comp 0 hx

theorem product {g : ι → E → ℂ} (h : ∀ j, DifferentiableAt ℝ (g j) 0) (s : Finset ι) :
    DifferentiableAt ℝ (fun x => ∏ j ∈ s, g j x) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (differentiableAt_const (𝕜:=ℝ) (1:ℂ) (x:=(0:E)))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem tensor [Fintype ι] [DecidableEq ι] {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {f : E → ∀ i, Mat (n i)} (h : ∀ i, DifferentiableAt ℝ (fun x => f x i) 0) :
    DifferentiableAt ℝ (fun x => Stream.tensor (f x)) 0 := by
  have hd : DifferentiableAt ℝ (fun x => fun i j => Stream.tensor (f x) i j) 0 :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
      product (g:=fun k x => f x k (i k) (j k)) (fun k => entry (h k) _ _) univ
  exact hd

omit [DecidableEq α] [DecidableEq β] in
theorem joint (hx : DifferentiableAt ℝ X 0) (hy : DifferentiableAt ℝ Y 0) :
    DifferentiableAt ℝ (fun x => X x ⊗ₖ Y x) 0 := by
  have h : DifferentiableAt ℝ (fun x => fun i j => (X x ⊗ₖ Y x) i j) 0 :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
      (entry hx i.1 j.1).mul (entry hy i.2 j.2)
  exact h

#print axioms gate
#print axioms tensor
#print axioms joint
end Gradient
end QuantumLearning.StopBridge
