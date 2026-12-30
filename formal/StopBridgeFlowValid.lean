import StopBridgeFlowLaw
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
namespace Flow
variable {G : ∀ i, Flow D (L i) (Y' i)} {F : Flow D B Y} {M : Matrix Y B ℂ}

theorem valid_read (D : Type) [Fintype D] [DecidableEq D] (hm : Mᴴ * M = 1) :
    Valid (read D M) := by
  refine ⟨fun _ a => funext fun y => terminal_weights a y,?_,?_⟩
  · intro J hJ P
    change ∑ y, (push M P y y).re = _
    rw [← Complex.re_sum]
    exact congrArg Complex.re (push_trace hm P)
  · intro J K hJ hj P Q hp hpq y
    have hh : 0 ≤ (push M Q - push M P) y y :=
      (Matrix.le_iff.mp (push_mono M hpq)).diag_nonneg
    rw [Matrix.sub_apply,Complex.nonneg_iff,Complex.sub_re,sub_nonneg] at hh
    exact hh.1

theorem valid_branch (hr : Complete R') (hg : ∀ i, Valid (G i)) :
    Valid (branch R' G) := by
  refine ⟨?_,?_,?_⟩
  · intro V a
    funext ⟨i,y⟩
    change (G i).output (choiOp V) (push (R' i) (project a)) y = _
    rw [push_pure,(hg i).pure]
    rfl
  · intro J hJ P
    rw [Fintype.sum_sigma]
    simp only [branch,fun i => (hg i).trace _ hJ,← Complex.re_sum,hr.trace]
  · intro J K hJ hj P Q hp hpq y
    exact (hg y.1).order _ _ hJ hj _ _ (push_psd _ hp) (push_mono _ hpq) _

theorem valid_next {F : Flow D (D × E) Y} (hw : Wᴴ * W = 1) (hf : Valid F) :
    Valid (next W F) := by
  refine ⟨?_,?_,?_⟩
  · intro V a
    change F.output (choiOp V) (send (choiOp V) (push W (project a))) = _
    rw [push_pure,send_pure,hf.pure]
    rfl
  · intro J hJ P
    change ∑ y, F.output J (send J (push W P)) y = _
    rw [hf.trace _ hJ,send_trace hJ,push_trace hw]
  · intro J K hJ hj P Q hp hpq y
    have hk := Matrix.nonneg_iff_posSemidef.mp (hJ.nonneg.trans hj)
    exact hf.order J K hJ hj _ _ (send_psd hJ (push_psd W hp))
      ((send_le hj (push_psd W hp)).trans (send_mono hk (push_mono W hpq))) y

#print axioms valid_read
#print axioms valid_branch
#print axioms valid_next
end Flow
end Cuts
end Phase.Certification.Integrated
