import StopBridgeWeights

/-!
# Attainable gradient sets for finite stopping trees

The recursive set retains one conditional report per block and uses a
unit Euclidean budget for the coefficients. All child choices are made
by observed duration. An experiment in this class has a concrete law
and needs no retained archive other than those classical records.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

open StopTail

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Layout E} {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}

inductive QubitTree :
    Layout E → {Ω : Type} → [Fintype Ω] → (Ω → E → ℝ) → Prop
  | done : QubitTree (.done : Layout E) (fun _ : Unit => fun _ => 1)
  | next {b : Block E} (u : b.Controls) {q : ℕ → ℝ} {t : ℕ}
      (ht : StopFilter.Last b.count q t) {child : Fin b.count → Layout E}
      {Ω : Fin b.count → Type} [∀ i, Fintype (Ω i)] {P : ∀ i, Ω i → E → ℝ}
      (hn : ∀ i, QubitTree (child i) (P i)) :
      QubitTree (.node b child) (b.combine u q t P)

theorem QubitTree.starts (h : QubitTree T P) : Starts T P := by
  induction h with
  | done => exact Starts.initial
  | next u ht _ ih => exact Block.continue_physical _ u ht ih

theorem QubitTree.physical (h : QubitTree T P) : Physical T P := h.starts.physical

variable [FiniteDimensional ℝ E] {G : E →L[ℝ] ℝ}

inductive Design : Layout E → (E →L[ℝ] ℝ) → Prop
  | done : Design (.done : Layout E) 0
  | node {b : Block E} {child : Fin b.count → Layout E}
      (u : b.Controls) {q : ℕ → ℝ} (hq : IsLaw b.count q)
      (r : ℝ) (c : Fin b.count → ℝ) (hw : r^2 + ∑ i, c i ^ 2 ≤ 1)
      {G : Fin b.count → E →L[ℝ] ℝ} (hn : ∀ i, Design (child i) (G i)) :
      Design (.node b child) (b.combineGain u q r c G)

theorem Design.realized (h : Design T G) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ),
      QubitTree T P ∧ Moments P Y G := by
  induction h with
  | done =>
    refine ⟨Unit,inferInstance,_,fun _ => 0,.done,?_⟩
    constructor
    · simp
    · simp [second]
    · intro v; simp
  | @node b child u q hq r c hw G _ ih =>
    choose Ω f P Y ht hm using ih
    obtain ⟨t,hl⟩ := StopFilter.exists_last hq
    exact ⟨Block.Labels Ω,inferInstance,_,_,.next u hl ht,
      Block.weighted u hl (fun i => (ht i).starts) hm r c hw⟩

theorem Design.bound (h : Design T G) (v : E) : (G v) ^ 2 ≤ T.value v := by
  obtain ⟨_,_,_,_,hp,hm⟩ := h.realized
  exact (hm.score hp.starts v).trans (hp.physical.upper v).2.2

theorem Design.upper (h : Design T G) (v : E) : |G v| ≤ √(T.value v) := by
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h.bound v)

theorem Design.zero (T : Layout E) : Design T 0 := by
  induction T with
  | done => exact .done
  | node b child ih =>
    obtain ⟨u,_⟩ := b.extreme_controls 0
    have h := Design.node (b := b) (child := child) u (Layout.chosen b child 0) 0
      (fun _ => 0) (by simp) ih
    simpa [Block.combineGain] using h

theorem Design.negate (h : Design T G) : Design T (-G) := by
  cases h with
  | done => rw [neg_zero]; exact .done
  | @node b child u q hq r c hw G hn =>
    have hh := Design.node (b := b) (child := child) u hq (-r) (fun i => -c i)
      (by simpa only [neg_sq] using hw) hn
    have he : b.combineGain u q (-r) (fun i => -c i) G = -(b.combineGain u q r c G) := by
      ext v
      simp [Block.combineGain_apply]
      ring
    rw [he] at hh
    exact hh

#print axioms QubitTree.starts
#print axioms QubitTree.physical
#print axioms Design.realized
#print axioms Design.bound
#print axioms Design.upper
#print axioms Design.zero
#print axioms Design.negate

end QuantumLearning.StopBridge
