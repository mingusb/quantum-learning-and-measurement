import ResetBridgeRenewCoin
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {r : Mat A → ℝ}
  {depth : ι → ℕ} {H : ∀ i, Mat (Fin (depth i) → A)}
  {l : List ℕ} {ε : ℝ}

omit [Nonempty A] in
lemma supported_mix {u : ι → Mat A → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hu : ∀ i, supported V L (u i)) : supported V L (lottery p u) := by
  intro α _ _ U
  choose P hP he using fun i => hu i α ((branch α (p i)).push ∘ U)
  refine ⟨_,.process (branch_complete hp ht) hP,fun X hx => ?_⟩
  rw [marginal,lottery,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [he i X hx,Function.comp_apply,branch_trace (hp i)]
    ring

omit [Nonempty A] in
lemma supported_step {u : ι → Mat A → ℝ} (hh : Dyadic.Readout V depth H)
    (hl : ∀ i, (Declared.after L (depth i)).Nonempty)
    (hu : ∀ i, supported V (Declared.after L (depth i)) (u i)) :
    supported V L (continueOn H u) := by
  intro α _ _ U
  obtain ⟨C,hc,he⟩ := hh.realization
  choose P hP ht using fun i => hu i (α × Unit)
    (fun X => U X ⊗ₖ Dyadic.output depth C id i X)
  refine ⟨_,.step hc hl hP,fun X hx => ?_⟩
  rw [marginal,continueOn,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : (Dyadic.output depth C id i X).trace = (Dyadic.base H X i : ℂ) :=
    he (fun _ => X) (fun _ => hx) i
  rw [ht i X hx,trace_kronecker,hv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

omit [Nonempty A] in
theorem Classic.implements (h : Classic V L r) : supported V L r := by
  induction h with
  | finish hl hq => exact supported_finish hl hq
  | mix hp ht _ ih => exact supported_mix hp ht ih
  | step hh hl _ ih => exact supported_step hh hl ih

omit [Nonempty A] in
theorem Classic.future (h : Classic V L r) :
    ∃ P : Bool → Mat A → ℝ, Future V L P ∧ ∀ X, proc V X → P true X = r X := by
  obtain ⟨P,hP,he⟩ := h.implements Unit (fun _ => 1)
  have ht : (1:Mat Unit).trace = 1 := by simp
  refine ⟨P,⟨Unit,_,_,1,PosSemidef.one,ht,hP⟩,fun X hx => ?_⟩
  rw [he _ hx,ht,Complex.one_re,_root_.one_mul]

omit [Nonempty A] in
theorem Classic.bound (h : Classic V L r) (hx : proc V X) (hy : proc V Y) :
    |r Y - r X| ≤ dstop V L X Y := by
  obtain ⟨P,hP,he⟩ := h.future
  have hb := hP.le_dstop hx hy (d := fun i => if i then 1 else 0)
    (by intro i; split <;> norm_num)
  simpa only [expect,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    _root_.one_mul,zero_mul,add_zero,he X hx,he Y hy] using hb

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.Classic.implements
#print axioms QuantumLearning.Reset.Renewal.Classic.future
#print axioms QuantumLearning.Reset.Renewal.Classic.bound
