import ResetBridgeConditional
import StopBridgeMixture

/-!
# Preset lists of independent block experiments
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


inductive Run (B : ℕ → Procedures E) :
    List ℕ → ∀ {Ω : Type} [Fintype Ω], (Ω → E → ℝ) → Prop
  | empty : Run B [] (fun _ : Unit => fun _ => 1)
  | cons {m : ℕ} {l : List ℕ} {ι Ω : Type} [Fintype ι] [Fintype Ω]
      {Q : ι → E → ℝ} {P : Ω → E → ℝ} (hq : B m ι Q) (hp : Run B l P) :
      Run B (m::l) (StopBridge.independent Q P)

def tests (V : Submodule ℝ (Mat n)) (f : E → Mat n) (m : ℕ) : Procedures E :=
  fun Ω _ P => ∃ H : Ω → Mat (Fin m → n), (∀ i, (H i).PosSemidef) ∧
    normalized V (∑ i, H i) ∧ P = outcomes H f

def preset (B : ℕ → Procedures E) (L : Set (List ℕ)) : Procedures E :=
  fun _ _ P => ∃ l ∈ L, Run B l P

variable {B C : ℕ → Procedures E} {Q : ι → E → ℝ}

theorem independent_info (hq : Law Q) (hp : Law P) (v : E) :
    earned (StopBridge.independent Q P) v = earned Q v + earned P v := by
  rw [earned,StopBridge.independent,hq.info_chain (fun _ => hp),← Finset.sum_mul,hq.total,one_mul]
  rfl

lemma empty_law : Law (fun _ : Unit => fun _ : E => (1:ℝ)) := by
  exact ⟨fun _ => ⟨fun _ _ => zero_le_one,fun _ => differentiableAt_const _⟩,by simp⟩

lemma empty_earned (v : E) : earned (fun _ : Unit => fun _ : E => 1) v = 0 := by
  simp [earned,StopFilter.information,StopFilter.contribution,observe,StopBridge.line]
  exact (hasDerivAt_const (0:ℝ) (1:ℝ)).deriv

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Run.transfer (h : Run B l P)
    (hb : ∀ (m : ℕ) (_ : m ∈ l) {ι : Type} [Fintype ι] {Q : ι → E → ℝ}, B m ι Q → C m ι Q) :
    Run C l P := by
  induction h with
  | empty => exact .empty
  | cons hq _ ih =>
    exact .cons (hb _ List.mem_cons_self hq)
      (ih fun m hm => hb m (List.mem_cons_of_mem _ hm))

theorem Run.law (h : Run B l P)
    (hb : ∀ (m : ℕ) {ι : Type} [Fintype ι] {Q : ι → E → ℝ}, B m ι Q → Law Q) :
    Law P := by
  induction h with
  | empty => exact empty_law
  | cons hq _ ih => exact (hb _ hq).independent ih

omit [Nonempty n] in
theorem Surface.test (h : Surface V f A) (hp : tests V f M Ω P) : Law P := by
  obtain ⟨_,hh,ht,rfl⟩ := hp
  exact h.outcome_law hh ht

omit [Nonempty n] in
theorem Surface.fixed (h : Surface V f A) (hp : Run (tests V f) l P) : Law P :=
  hp.law (fun _ => h.test)

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.Run.transfer
#print axioms QuantumLearning.Reset.Precision.independent_info
#print axioms QuantumLearning.Reset.Precision.Surface.fixed
