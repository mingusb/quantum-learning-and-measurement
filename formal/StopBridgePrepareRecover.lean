import StopBridgePreparePolar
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
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

namespace Prepare
variable [DecidableEq I] {R₀ : I → Matrix (D × E) B ℂ}


omit [DecidableEq C] [DecidableEq I] in
theorem root_trace (M : I → Matrix C B ℂ) (P : Mat B) :
    (push (root M) P).trace = (pass M P).trace := by
  rw [push,trace_mul_cycle,root_gram,trace_pass]

theorem recovered (M : I → Matrix (D × E) B ℂ) {W : Matrix (D × E × (I ⊕ B)) B ℂ}
    (hw : W * root M = stack (pad M)) (J : Mat (D × D)) (P : Mat B) :
    pass (extract D E) (send J (push W (push (root M) P))) = send J (pass M P) := by
  rw [push_pair,hw,recover_stack,pass_pad]

theorem purify (M : I → Matrix (D × E) B ℂ) (hn : Nonempty (D × E)) :
    ∃ W : Matrix (D × E × (I ⊕ B)) B ℂ,
      Isometric W ∧ Complete (extract (I := I ⊕ B) D E) ∧
      ∀ (J : Mat (D × D)) (P : Mat B),
        pass (extract D E) (send J (push W (push (root M) P))) = send J (pass M P) := by
  obtain ⟨W,hw,h⟩ := polar M hn
  exact ⟨W,hw,complete,recovered M h⟩

omit [DecidableEq B] [DecidableEq C] [DecidableEq D] [Fintype D] [Fintype C] [DecidableEq I] in
theorem collect {M : I → Matrix C B ℂ} {G : Reply D C n} (hg : Form G)
    (P : Mat B) (K : Fin n → Mat (D × D)) :
    Reply.split M (fun _ => G) P K = G (pass M P) K := by
  simpa [Reply.split] using (resolved M P hg K zero_le_one).trans (one_smul _ _)

#print axioms purify
#print axioms collect
end Prepare
end Cuts
end Phase.Certification.Integrated
