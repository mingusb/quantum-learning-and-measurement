import StopBridgeCutsFlow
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

structure Valid (F : Flow D B Y) : Prop where
  pure : ∀ (V : Mat D) (a : Col B), F.output (choiOp V) (project a) = squareLaw (F.run V a)
  trace : ∀ J, Channel J → ∀ P, ∑ y, F.output J P y = P.trace.re
  order : ∀ J K : Mat (D × D), J.PosSemidef → J ≤ K → ∀ P Q : Mat B,
    P.PosSemidef → P ≤ Q → ∀ y, F.output J P y ≤ F.output K Q y

namespace Valid

variable (h : Valid F)
include h

omit [DecidableEq B] in
theorem minor {J : Mat (D × D)} {V : Mat D} (hv : choiOp V ≤ J) (a : Col B) (y : Y) :
    ‖F.run V a y‖^2 ≤ F.output J (project a) y := by
  change squareLaw (F.run V a) y ≤ _
  rw [← h.pure]
  exact h.order _ _ (posSemidef_vecMulVec_self_star _) hv _ _ (Finite.outer_pos a) le_rfl _

omit [DecidableEq B] in
theorem nonnegative {J : Mat (D × D)} (hj : J.PosSemidef) {P : Mat B} (hp : P.PosSemidef)
    (y : Y) : 0 ≤ F.output J P y := by
  have h0 : choiOp (0:Mat D) ≤ J := by
    rw [show choiOp (0:Mat D) = 0 by ext;simp [choiOp,choiKet,vecMulVec_apply]]
    exact hj.nonneg
  have h1 : project (0:Col B) ≤ P := by simpa [project] using hp.nonneg
  have hh := h.order (choiOp 0) _ (posSemidef_vecMulVec_self_star _) h0 _ _ (Finite.outer_pos _) h1 y
  rw [h.pure] at hh
  exact (sq_nonneg _).trans hh

omit [DecidableEq B] in
theorem unitary_sum {V : Mat D} (hv : Vᴴ * V = 1) (a : Col B) :
    ∑ y, ‖F.run V a y‖^2 = weight a := by
  have hh := h.trace _ (unitary_channel V hv) (project a)
  rw [h.pure,Finite.outer_trace,Complex.ofReal_re] at hh
  exact hh

omit [DecidableEq B] in
theorem law {J : Mat (D × D)} (hj : Channel J) {a : Col B} (ha : weight a = 1) :
    Transcript.Law (F.output J (project a)) := by
  refine ⟨h.nonnegative hj.1 (Finite.outer_pos _),?_⟩
  rw [h.trace _ hj,Finite.outer_trace,Complex.ofReal_re,ha]

#print axioms minor
#print axioms nonnegative
#print axioms unitary_sum
#print axioms law
end Valid
end Flow
end Cuts
end Phase.Certification.Integrated
