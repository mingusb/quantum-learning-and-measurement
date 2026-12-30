import StopBridgeAdaptiveRisk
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
variable {A' : Mat (D × D) → Prop} {p : ℝ}

def AtHorizon (A : Mat (D × D) → Prop) (cap : ℕ) (S η : ℝ) (T : Horizon) :=
  ∀ M, ∃ (Y : Type) (_ : Fintype Y) (L : Run D Y) (U : Y → ℝ),
    Adaptive D cap S L ∧ (∀ y, U y ∈ Set.Icc (0:ℝ) 1) ∧
      accept L.target U = T.accepted M ∧ L.cost ≤ T.consumed M ∧
      Responds L U A η ∧ ∀ y, L.length y ≤ M

namespace AtHorizon
variable {H : Horizon} (h : AtHorizon A' cap S η H)
include h

theorem paths (hi : IncludesLines A' ε) : PathLimit D ε η H := by
  intro M
  obtain ⟨Y,hY,L,U,hl,ht,ha,hc,hr,_⟩ := h M
  exact hl.finite_path hi ht ha hr hc

theorem finite (hs : Standard A' ε) (hr : reliable H.approval η)
    (M : ℕ) (hm : η ≤ H.accepted M) :
    Resources.cost (dim D) S ε * binary (H.accepted M) η ≤
      Resources.constant * H.consumed M := by
  obtain ⟨Y,hY,L,U,hl,ht,ha,hc,hu,_⟩ := h M
  rw [← ha] at hm ⊢
  exact (hl.price hs ht hr.interior hm hu).trans
    (mul_le_mul_of_nonneg_left hc Resources.constant_pos.le)

theorem entropy (hs : Standard A' ε) (hr : reliable H.approval η) :
    ENNReal.ofReal (Resources.cost (dim D) S ε * binary H.approval η) ≤
      ENNReal.ofReal Resources.constant * H.expected :=
  H.entropy_limit hr Resources.constant_pos.le (h.finite hs hr)

theorem confidence (hs : Standard A' ε) (hr : reliable H.approval η) (ht : H.finite) :
    Resources.cost (dim D) S ε * log (1/η) ≤ 6 * Resources.constant * H.mean := by
  have hd : 0 < dim D := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hs.size)
  exact H.log_real hr Resources.constant_pos.le
    (Resources.cost_pos _ hd hs.range S).le ht (h.finite hs hr)

theorem perfect (hs : Standard A' ε) (hr : η ∈ Set.Ioo (0:ℝ) 1)
    (ha : H.approval = 1) (ht : H.finite) :
    Resources.cost (dim D) S ε * log (1/η) ≤ Resources.constant * H.mean := by
  have h0 : reliable H.approval η := Or.inl ⟨ha,hr.1,hr.2⟩
  have hh := H.entropy_real h0 Resources.constant_pos.le ht (h.finite hs h0)
  rwa [ha,binary_perfect] at hh

theorem special (hi : IncludesLines A' ε) (hd : 2 ≤ Fintype.card D)
    (he : 1/2 < ε) (he' : ε ≤ 1) (hr : Arc.errors H.approval η) (ht : H.finite) :
    Arc.cost ε η ≤ 363 * H.mean :=
  Arc.expected (h.paths hi) hd he he' hr ht

#print axioms paths
#print axioms entropy
#print axioms confidence
#print axioms perfect
#print axioms special
end AtHorizon
end Cuts
end Phase.Certification.Integrated
