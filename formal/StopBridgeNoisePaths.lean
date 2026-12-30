import StopBridgeNoiseMean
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

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

variable {Q : Mat (D × D) → Y → ℝ}

structure Process (F : Mat D → Y → ℂ) (N : Y → ℕ) (Q : Mat (D × D) → Y → ℝ)
    (T : Y → ℝ) : Prop where
  words : Expansion F N
  normalized : ∀ C, Channel C → Law (Q C)
  pure : ∀ V, Vᴴ * V = 1 → Q (choiOp V) = squareLaw (F V)
  minor : ∀ C, Channel C → ∀ V, choiOp V ≤ C → ∀ y, ‖F V y‖^2 ≤ Q C y
  read : ∀ y, T y ∈ Set.Icc (0:ℝ) 1

def Promise (Q : Mat (D × D) → Y → ℝ) (T : Y → ℝ) (ε η : ℝ) :=
  ∀ C, Channel C → ε ≤ echoHalfDiamond C (choiOp 1) → accept (Q C) T ≤ η

namespace Process

variable (h : Process F N Q T)
include h

theorem test : PathTest F N T := by
  refine ⟨h.words.path ?_,h.read⟩
  intro V hv
  have hp := h.normalized _ (unitary_channel V hv)
  rw [h.pure V hv] at hp
  exact hp.total

theorem uses (hc : Promise Q T ε η) (V : Mat D) (hv : qualifies ε V) :
    pathAcceptance F T V ≤ η := by
  have hp := hc _ (unitary_channel _ hv.1) hv.2
  rwa [h.pure V hv.1] at hp

theorem charged (hc : Promise Q T ε η) (hw : Witness E) (he : ε ≤ 1)
    (hr : η ∈ Set.Ioo (0:ℝ) 1) (ha : η ≤ pathAcceptance F T 1) :
    binary (pathAcceptance F T 1) η ≤ log 9 * calls (F 1) N := by
  apply mean (E:=E) h.words h.test.target
  intro z hz
  obtain ⟨C,hC,hd,hm⟩ := hw.minor hz
  exact ⟨Q C,h.normalized C hC,h.minor C hC _ hm,
    decision_lower h.test.target (h.normalized C hC) h.read hr (hc C hC (he.trans hd)) ha⟩

theorem price (hc : Promise Q T ε η) (hw : Available D)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : η ∈ Set.Ioo (0:ℝ) 1) (ha : η ≤ pathAcceptance F T 1) :
    (Fintype.card D:ℝ)/ε * binary (pathAcceptance F T 1) η ≤ 12*π * calls (F 1) N := by
  by_cases hh : ε ≤ 1/2 ∨ 3 ≤ Fintype.card D
  · have h1 := h.test.price ⟨hd,he,he',hh⟩ hr ha (h.uses hc)
    field_simp at h1 ⊢
    linarith
  push Not at hh
  have h2 : Fintype.card D = 2 := by omega
  obtain ⟨E,hE⟩ := hw h2
  refine (mul_le_mul_of_nonneg_left (h.charged hc hE he' hr ha) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (multiplier h2 hh.1) (calls_nonneg _ _)

#print axioms test
#print axioms charged
#print axioms price
end Process
end Noise
end Phase.Certification.Integrated
