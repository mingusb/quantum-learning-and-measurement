import StopBridgePhaseAverage
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
namespace Transcript

variable {X Y : Type} [Fintype X] [Fintype Y]
    {P Q : X → ℝ} {R S : Y → ℝ} {p q d η : ℝ}

structure Law (P : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ P x
  total : ∑ x, P x = 1

def Supported (P Q : X → ℝ) := ∀ x, 0 < P x → 0 < Q x

def summand (p q : ℝ) := p * log (p/q) - p + q

theorem Law.le_one (hp : Law P) (x : X) : P x ≤ 1 := by
  rw [← hp.total]
  exact single_le_sum (fun i _ => hp.pos i) (mem_univ x)

theorem Law.some (hp : Law P) : ∃ x, 0 < P x := by
  by_contra! hh
  have h : ∑ x, P x ≤ 0 := sum_nonpos fun x _ => hh x
  rw [hp.total] at h
  linarith

theorem supported_finite (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x) (hs : Supported P Q) :
    divergence P Q = ENNReal.ofReal (∑ x, summand (P x) (Q x)) := by
  simp only [divergence,summand,fun x => klTerm_finite (hp x) (hs x)]
  exact (ENNReal.ofReal_sum_of_nonneg fun x _ => klTerm_nonneg (hp x) (hq x) (hs x)).symm

theorem divergence_top {x : X} (hp : 0 < P x) (hq : Q x = 0) : divergence P Q = ⊤ := by
  apply top_unique
  have hh := single_le_sum (f:=fun i => klTerm (P i) (Q i))
    (fun _ _ => bot_le) (mem_univ x)
  rw [hq,klTerm_singular hp] at hh
  exact hh

omit [Fintype X] in
theorem support_failure (hq : ∀ x, 0 ≤ Q x) (hs : ¬ Supported P Q) :
    ∃ x, 0 < P x ∧ Q x = 0 := by
  unfold Supported at hs
  push Not at hs
  obtain ⟨x,hx,hx'⟩ := hs
  exact ⟨x,hx,le_antisymm hx' (hq x)⟩

theorem divergence_infinite (hq : ∀ x, 0 ≤ Q x) (hs : ¬ Supported P Q) :
    divergence P Q = ⊤ := by
  obtain ⟨x,hx,hx'⟩ := support_failure hq hs
  exact divergence_top hx hx'

theorem Law.nonnegative (hp : Law P) (hq : Law Q) (hs : Supported P Q) :
    0 ≤ ∑ x, P x * log (P x/Q x) :=
  divergence_nonneg hp.pos hq.pos hp.total hq.total hs

theorem Law.finite (hp : Law P) (hq : Law Q) (hs : Supported P Q) :
    divergence P Q = ENNReal.ofReal (∑ x, P x * log (P x/Q x)) :=
  divergence_eq hp.pos hq.pos hp.total hq.total hs

#print axioms supported_finite
#print axioms divergence_infinite
#print axioms Law.finite
end Transcript
end Phase.Certification.Integrated
