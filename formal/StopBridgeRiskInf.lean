import StopBridgeArcSpecial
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


namespace ErrorRate
variable {L : ℝ} {M : Set ℝ}

theorem exponential (hl : 0 ≤ L) (hc : ∀ x : ℝ, η ≤ x → 0 < x → x < 1 →
    log (1/x) ≤ L) : exp (-L) ≤ η := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt h (exp_pos _))
  have hx0 : 0 < x := (le_max_right η 0).trans_lt hx
  have hx1 := hx'.trans_le (exp_le_one_iff.mpr (neg_nonpos.mpr hl))
  have h1 := hc x ((le_max_left _ _).trans hx.le) hx0 hx1
  have h2 := log_lt_log hx0 hx'
  rw [log_exp] at h2
  rw [one_div,log_inv] at h1
  linarith

theorem risk (hm : M.Nonempty) (hl : 0 ≤ L)
    (hc : ∀ η ∈ M, ∀ x : ℝ, η ≤ x → 0 < x → x < 1 → log (1/x) ≤ L) :
    exp (-L) ≤ sInf M ∧ -log (sInf M) ≤ L := by
  have hh : exp (-L) ≤ sInf M := le_csInf hm fun η h => exponential hl (hc η h)
  have h := log_le_log (exp_pos _) hh
  rw [log_exp] at h
  exact ⟨hh,by linarith⟩

theorem cap (hm : M.Nonempty) (hl : 0 ≤ L)
    (hc : ∀ η ∈ M, ∀ x : ℝ, η ≤ x → 0 < x → x < 1 → log (1/x) ≤ L) :
    0 < sInf M ∧ -log (sInf M) ≤ L := by
  obtain ⟨h1,h2⟩ := risk hm hl hc
  exact ⟨(exp_pos _).trans_le h1,h2⟩

theorem cap_or_empty (hl : 0 ≤ L)
    (hc : ∀ η ∈ M, ∀ x : ℝ, η ≤ x → 0 < x → x < 1 → log (1/x) ≤ L) :
    M = ∅ ∨ 0 < sInf M ∧ -log (sInf M) ≤ L := by
  rcases M.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr (cap h hl hc)

#print axioms exponential
#print axioms risk
#print axioms cap
end ErrorRate
end Phase.Certification.Integrated
