import StopBridgeRiskInf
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


namespace Arc
variable {u v s α k : ℝ}
open Polynomial
variable {P : Polynomial ℂ}
variable {i j : ℕ} {ρ : ℝ}
variable {B : Bool → Mat (Slots n D)}

theorem joint_exponent (hd : 2 ≤ Fintype.card D) (he : 1/2 < ε) (he' : ε < 1) (n : ℕ) :
    0 < Short.risk D n ε ∧ -log (Short.risk D n ε) ≤ 60 * rate ε * n := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have h0 : 0 < rate ε := by linarith [floor he he']
  apply ErrorRate.cap (M:=Short.misses D n ε) ⟨1,Short.one_possible n ε⟩ (by positivity)
  rintro η ⟨B,ht,hn,hc⟩ x hx hx0 _
  exact perfect ht (fun V hv => (hc V hv).trans hx) hn hd he he' hx0

theorem charged (ht : PathTest F N T) (hn : pathAcceptance F T 1 = 1)
    (hc : ∀ V, qualifies ε V → pathAcceptance F T V ≤ η)
    (hd : 2 ≤ Fintype.card D) (he : 1/2 < ε) (he' : ε < 1) (hp : η ∈ Set.Ioo (0:ℝ) 1) :
    log (1/η) ≤ 60 * rate ε * calls (F 1) N := by
  have hh := price ht hd (by linarith) he' hp (by rw [hn];exact hp.2.le) hc
  rw [hn,binary_perfect] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [scale_bound he he'])
    (calls_nonneg _ _))

theorem finite_path (h : FinitePath D ε η 1 k) (hd : 2 ≤ Fintype.card D)
    (he : 1/2 < ε) (he' : ε < 1) (hp : η ∈ Set.Ioo (0:ℝ) 1) :
    log (1/η) ≤ 60 * rate ε * k := by
  obtain ⟨Y,hY,F,N,T,ht,hn,hk,hc⟩ := h
  let _ := hY
  have hh := charged ht hn hc hd he he' hp
  exact hh.trans (mul_le_mul_of_nonneg_left hk (by linarith [floor he he']))

theorem path_exponent {M : Set ℝ} (hm : M.Nonempty)
    (h : ∀ η ∈ M, FinitePath D ε η 1 n)
    (hd : 2 ≤ Fintype.card D) (he : 1/2 < ε) (he' : ε < 1) :
    0 < sInf M ∧ -log (sInf M) ≤ 60 * rate ε * n := by
  have h0 : 0 < rate ε := by linarith [floor he he']
  apply ErrorRate.cap hm (by positivity)
  intro η hη x hx hx0 hx1
  obtain ⟨Y,hY,F,N,T,ht,hn,hk,hc⟩ := h η hη
  exact finite_path ⟨Y,hY,F,N,T,ht,hn,hk,fun V hv => (hc V hv).trans hx⟩ hd he he'
    ⟨hx0,hx1⟩

#print axioms joint_exponent
#print axioms charged
#print axioms finite_path
#print axioms path_exponent
end Arc
end Phase.Certification.Integrated
