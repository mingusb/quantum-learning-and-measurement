import ResetBridgeRenewCosts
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
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

omit [Nonempty A] in
theorem flag_cost (hn : N ∈ classicalStopCosts V L R ε ξ)
    (h : Flag V X Z) (hl : Schedules m L) (he : 0 < ε) (hs : ε ≤ 1/32) (hξ : ξ ≤ 1/2) :
    (1-2*ξ)^2 * m ≤ 2048 * N * ε^2 := by
  obtain ⟨l,hh⟩ := hl.nonempty
  rw [← hl.total _ hh]
  exact Records.first_price (preset_subset hn) h hh he hs hξ

omit [Nonempty A] in
theorem phase_cost (hn : N ∈ classicalStopCosts V L R ε ξ)
    (h : Rotor V M) (hl : Schedules m L) (he : 0 < ε) (hs : ε ≤ 1/40) (hξ : ξ ≤ 1/2) :
    (1-2*ξ)^2 * F m L ≤ 1600 * N * R * ε^2 := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst m
    rw [F_zero,mul_zero]
    positivity
  obtain ⟨a,b,r,hab,hr,hg⟩ := separated h hl hm he hs
  obtain ⟨H,hH,ht⟩ := event_test hn (h.physical _) (h.physical _) hr hg hξ
  have hd := ht.trans (hH.phase h.toHarmonic a b)
  have hf : 0 < F m L := zero_lt_one.trans_le (F_one hl hm)
  rw [hab,div_pow,Real.sq_sqrt hf.le,← mul_div_assoc] at hd
  exact ((le_div_iff₀ hf).mp hd).trans_eq (by ring)

omit [Nonempty A] in
theorem required (hn : N ∈ classicalStopCosts V L R ε ξ)
    (h : Rotor V M) (hl : Schedules m L) (hr : 0 < R)
    (he : 0 < ε) (hs : ε ≤ 1/40) (hξ : ξ ≤ 1/2) :
    (1-2*ξ)^2 * price m R L ≤ 3648 * N * ε^2 := by
  have h₁ := flag_cost hn h.flag hl he (by linarith) hξ
  have h₂ := phase_cost hn h hl he hs hξ
  have h₃ : (1-2*ξ)^2 * (F m L / R) ≤ 1600 * N * ε^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (R:ℝ))]
    linarith only [h₂]
  rw [price,_root_.mul_add]
  linarith only [h₁,h₃]

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.flag_cost
#print axioms QuantumLearning.Reset.Renewal.phase_cost
#print axioms QuantumLearning.Reset.Renewal.required
