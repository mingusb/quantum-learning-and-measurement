import ResetBridgeObstructSeparation
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]

variable {P₀ : Eval n (Model V)}

omit [Nonempty n] in
theorem ClassicalFit.first (hs : ClassicalFit V L ε ξ P₀)
    (hp : Strategy V R (Model V) N P₀) (h : Flag V A B) (hl : l ∈ L)
    (he : 0 < ε) (he' : ε ≤ 1/32) (hξ : ξ ≤ 1/2) :
    (1-2*ξ)^2 * l.sum ≤ 2048 * N * ε^2 := by
  by_cases hm : 0 < l.sum
  · have hm' : (1:ℝ) ≤ l.sum := by exact_mod_cast hm
    have hu : 8*ε ∈ Set.Icc (0:ℝ) (1/4) := ⟨by linarith,by linarith⟩
    have ha := rate_zero hm'
    have hb := rate_mem hm' hu
    obtain ⟨d,hd,ht⟩ := classical_test hp hs (h.low.blend h.high ha.1.le ha.2.le)
      (h.low.blend h.high hb.1.le hb.2.le) (h.separate hl hm hu (by linarith)) hξ
    exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg l.sum)).trans
      ((hp.rate_advantage h.low h.high hm' hu hd).trans_eq (by ring))
  rw [Nat.eq_zero_of_not_pos hm,Nat.cast_zero,mul_zero]
  positivity

omit [Nonempty n] in
theorem ClassicalFit.second (hs : ClassicalFit V L ε ξ P₀)
    (hp : Strategy V R (Model V) N P₀) (h : Rotor V F) (hl : l ∈ L)
    (he : 0 < ε) (he' : ε ≤ 1/512) (hξ : ξ ≤ 1/2) :
    (1-2*ξ)^2 * squares l ≤ 1024 * N * R * ε^2 := by
  rcases (squares_nonneg l).eq_or_lt with hz | hz
  · rw [← hz,mul_zero]
    positivity
  obtain ⟨ht,hg⟩ := small_angle hz he he'
  obtain ⟨d,hd,hu⟩ := classical_test hp hs (h.physical _) (h.physical _)
    (h.separate hl ht hg) hξ
  have h1 := hu.trans (hp.phase_advantage h.toHarmonic 0 _ hd)
  rw [sub_zero,div_pow, Real.sq_sqrt hz.le, ← mul_div_assoc] at h1
  exact ((le_div_iff₀ hz).mp h1).trans_eq (by ring)

omit [Nonempty n] in
theorem ClassicalFit.required (hs : ClassicalFit V L ε ξ P₀)
    (hp : Strategy V R (Model V) N P₀) (ha : Flag V A B) (hf : Rotor V F) (hl : l ∈ L)
    (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/512) (hξ : ξ ≤ 1/2) :
    (1-2*ξ)^2 * weight R l ≤ 4096 * N * ε^2 := by
  have h1 := hs.first hp ha hl he (by linarith) hξ
  have h2 := hs.second hp hf hl he he' hξ
  have hb : (1-2*ξ)^2 * (squares l / R) ≤ 2048 * N * ε^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (R:ℝ))]
    linarith only [h2,show 0 ≤ (N:ℝ) * R * ε^2 by positivity]
  refine (mul_le_mul_of_nonneg_left (two_costs R l).2 (sq_nonneg _)).trans ?_
  change (1-2*ξ)^2 * (2 * max (l.sum:ℝ) (squares l / R)) ≤ _
  rcases le_total (l.sum:ℝ) (squares l / R) with hm | hm
  · rw [max_eq_right hm]
    linarith only [hb]
  · rw [max_eq_left hm]
    linarith only [h1]

omit [Nonempty n] in
theorem ClassicalFit.fixed (hs : ClassicalFit V (capped m k) ε ξ P₀)
    (hp : Strategy V R (Model V) N P₀) (ha : Flag V A B) (hf : Rotor V F)
    (hk : 0 < k) (hm : k ≤ m) (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/512) (hξ : ξ ≤ 1/2) :
    (1-2*ξ)^2 * (m * max 1 ((k:ℝ)/R)) ≤ 8192 * N * ε^2 := by
  obtain ⟨l,hl,hw⟩ := fixed_lower R hk hm
  have hu := hs.required hp ha hf hl hr he he' hξ
  linarith only [hu,mul_le_mul_of_nonneg_left hw (sq_nonneg (1-2*ξ))]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.ClassicalFit.first
#print axioms QuantumLearning.Reset.Reuse.Compete.ClassicalFit.second
#print axioms QuantumLearning.Reset.Reuse.Compete.ClassicalFit.required
#print axioms QuantumLearning.Reset.Reuse.Compete.ClassicalFit.fixed
