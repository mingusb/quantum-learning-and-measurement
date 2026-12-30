import ResetBridgeFitScale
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

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {p j : ℕ} {u : ℝ}


lemma affordable (hn : 0 < N) (hξ : 0 < ξ) (hb : 0 < b)
    (hs : (b:ℝ) * scale p N ξ ≤ h^2) :
    134217728 * b * price p h ξ ≤ N := by
  by_cases hp : 0 < p
  · have h₁ : 0 < h^2 :=
      lt_of_lt_of_le (mul_pos (by positivity) (scale_pos hp hn hξ)) hs
    have h₂ : 0 < h^2*ξ := by positivity
    unfold scale at hs
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hs
    rw [price,← mul_div_assoc,div_le_iff₀ h₂]
    linarith only [hs]
  have hp' : p = 0 := by omega
  simp [price,hp']

lemma total_affordable (hn : 0 < N) (hξ : 0 < ξ) (hb : 0 < b)
    (hj : scale p N ξ ≤ stepSize j^2) (he : (b:ℝ) * scale p N ξ ≤ η^2) :
    totalPrice p j b η ξ ≤ N := by
  have h₁ := affordable hn hξ (b:=1) (p:=p) (h:=stepSize j)
    (by norm_num) (by simpa using hj)
  have h₂ := affordable hn hξ hb he
  rw [Nat.cast_one] at h₁
  unfold totalPrice
  linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) N]

theorem scale_proxy (hv : traceless V) (hx : proc V X) (hz : proc V Z)
    (hc : certified V b h η X Z) (hb : 0 < b)
    (hh : h^2 ≤ 4*u) (he : η^2 = b*u) :
    proxySq V X Z b ≤ 80*u := by
  refine (hc.bound hv hx hz).trans (max_le (by linarith) ?_)
  rw [he,div_le_iff₀ (by positivity)]
  have hnn : 0 ≤ u := by linarith [sq_nonneg h]
  linarith only [mul_nonneg (Nat.cast_nonneg b) hnn]

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.total_affordable
#print axioms QuantumLearning.Reset.Reuse.Fit.scale_proxy
