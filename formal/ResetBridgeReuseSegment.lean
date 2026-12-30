import ResetBridgeReuseDecision

/-!
# Uniform segment comparison for every downstream experiment
-/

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

open scoped Kronecker
open Precision

variable {α ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype Ω]
  {L : Set (List ℕ)} {l : List ℕ} {P : Ω → Mat n → ℝ}

variable {d : Ω → ℝ}


theorem Downstream.segment (h : Downstream V L P) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) {S : ℝ} (hS : 0 ≤ S)
    (hl : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ l ∈ L, Declared.cost (localInfo V X Y t) l ≤ S / tau t)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) :
    |expect P d Y - expect P d X| ≤ √S := by
  let f := fun y => 2*d y - 1
  have hf : ∀ y, |f y| ≤ 1 := fun y =>
    abs_le.mpr ⟨by unfold f;linarith only [(hd y).1],by unfold f;linarith only [(hd y).2]⟩
  have hu (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      ∃ a, HasDerivAt (fun s => expect P f (blend X Y s)) a t ∧
        |a| ≤ √S / √(2 * min t (1-t)) + 2*0 := by
    rw [mul_zero,add_zero,← Real.sqrt_div hS]
    exact h.derivative hv hx hy ht (hl t ht) hf
  have hh := full_segment (h.continuous_mean X Y f) hu
  have e₁ : blend X Y 1 = Y := by simp [blend]
  have e₀ : blend X Y 0 = X := by simp [blend]
  rw [e₁,e₀,h.sign hy d,h.sign hx d,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),add_zero] at hh
  exact hh

omit [Nonempty n] in
theorem Downstream.trivial (h : Downstream V L P) (hx : proc V X) (hy : proc V Y)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) : |expect P d Y - expect P d X| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := h.prob hx hd
  obtain ⟨h₃,h₄⟩ := h.prob hy hd
  exact abs_le.mpr ⟨by linarith only [h₂,h₃],by linarith only [h₁,h₄]⟩

theorem Downstream.comparison (h : Downstream V L P) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) (hb : 0 < b) (hw : 0 ≤ w) (hl : Paths b L w)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) :
    |expect P d Y - expect P d X| ≤ min 1 (√(10*w)*proxy V X Y b) := by
  refine le_min (h.trivial hx hy hd) ?_
  have hh := h.segment hv hx hy (S:=10*w*proxy V X Y b^2) (by positivity)
    (fun _ ht _ hs => hl.local_bound hv hx hy ht hb hs) hd
  rwa [Real.sqrt_mul (by positivity : 0 ≤ 10*w),Real.sqrt_sq (proxy_nonneg V X Y b)] at hh

end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Downstream.segment
#print axioms QuantumLearning.Reset.Reuse.Downstream.comparison
