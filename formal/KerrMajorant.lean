import KerrPrimitive

/-!
# Comparing two clocks by their local rates
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open MeasureTheory

variable {s : Set ℝ} {f g u : ℝ → ℝ}

theorem rate_comparison (d : Domain s) (c : ContinuousOn f s)
    (h : ∀ x ∈ s, HasDerivAt g (u x) x) (hlt : ∀ x ∈ s, f x ≤ u x) :
    MonotoneOn (fun x => g x - primitive f x) s := by
  have hd (x : ℝ) (hx : x ∈ s) :
      HasDerivAt (fun y => g y - primitive f y) (u x - f x) x :=
    (h x hx).sub (primitive_rate d c hx)
  apply monotoneOn_of_deriv_nonneg d.cv
  · exact continuousOn_of_forall_continuousAt fun _ hx => (hd _ hx).continuousAt
  · exact fun _ hx => (hd _ (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd _ (interior_subset hx)).deriv]
    exact sub_nonneg.mpr (hlt _ (interior_subset hx))

theorem slow_inverse (h : Regular s f) (hle : ∀ x ∈ s, 1 ≤ f x) :
    MonotoneOn (fun x => primitive f x - x) s := by
  have hd (x : ℝ) (hx : x ∈ s) :
      HasDerivAt (fun y => primitive f y - y) (f x - 1) x :=
    (primitive_rate h.toDomain h.cont hx).sub (hasDerivAt_id' x)
  apply monotoneOn_of_deriv_nonneg h.cv
  · exact continuousOn_of_forall_continuousAt fun _ hx => (hd _ hx).continuousAt
  · exact fun _ hx => (hd _ (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd _ (interior_subset hx)).deriv]
    exact sub_nonneg.mpr (hle _ (interior_subset hx))

theorem short_inverse {x : ℝ} (h : Regular s f) (hle : ∀ y ∈ s, 1 ≤ f y) (hx : x ∈ s) :
    solve s f x ∈ s ∧ primitive f (solve s f x) = x ∧
    |solve s f x| ≤ |x| ∧ HasDerivAt (solve s f) (f (solve s f x))⁻¹ x := by
  have hmono := slow_inverse h hle
  have h₀ := prim_zero f
  have h₁ : (solve s f x ∈ s ∧ primitive f (solve s f x) = x) ∧ |solve s f x| ≤ |x| := by
    rcases le_total 0 x with xp | xn
    · have a := hmono h.zero hx xp
      obtain ⟨r,p⟩ := solve_range h h.zero hx xp
        (show x ∈ Icc (primitive f 0) (primitive f x) from ⟨by linarith,by linarith⟩)
      exact ⟨p,by rw [abs_of_nonneg xp,abs_of_nonneg r.1]; exact r.2⟩
    · have a := hmono hx h.zero xn
      obtain ⟨r,p⟩ := solve_range h hx h.zero xn
        (show x ∈ Icc (primitive f x) (primitive f 0) from ⟨by linarith,by linarith⟩)
      exact ⟨p,by rw [abs_of_nonpos xn,abs_of_nonpos r.2]; exact neg_le_neg r.1⟩
  obtain ⟨⟨hm,he⟩,ha⟩ := h₁
  have hr := solve_rate h hm
  rw [he] at hr
  exact ⟨hm,he,ha,hr⟩

end QuantumLearning.Tidal.Flow

#print axioms QuantumLearning.Tidal.Flow.rate_comparison
#print axioms QuantumLearning.Tidal.Flow.slow_inverse
#print axioms QuantumLearning.Tidal.Flow.short_inverse

