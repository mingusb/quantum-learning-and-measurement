import LearnBridgeSlots

/-!
# Existence of a single finite setting with uniform error
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

def Ready (l r : ℝ) (ws : List Slot) :=
  l ≤ r ∧ (∀ w ∈ ws, l ≤ w.left ∧ w.right ≤ r) ∧
    ws.Pairwise (fun u v => u.right ≤ v.left)

theorem Ready.tail {w : Slot} {ws : List Slot} (h : Ready l r (w::ws)) :
    Ready w.right r ws := by
  obtain ⟨_,hh,hp⟩ := h
  obtain ⟨he,hs⟩ := List.pairwise_cons.mp hp
  exact ⟨(hh w (by simp)).2, fun v hv => ⟨he v hv, (hh v (List.mem_cons_of_mem _ hv)).2⟩, hs⟩

theorem realize (ha : 0 ≤ a) (hx : |x| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {ws : List Slot} (h : Ready l r ws) :
    ∃ L : Lab l r, Fits a x L ws δ := by
  induction ws generalizing l δ with
  | nil => exact ⟨_, Fits.finish h.1 hδ.le⟩
  | cons w ws ih =>
    have ht := (h.2.1 w (by simp)).1
    have hhalf := half_pos hδ
    obtain ⟨p,hp⟩ := synthesize ha 0 quiet_envelope ht hhalf
    obtain ⟨q,hq⟩ := synthesize ha w.axis (envelope_modulate hx w.legal)
      w.ordered (half_pos hhalf)
    obtain ⟨v,hv⟩ := synthesize ha w.axis
      (envelope_modulate (x := -x) (by rwa [abs_neg]) w.legal) w.ordered (half_pos hhalf)
    obtain ⟨L,hL⟩ := ih (half_pos hhalf) h.tail
    refine ⟨Lab.skip p (Lab.mark w.side q v L), ?_⟩
    have hg := Fits.skip hp (Fits.mark (w := w) hq hv hL)
    rwa [add_halves, add_halves] at hg

theorem Fits.bit_close {L : Lab l r} {ws : List Slot} {δ : ℝ} (h : Fits a x L ws δ)
    (hx : |x| ≤ 1) (M : Bath E a) (imag : Bool) :
    |L.bit imag M - coin imag (expect M.e (ideal M x ws))| ≤ δ/2 := by
  rw [Lab.bit, coin, coin, ← sub_div, add_sub_add_left_eq_sub, ← map_sub,
    ← map_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  exact (abs_report _ _).trans ((expect_bound M.unit _).trans (h.bound hx M))

#print axioms realize
#print axioms Fits.bit_close

end QuantumLearning.Control.Spin
