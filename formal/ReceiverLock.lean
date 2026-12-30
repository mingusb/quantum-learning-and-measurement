import ReceiverFixed
import ReceiverBest

/-!
# Applying the ceiling to every fixed-time estimator
-/

noncomputable section
namespace QuantumLearning.Receiver

def fits (fit : Point) (D : ℕ) : List Estimate → List (List Panel) → Bool
  | [],[] => true
  | e::es,gs::ls => e.good fit D gs && fits fit D es ls
  | _,_ => false

def invoice (es : List Estimate) := (es.map Estimate.amount).sum

variable {D : ℕ} {gs : List (List Panel)} {f : Direction → ℝ → ℝ} {s : ℝ}
  {fit : Point} {es : List Estimate}

theorem timed_bound {v : ℝ} (h : Timed v gs f s) (hv : v = D/100)
    (hg : fits fit D es gs = true) :
    Certified (invoice es) (f (residual fit)) s := by
  subst v
  induction h generalizing es with
  | done a => exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin h0 h1 _ _ l r =>
    exact (l hg).mix (r hg) (Nat.cast_nonneg _) h0 h1
  | read _ hset _ _ l r =>
    cases es with
    | nil => contradiction
    | cons e es =>
      rw [fits,Bool.and_eq_true] at hg
      have hh := Estimate.bound hset hg.1
      apply ((l hg.2).sign (r hg.2) (Nat.cast_nonneg _)).weaken
      simp only [invoice,List.map_cons,List.sum_cons,Nat.cast_add]
      linarith only [hh]

theorem fixed_ceiling {src : List Panel} {sizes : List ℕ}
    (hg : fits fit D es gs = true) (hf : gs.flatten = src) (hl : gs.map List.length = sizes) :
    Ceiling (TimedFixed (D/100) src sizes) fit (invoice es) := by
  subst src sizes
  intro f s h hc
  obtain ⟨_,a,hd,hu⟩ := timed_bound (recover_partition h) rfl hg
  have he : a = 1 := by simpa [residual] using hd.unique (hc (residual fit))
  rwa [he,one_pow] at hu

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.timed_bound
#print axioms QuantumLearning.Receiver.fixed_ceiling

