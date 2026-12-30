import WordSelectionCap

/-!
# One call on additive prices resolves the information threshold
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordFamily WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}
    (ht : t ∈ Set.Ioo l u) (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (hV : ∀ i, f t i = V i * (V i)ᴴ)
    (hU : ∀ i, Base (S i) (f t i) (D i) (V i) (U i))
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    {M : ℝ}

variable [Fintype Ω] [DecidableEq ι] (O : Scheduler slots α)

def testScale (S : Stream.Spaces n) (V U : ∀ i, Mat (n i)) : Query Ω :=
  fun q =>
    if 0 < q then
      let a := prices S V U (Real.sqrt q)
      let w := O.pick a
      if 31/20 < ∑ i ∈ slots w, a i then some w else none
    else none

include hv ht hp hf hV hU hr in
theorem price_answer : Answers (α^2 * optimum slots S f t / (499/50))
    (fun w => WordFamily.score S (f t) D (slots w)) (testScale O S V U) := by
  intro q hq
  have hr' := Real.sqrt_pos.mpr hq
  have he := Real.sq_sqrt hq.le
  simp only [testScale, ite_eq_left hq]
  by_cases h : 31/20 < ∑ i ∈ slots (O.pick (prices S V U (Real.sqrt q))), prices S V U (Real.sqrt q) i
  · rw [ite_eq_left h]
    by_contra! hh
    exact (not_le.mpr h) (low_price hv (hp t ht) hV hU hr _ hr' (hh.le.trans_eq he.symm))
  · rw [ite_eq_right h]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 499/50),mul_comm q]
    by_cases ha : α = 0
    · rw [ha,zero_pow (by decide : 2 ≠ 0),zero_mul]
      positivity
    have hs : 0 < α^2 := sq_pos_of_ne_zero ha
    rw [mul_comm, ← le_div_iff₀ hs]
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨A,inst,H,hH,rfl⟩
    rw [le_div_iff₀ hs,mul_comm,hH.information_eq (hp t ht) hf,← he]
    exact cap hv (hp t ht) hV hU hr hH O.range hr' fun w =>
      (O.works _ (prices_nonneg hv (hp t ht) hV hU hr') w).trans (le_of_not_gt h)

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.price_answer

