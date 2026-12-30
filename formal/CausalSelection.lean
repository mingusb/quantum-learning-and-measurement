import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A late choice can select an early classical record. This does not
change the unconditional record in a causal experiment. -/

noncomputable section
open Real Filter Topology
namespace QuantumLearning.Selection

variable {A X : Type*} [Fintype A]

structure Law (p : A → ℝ) : Prop where
  nn : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

omit [Fintype A] in
/-- The earlier law μ is common to all freely chosen later settings x.
An early outcome a may affect every later probability. -/
theorem causal_marginal {B : Type*} [Fintype B] (μ : A → ℝ) (k : X → A → B → ℝ)
    (h : ∀ x a, Law (k x a)) (a : A) (x : X) :
    ∑ b, μ a * k x a b = μ a := by
  rw [←Finset.mul_sum,(h x a).total,mul_one]

def Selectable (q : X → A → ℝ) (s : X → ℝ) : Prop :=
  ∃ (μ : A → ℝ) (k : X → A → ℝ), Law μ ∧
    (∀ x a, 0 ≤ k x a ∧ k x a ≤ 1) ∧ (∀ x a, μ a * k x a = s x * q x a)

variable [Fintype X] [Nonempty X]

def need (q : X → A → ℝ) (s : X → ℝ) (a : A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x => s x * q x a

omit [Fintype A] in
lemma need_le {q : X → A → ℝ} {s : X → ℝ} {a : A} {b : ℝ}
    (h : ∀ x, s x * q x a ≤ b) : need q s a ≤ b :=
  Finset.sup'_le _ _ (fun x _ => h x)

omit [Fintype A] in
lemma le_need (q : X → A → ℝ) (s : X → ℝ) (a : A) (x : X) :
    s x * q x a ≤ need q s a :=
  Finset.le_sup' (fun i => s i * q i a) (Finset.mem_univ x)

/-- Optimal selection with arbitrary retention rates and any finite family
of candidate earlier laws. No interaction bound is imposed here. -/
theorem selectable_iff {q : X → A → ℝ} {s : X → ℝ} (hq : ∀ x, Law (q x))
    (hs : ∀ x, 0 ≤ s x) : Selectable q s ↔ ∑ a, need q s a ≤ 1 := by
  constructor
  · rintro ⟨μ,k,hμ,hk,he⟩
    refine le_trans (Finset.sum_le_sum ?_) hμ.total.le
    intro a _
    refine need_le (fun x => ?_)
    rw [← he]
    exact mul_le_of_le_one_right (hμ.nn a) (hk x a).2
  · intro h
    obtain ⟨y⟩ := ‹Nonempty X›
    let μ a := need q s a + (1 - ∑ b, need q s b) * q y a
    have hd (a : A) (x : X) : s x * q x a ≤ μ a := (le_need _ _ _ _).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) ((hq y).nn a)))
    have hm : Law μ := by
      refine ⟨fun a => (mul_nonneg (hs y) ((hq y).nn a)).trans (hd a y),?_⟩
      unfold μ
      rw [Finset.sum_add_distrib,← Finset.mul_sum,(hq y).total]
      ring
    refine ⟨μ,fun x a => s x * q x a / μ a,hm,?_,?_⟩
    · intro x a
      refine ⟨div_nonneg (mul_nonneg (hs x) ((hq x).nn a)) (hm.nn a),?_⟩
      rcases (hm.nn a).eq_or_lt with h0|hp
      · simp [← h0]
      exact (div_le_one hp).mpr (hd a x)
    · intro x a
      rcases (hm.nn a).eq_or_lt with h0|hp
      · have hz := (hd a x).trans h0.ge
        rw [←h0,zero_mul]
        exact le_antisymm (mul_nonneg (hs x) ((hq x).nn a)) hz
      exact mul_div_cancel₀ _ hp.ne'

def tv (p q : A → ℝ) : ℝ := (∑ a, |p a - q a|)/2

def pair (p q : A → ℝ) (x : Bool) := if x then q else p

omit [Fintype A] in
lemma pair_need (p q : A → ℝ) {r : ℝ} (hr : 0 ≤ r) (a : A) :
    need (pair p q) (fun _ => r) a = r * max (p a) (q a) := by
  apply le_antisymm
  · refine need_le ?_
    intro x
    apply mul_le_mul_of_nonneg_left _ hr
    cases x
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rcases le_total (p a) (q a) with h|h
    · rw [max_eq_right h]
      exact le_need (pair p q) (fun _ => r) a true
    · rw [max_eq_left h]
      exact le_need (pair p q) (fun _ => r) a false

theorem pair_total {p q : A → ℝ} (hp : Law p) (hq : Law q) :
    ∑ a, max (p a) (q a) = 1 + tv p q := by
  have he (a : A) : 2 * max (p a) (q a) = p a + q a + |p a - q a| := by
    rcases le_total (p a) (q a) with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,hp.total,hq.total] at hs
  unfold tv
  linarith

theorem two_choices {p q : A → ℝ} (hp : Law p) (hq : Law q) {r : ℝ} (hr : 0 ≤ r) :
    Selectable (pair p q) (fun _ => r) ↔ r ≤ 1/(1 + tv p q) := by
  have hq' : ∀ x, Law (pair p q x) := by
    intro x
    cases x
    · exact hp
    · exact hq
  have hnn : 0 ≤ tv p q := by unfold tv; positivity
  rw [selectable_iff hq' (fun _ => hr),le_div_iff₀ (by linarith : 0 < 1 + tv p q)]
  simp only [pair_need p q hr,←Finset.mul_sum,pair_total hp hq]

theorem no_selection {p q : A → ℝ} (hp : Law p) (hq : Law q) :
    Selectable (pair p q) (fun _ => 1) ↔ p = q := by
  rw [two_choices hp hq zero_le_one]
  have hnn : 0 ≤ tv p q := by unfold tv; positivity
  rw [le_div_iff₀ (by linarith : 0 < 1 + tv p q)]
  constructor
  · intro h
    have hz : (∑ a, |p a - q a|) = 0 := by unfold tv at *; linarith
    funext a
    exact sub_eq_zero.mp (abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => abs_nonneg (p a-q a))).mp hz a (Finset.mem_univ _)))
  · rintro rfl
    simp [tv]

end QuantumLearning.Selection
#print axioms QuantumLearning.Selection.causal_marginal
#print axioms QuantumLearning.Selection.selectable_iff
#print axioms QuantumLearning.Selection.two_choices
#print axioms QuantumLearning.Selection.no_selection
