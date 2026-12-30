import LearnBridgeFourierRectangle

/-!
# Ordered rectangles and the powers of their lag
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}
variable {F : ℝ → ℂ} {M : ℝ}
variable {l h r₁ r₂ : ℝ}

structure Ordered (I J : Set ℝ) (l r₁ r₂ : ℝ) : Prop where
  right : ∀ t ∈ I, 0 ≤ t-l ∧ t-l ≤ r₁
  left : ∀ s ∈ J, 0 ≤ l-s ∧ l-s ≤ r₂
  positive : 0 ≤ r₁
  positive' : 0 ≤ r₂
  short : r₁ + r₂ < 1

def after (l : ℝ) (f : ℝ → E) (t : ℝ) := ((t-l:ℝ):ℂ) • f t
def before (l : ℝ) (g : ℝ → E) (t : ℝ) := ((l-t:ℝ):ℂ) • g t

theorem Ordered.lag (o : Ordered I J l r₁ r₂) {z : ℝ × ℝ} (hz : z ∈ I ×ˢ J) :
    0 ≤ z.1-z.2 ∧ z.1-z.2 ≤ r₁+r₂ := by
  obtain ⟨ha,hb⟩ := o.right z.1 hz.1
  obtain ⟨hc,hd⟩ := o.left z.2 hz.2
  constructor <;> linarith

theorem Ordered.after (o : Ordered I J l r₁ r₂) (hf : Test I f a) :
    Test I (after l f) (r₁*a) := by
  refine ⟨hf.measurable,hf.subset,?_,fun t ht => ?_,mul_nonneg o.positive hf.nonneg⟩
  · exact (show Continuous (fun t : ℝ => ((t-l:ℝ):ℂ)) by fun_prop).stronglyMeasurable.smul
      hf.strong
  rw [Dual.after,norm_smul,Complex.norm_real,Real.norm_of_nonneg (o.right _ ht).1]
  exact mul_le_mul (o.right _ ht).2 (hf.limited _ ht) (norm_nonneg _) o.positive

theorem Ordered.before (o : Ordered I J l r₁ r₂) (hg : Test J g b) :
    Test J (before l g) (r₂*b) := by
  refine ⟨hg.measurable,hg.subset,?_,fun t ht => ?_,mul_nonneg o.positive' hg.nonneg⟩
  · exact (show Continuous (fun t : ℝ => ((l-t:ℝ):ℂ)) by fun_prop).stronglyMeasurable.smul
      hg.strong
  rw [Dual.before,norm_smul,Complex.norm_real,Real.norm_of_nonneg (o.left _ ht).1]
  exact mul_le_mul (o.left _ ht).2 (hg.limited _ ht) (norm_nonneg _) o.positive'

def lagPower (F : ℝ → ℂ) (k : ℕ) (f g : ℝ → E) (z : ℝ × ℝ) :=
  ((z.1-z.2 : ℝ):ℂ)^k * pairing (damped F) f g z

theorem lagPower_succ (F : ℝ → ℂ) (k : ℕ) (l : ℝ) (z : ℝ × ℝ) :
    lagPower F (k+1) f g z =
      lagPower F k (after l f) g z + lagPower F k f (before l g) z := by
  simp only [lagPower,pairing,after,before,inner_smul_left,inner_smul_right,
    map_sub,Complex.conj_ofReal,Complex.ofReal_sub,pow_succ]
  ring

#print axioms Ordered.lag
#print axioms Ordered.after
#print axioms lagPower_succ

end Dual
end QuantumLearning.Stationary
