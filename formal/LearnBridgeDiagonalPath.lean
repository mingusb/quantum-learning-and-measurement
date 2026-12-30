import LearnBridgeContourSides

/-!
# Real modulation paths for a simultaneous eigenbasis of all system factors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open QuantumLearning.Stationary.Dual

variable {G B C d : ℝ} {p : ℕ} {P Q : Spectrum ι M}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

structure Path (ι : Type) where
  atLabel : ι → ℝ → ℝ
  strong : ∀ i, StronglyMeasurable (atLabel i)
  small : ∀ i t, |atLabel i t| ≤ 1

namespace Path

variable (u v : Path ι)

def sign (a : Tag ι) (t : ℝ) : ℂ :=
  match a with
  | none => 1
  | some (false,i) => Complex.I * u.atLabel i t
  | some (true,i) => -Complex.I * v.atLabel i t

omit [Fintype ι] in
theorem sign_bound (a : Tag ι) (t : ℝ) : ‖u.sign v a t‖ ≤ 1 := by
  rcases a with _ | ⟨_|_,i⟩
  · exact norm_one.le
  · simpa [sign,Real.norm_eq_abs] using u.small i t
  simpa [sign,Real.norm_eq_abs] using v.small i t

omit [Fintype ι] in
theorem sign_strong (a : Tag ι) : StronglyMeasurable (u.sign v a) := by
  rcases a with _ | ⟨_|_,i⟩
  · exact stronglyMeasurable_const
  · exact (show Continuous (fun t : ℝ => Complex.I * t) by fun_prop).comp_stronglyMeasurable
      (u.strong i)
  exact (show Continuous (fun t : ℝ => -Complex.I * t) by fun_prop).comp_stronglyMeasurable
    (v.strong i)

def monomial (l : List (Stamp ι)) := (l.map (fun e => u.sign v e.label e.date)).prod

omit [Fintype ι] in
theorem monomial_cons (e : Stamp ι) (l : List (Stamp ι)) :
    u.monomial v (e :: l) = u.sign v e.label e.date * u.monomial v l := by
  simp [monomial]

omit [Fintype ι] in
theorem monomial_append (l r : List (Stamp ι)) :
    u.monomial v (l ++ r) = u.monomial v l * u.monomial v r := by
  simp [monomial]

omit [Fintype ι] in
theorem monomial_bound (l : List (Stamp ι)) : ‖u.monomial v l‖ ≤ 1 := by
  induction l with
  | nil => exact norm_one.le
  | cons e l ih =>
    rw [monomial_cons,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (u.sign_bound v _ _)).trans ih

omit [Fintype ι] in
theorem monomial_symm : Symmetric (u.monomial v) :=
  fun h => (h.map _).prod_eq

omit [Fintype ι] in
theorem monomial_test : Tested (u.monomial v) 1 := by
  refine ⟨?_,u.monomial_symm v,u.monomial_bound v⟩
  intro Y m l
  induction l with
  | nil => exact stronglyMeasurable_const
  | cons a l ih =>
    simp only [read,List.map_cons,Timer.read,monomial_cons]
    exact ((u.sign_strong v a.label).comp_measurable a.measurable).mul ih

#print axioms sign_strong
#print axioms monomial_test

end Path
end Wick
end QuantumLearning.Stationary
