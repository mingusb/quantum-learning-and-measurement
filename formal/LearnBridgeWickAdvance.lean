import LearnBridgePairExchange

/-!
# Simultaneous insertion of one pair of arbitrary field labels and branches
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual

abbrev Index (ι : Type) := Slot ι × Slot ι

def charge (v : Index ι) := R.strength v.1.2 * R.strength v.2.2

theorem charge_nonneg (v : Index ι) : 0 ≤ R.charge v :=
  mul_nonneg (R.nonneg _) (R.nonneg _)

theorem charge_total : ∑ v, R.charge v ≤ (2*G)^2 := by
  have hh : ∑ a : Slot ι, R.strength a.2 = 2 * ∑ i, R.strength i := by
    rw [Fintype.sum_prod_type]
    simp [two_mul]
  unfold charge
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,← sum_mul,hh,← sq]
  have hn := sum_nonneg (fun i (_ : i ∈ univ) => R.nonneg i)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left R.total zero_le_two) 2

theorem charge_sum (hc : 0 ≤ C) (z : Index ι → ℂ) (h : ∀ v, ‖z v‖ ≤ C) :
    ‖∑ v, (R.charge v : ℂ) * z v‖ ≤ (2*G)^2 * C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ => ?_).trans
    ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right R.charge_total hc)))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (R.charge_nonneg v)]
  exact mul_le_mul_of_nonneg_left (h v) (R.charge_nonneg v)

def advance (P : Spectrum ι M) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι)) :=
  ∑ v, (R.charge v : ℂ) * insertPair P v.1 v.2 f l

def growth (M G : ℝ) := 2*G^2*M

theorem growth_nonneg (P : Spectrum ι M) (G : ℝ) : 0 ≤ growth M G :=
  mul_nonneg (by positivity) P.nonneg

theorem advance_bound (P : Spectrum ι M) (h : Tested f B) (l : List (Stamp ι)) :
    ‖R.advance P f l‖ ≤ growth M G * B := by
  have hB := h.nonneg
  have hM := P.nonneg
  exact (R.charge_sum (C := M*B/2) (by positivity)
    (fun v => insertPair P v.1 v.2 f l) (fun v => h.insert_bound P _ _ _)).trans_eq
      (by unfold growth; ring)

theorem advance_test (P : Spectrum ι M) (h : Tested f B) :
    Tested (R.advance P f) (growth M G * B) := by
  refine ⟨?_,?_,R.advance_bound P h⟩
  · intro Y m l
    exact Finset.stronglyMeasurable_fun_sum univ (fun v _ =>
      (show StronglyMeasurable (fun _ : Y => (R.charge v : ℂ)) from stronglyMeasurable_const).mul
        ((h.insert P v.1 v.2).regular l))
  intro l r hl
  exact sum_congr rfl fun v _ => congrArg ((R.charge v:ℂ) * ·)
    ((h.insert P v.1 v.2).symmetric hl)

#print axioms charge_total
#print axioms advance_test

end Receiver
end Wick
end QuantumLearning.Stationary
