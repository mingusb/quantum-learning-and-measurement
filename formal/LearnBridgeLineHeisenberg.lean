import LearnBridgeLineRecurrence

/-!
# Integral Heisenberg evolution at arbitrary bounded observation operators
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ℝ → Op H} {G : ℝ}

def fluxAt (F : ℝ → Op H) (O : Op H) (t : ℝ) :=
  star (evolve F 0 t) * (star (F t) * O + O * F t) * evolve F 0 t

theorem split_flux (F : ℝ → Op H) (O : Op H) (t : ℝ) :
    fluxAt F O t =
      (star (F t * evolve F 0 t) * O) * evolve F 0 t +
        (star (evolve F 0 t) * O) * (F t * evolve F 0 t) := by
  simp only [fluxAt,star_mul,mul_add,add_mul,mul_assoc]

theorem flux_int (h : Generator F a) (O : Op H) (q : ℝ) :
    IntegrableOn (fluxAt F O) (Set.Ico 0 q) := by
  have hi : IntegrableOn (fun t => star (F t * evolve F 0 t)) (Set.Ico 0 q) :=
    (dagger (E := H)).integrable_comp (h.drive q)
  rw [show fluxAt F O = _ from funext (split_flux F O)]
  exact (times_integrable (times_integrable hi continuousOn_const) (h.evolution q)).add
    (times_left_integrable (h.drive q) ((h.evolution q).star.mul continuousOn_const))

theorem heisenberg (h : Generator F a) (O : Op H) (hq : 0 ≤ q) :
    star (evolve F 0 q) * O * evolve F 0 q =
      O + ∫ t in Set.Ico 0 q, fluxAt F O t := by
  let U := evolve F 0
  let D := fun t => star (F t * U t) * O
  have hi (x : ℝ) : IntegrableOn (fun t => star (F t * U t)) (Set.Ico 0 x) :=
    (dagger (E := H)).integrable_comp (h.drive x)
  have hd : IntegrableOn D (Set.Ico 0 q) := times_integrable (hi q) continuousOn_const
  have hd' (t : ℝ) (ht : 0 ≤ t) :
      (∫ u in Set.Ico 0 t, D u) = star (U t)*O - O := by
    unfold D
    rw [integral_mul_const_of_integrable (hi t)]
    unfold U
    rw [← star_integral (h.drive t),h.integral_eq ht,star_sub,star_one,sub_mul,one_mul]
  have h₁ : (∫ t in Set.Ico 0 q, D t * ∫ s in Set.Ico 0 t, F s * U s) =
      ∫ t in Set.Ico 0 q, D t * (U t-1) :=
    setIntegral_congr_fun measurableSet_Ico fun t ht => congrArg (D t * ·) (h.integral_eq ht.1)
  have h₂ : (∫ t in Set.Ico 0 q, (∫ s in Set.Ico 0 t, D s) * (F t * U t)) =
      ∫ t in Set.Ico 0 q, (star (U t)*O-O) * (F t * U t) :=
    setIntegral_congr_fun measurableSet_Ico fun t ht => by rw [hd' _ ht.1]
  have hh := product_rule hd (h.drive q)
  rw [hd' _ hq,h₁,h₂,h.integral_eq hq] at hh
  have ha : ContinuousOn (fun t => star (U t)*O) (Set.Icc 0 q) :=
    (h.evolution q).star.mul continuousOn_const
  have hb : ContinuousOn U (Set.Icc 0 q) := h.evolution q
  simp only [U,mul_sub,mul_one,sub_mul] at hh
  rw [integral_sub (times_integrable hd hb) hd,
    integral_sub (times_left_integrable (h.drive q) ha)
      (times_left_integrable (h.drive q) continuousOn_const),
    integral_const_mul_of_integrable (h.drive q),hd' _ hq,h.integral_eq hq,
    mul_sub,mul_one] at hh
  simp_rw [split_flux]
  rw [integral_add (times_integrable hd hb) (times_left_integrable (h.drive q) ha)]
  unfold U at hh
  apply add_right_cancel (b := -(O * evolve F 0 q) - star (evolve F 0 q)*O + O)
  refine Eq.trans ?_ (hh.trans ?_) <;> abel

#print axioms flux_int
#print axioms heisenberg

end Expansion
end Lines
end QuantumLearning.Stationary
