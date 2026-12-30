import LearnBridgeWickList

/-!
# A single pairing of arbitrarily many labelled contour positions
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
variable {k N : ℕ}


abbrev Labels (ι : Type) (k : ℕ) := Row (Slot ι) (2*k)

def bonds (P : Spectrum ι M) : (k : ℕ) → Labels ι k → Row ℝ (2*k) → ℂ
  | 0,_,_ => 1
  | k+1,u,t =>
    bond P (u 0) (u (Fin.succ (0 : Fin (2*k+1)))) (t 0,t (Fin.succ (0 : Fin (2*k+1)))) *
      bonds P k (fun i => u i.succ.succ) (fun i => t i.succ.succ)

theorem bonds_prepend (P : Spectrum ι M) (a : Slot ι × Slot ι) (z : Domain)
    (u : Labels ι k) (t : Row ℝ (2*k)) :
    bonds P (k+1) (prepend a u) (prepend z t) =
      bond P a.1 a.2 z * bonds P k u t := by
  rw [bonds]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ]

theorem bonds_strong (P : Spectrum ι M) (k : ℕ) (u : Labels ι k) :
    StronglyMeasurable (bonds P k u) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    change StronglyMeasurable (fun t => bonds P (k+1) u t)
    simp only [bonds]
    exact ((bond_strong P _ _).comp_measurable
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).mul
      ((ih _).comp_measurable (Measurable.of_eval fun i => measurable_pi_apply i.succ.succ))

theorem bonds_bound (P : Spectrum ι M) (k : ℕ) (u : Labels ι k) (t : Row ℝ (2*k)) :
    ‖bonds P k u t‖ ≤ M^k := by
  induction k with
  | zero => simp [bonds]
  | succ k ih =>
    rw [bonds,norm_mul,pow_succ']
    exact mul_le_mul (bond_bound _ _ _ _) (ih _ _) (norm_nonneg _) P.nonneg

theorem Tested.bonds_integrable (h : Tested f B) (P : Spectrum ι M)
    (u : Labels ι k) (l : List (Stamp ι)) :
    Integrable (fun t => bonds P k u t * f (stamps u t ++ l)) (cube (2*k)) := by
  refine (integrable_const (M^k * B)).mono'
    ((bonds_strong P _ u).mul (h.stamps_strong u l)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul (bonds_bound P _ _ _) (h.bounded _) (norm_nonneg _)
    (pow_nonneg P.nonneg _)

#print axioms bonds_prepend
#print axioms Tested.bonds_integrable

end Wick
end QuantumLearning.Stationary
