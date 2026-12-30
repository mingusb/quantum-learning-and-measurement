import LearnBridgeDiagonalResponse

/-!
# The displacement and the oriented quadratic form of a modulated interaction
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

open QuantumLearning.Stationary.Dual

namespace Path

variable (u v : Path ι) (P : Spectrum ι M) (g : ι → ℝ)

def signal (t : ℝ) := ∑ i, ((g i : ℂ) * u.atLabel i t) • P.field i t

def shift := ∫ t in time, u.signal P g t

def overlap (z : Domain) := inner ℂ (u.signal P g z.1) (v.signal P g z.2)

def corner := ∫ z, u.overlap v P g z ∂law

def phase := u.corner u P g

theorem signal_int : IntegrableOn (u.signal P g) time := by
  apply integrable_finsetSum
  intro i _
  have hc : StronglyMeasurable (fun t => (g i : ℂ) * u.atLabel i t) :=
    (show Continuous (fun r : ℝ => (g i : ℂ) * r) by fun_prop).comp_stronglyMeasurable (u.strong i)
  refine (P.field_integrable i).bdd_smul |g i| hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (u.small i t)

theorem overlap_int : Integrable (u.overlap v P g) law :=
  (prod_int (u.signal_int P g) (v.signal_int P g)).mono_set Set.inter_subset_left

theorem overlap_sum (z : Domain) : u.overlap v P g z =
    ∑ i, ∑ j, ((g i : ℂ) * u.atLabel i z.1) *
      ((g j : ℂ) * v.atLabel j z.2 * P.kernel i j (z.1-z.2)) := by
  rw [overlap,signal,signal,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,
    map_mul,Complex.conj_ofReal,P.field_pair]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem overlap_swap (z : Domain) : u.overlap v P g z.swap = conj (v.overlap u P g z) :=
  (inner_conj_symm _ _).symm

theorem corner_split : u.corner v P g + conj (v.corner u P g) =
    inner ℂ (u.shift P g) (v.shift P g) := by
  refine Eq.trans ?_ (prod_eval (u.signal_int P g) (v.signal_int P g))
  have h := ordered_split (u.overlap v P g) (prod_int (u.signal_int P g) (v.signal_int P g))
  simp_rw [u.overlap_swap,integral_conj] at h
  exact h.symm

theorem phase_sum : u.phase P g + conj (u.phase P g) = (‖u.shift P g‖ : ℂ)^2 := by
  rw [phase,u.corner_split,inner_self_eq_norm_sq_to_K]
  rfl

theorem phase_re : (u.phase P g).re = ‖u.shift P g‖^2 / 2 := by
  have h := congrArg Complex.re (u.phase_sum P g)
  rw [Complex.add_re,Complex.conj_re,← Complex.ofReal_pow,Complex.ofReal_re] at h
  linarith

#print axioms corner_split
#print axioms phase_re

end Path
end Wick
end QuantumLearning.Stationary
