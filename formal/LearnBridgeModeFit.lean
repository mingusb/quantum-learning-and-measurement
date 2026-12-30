import LearnBridgeLineModel
import LearnBridgeFourthSum

/-!
# A physical finite-line fit to a noisy table on any finite frame
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

open scoped Classical

abbrev Model (ι : Type) [Fintype ι] (M s : ℝ) :=
  {P : Spectrum ι M // Moment P s ∧ DiscreteLaw P.ν}

variable (ι) in
def blank (hM : 0 ≤ M) (s : ℝ) : Model ι M s :=
  ⟨vacuum ι hM,vacuum_moment _ hM _,vacuum_discrete _ hM⟩

abbrev Table (S : Finset ℤ) (ι : Type) := ↥S → ι → ι → ℂ

namespace Table
variable (F : Table S ι)

def residual (P : Spectrum ι M) : ℝ := ∑ n : S, ∑ i, ∑ j, ‖F n i j - P.mode i j n‖^4

theorem nonneg : 0 ≤ F.residual P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem entry (i j : ι) :
    ∑ n : S, ‖F n i j - P.mode i j n‖^4 ≤ F.residual P := by
  refine sum_le_sum fun n _ => ?_
  exact (single_le_sum (f := fun j => ‖F n i j - P.mode i j n‖^4)
    (fun j _ => by positivity) (mem_univ j)).trans
    (single_le_sum (f := fun i => ∑ j, ‖F n i j - P.mode i j n‖^4)
      (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ i))

theorem sub_four (x y z : ℂ) : ‖x-y‖^4 ≤ 8*(‖z-x‖^4 + ‖z-y‖^4) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x z y) 4).trans ?_
  rw [norm_sub_rev x z]
  exact Samples.add_four _ _

theorem distance (P Q : Spectrum ι M) (i j : ι) :
    ∑ n ∈ S, ‖P.mode i j n - Q.mode i j n‖^4 ≤ 8*(F.residual P + F.residual Q) := by
  rw [← sum_coe_sort S]
  refine (sum_le_sum (fun n _ => sub_four _ _ (F n i j))).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (F.entry i j) (F.entry i j)) (by norm_num)

theorem feasible (h : Moment P s) (he : F.residual P ≤ C) :
    ∃ Q : Model ι M s, F.residual Q.val ≤ C := by
  obtain ⟨Q,hd,hq,_,_,hm⟩ := h.discretize S
  refine ⟨⟨Q,hq,hd⟩,le_trans (le_of_eq ?_) he⟩
  change F.residual Q = F.residual P
  exact sum_congr rfl fun n _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    by rw [hm n n.prop]

def fit (hM : 0 ≤ M) (s C : ℝ) : Model ι M s :=
  if h : ∃ Q : Model ι M s, F.residual Q.val ≤ C then h.choose else blank ι hM s

theorem fit_le (hM : 0 ≤ M) (h : Moment P s) (he : F.residual P ≤ C) :
    F.residual (F.fit hM s C).val ≤ C := by
  rw [fit,dite_eq_left (F.feasible h he)]
  exact (F.feasible h he).choose_spec

theorem fit_distance (hM : 0 ≤ M) (h : Moment P s) (he : F.residual P ≤ C) (i j : ι) :
    ∑ n ∈ S, ‖P.mode i j n - (F.fit hM s C).val.mode i j n‖^4 ≤ 16*C := by
  refine (F.distance _ _ _ _).trans ?_
  linarith [F.fit_le hM h he]

#print axioms feasible
#print axioms fit_distance

end Table
end Bands
end QuantumLearning.Stationary
