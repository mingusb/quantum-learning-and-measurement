import LearnBridgeFockStrong

/-!
# Backward propagation for a bounded measurable drive
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
variable {F : ℝ → Op H}

def reverse (F : ℝ → Op H) (r : ℝ) (t : ℝ) := -F (r-t)

omit [CompleteSpace H] in
theorem reverse_generator (h : Generator F a) (r : ℝ) :
    Generator (reverse F r) a where
  measurable := (h.measurable.comp_measurable (measurable_const.sub measurable_id)).neg
  limited t := by rw [reverse,norm_neg]; exact h.limited _

theorem reverse_skew (hs : Skew F) (r : ℝ) : Skew (reverse F r) :=
  fun t => by rw [reverse,star_neg,hs]

theorem reverse_continuous (h : Generator F a) (r : ℝ) :
    ContinuousOn (fun t => evolve (reverse F r) 0 (r-t)) (Set.Icc 0 r) := by
  refine ((reverse_generator h r).evolution r).comp
    (continuous_const.sub continuous_id).continuousOn ?_
  exact fun t ht => ⟨sub_nonneg.mpr ht.2,sub_le_self r ht.1⟩

theorem backwards (h : Generator F a) (ht : 0 ≤ t) (hr : t ≤ r) :
    (∫ s in Set.Ico 0 t, F s * evolve (reverse F r) 0 (r-s)) =
      evolve (reverse F r) 0 (r-t) - evolve (reverse F r) 0 r := by
  let G := reverse F r
  let L s := G s * evolve G 0 s
  have hg : Generator G a := reverse_generator h r
  have hat := sub_nonneg.mpr hr
  have ha := sub_le_self r ht
  have hu := setIntegral_union
    (Set.disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hy.1 hx.2) :
      Disjoint (Set.Ico 0 (r-t)) (Set.Ico (r-t) r)) measurableSet_Ico
    (hg.drive (r-t)) ((hg.drive r).mono_set (Set.Ico_subset_Ico_left hat))
  rw [Set.Ico_union_Ico_eq_Ico hat ha,hg.integral_eq hat,hg.integral_eq (ht.trans hr)] at hu
  have hi (s : ℝ) : F s * evolve (reverse F r) 0 (r-s) = -L (r-s) := by
    unfold L G
    rw [show reverse F r (r-s) = -F s from by rw [reverse,sub_sub_cancel],neg_mul,neg_neg]
  simp_rw [hi]
  rw [integral_neg,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left,sub_zero,intervalIntegral.integral_of_le ha,
    ← integral_Ico_eq_integral_Ioc]
  change -(∫ s in Set.Ico (r-t) r, L s) = evolve G 0 (r-t) - evolve G 0 r
  change evolve G 0 r - 1 = evolve G 0 (r-t) - 1 + ∫ s in Set.Ico (r-t) r, L s at hu
  rw [eq_sub_iff_add_eq'.mpr hu.symm]
  abel

#print axioms backwards

end Boson
end QuantumLearning.Stationary
