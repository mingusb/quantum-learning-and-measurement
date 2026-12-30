import LearnBridgeJointWord

/-!
# Equivalence of ordered Dyson layers and Volterra iteration
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
namespace Joint
open Probe Volterra
variable {l b r t : ℝ}
variable (S : Bath H 1) (M : Bath E a)

theorem layer_step (ha : 0 ≤ a) (T : ℝ) (n : ℕ) :
    S.full.vectorLayer T M (n+1) =
      ∫ t in Set.Ico 0 T, interaction S M t (S.full.vectorLayer t M n) := by
  let f := fun j (K : Letters n) => slice (S.full.ket M (snoc K j))
  have h (j K) : IntegrableOn (f j K) (Set.Ico 0 T) :=
    slice_integrable (S.full.ket_integrable ha T M _)
  have h' (j) : IntegrableOn (fun t => ∑ K, f j K t) (Set.Ico 0 T) :=
    integrable_finsetSum _ fun K _ => h j K
  have he (j K) : S.full.word T M (snoc K j) = ∫ t in Set.Ico 0 T, f j K t :=
    simplex_fubini (S.full.ket_integrable ha T M _)
  rw [Setting.vectorLayer,sum_words]
  simp_rw [he]
  have hs (j) : (∑ K, ∫ t in Set.Ico 0 T, f j K t) =
      ∫ t in Set.Ico 0 T, ∑ K, f j K t :=
    (integral_finsetSum _ (fun K _ => h j K)).symm
  simp_rw [hs]
  rw [← integral_finsetSum _ (fun j _ => h' j)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [interaction,sum_apply,Setting.vectorLayer,map_sum,f,slice_eq S M ha]
  exact sum_comm

theorem layer_iter (ha : 0 ≤ a) (n : ℕ) (T : ℝ) :
    S.full.vectorLayer T M n = iter (interaction S M) 0 n T (atom M.e S.e) := by
  induction n generalizing T with
  | zero => rw [iter,layer_start]; rfl
  | succ n ih =>
    rw [iter,layer_step S M ha]
    have h := (interaction_generator S M).integrable 0 T n
    have he := (ContinuousLinearMap.apply ℂ (Joint E H) (atom M.e S.e)).integral_comp_comm h
    simp_rw [ih]
    exact he

#print axioms layer_step
#print axioms layer_iter

end Joint
end QuantumLearning.Control
