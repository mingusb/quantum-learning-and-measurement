import LearnBridgeSimplexFiber

/-!
# Joint Dyson kets under one extra time insertion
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

theorem full_ket (J : Letters n) (x : Times n) :
    S.full.ket M J x = atom (M.evolve J x) ((-Complex.I)^n • S.evolve J x) := rfl

theorem ket_snoc (K : Letters n) (j : Fin 3) (x : Times n) (t : ℝ) :
    S.full.ket M (snoc K j) (snoc x t) =
      coupling (M.field j t) (S.field j t) (S.full.ket M K x) := by
  rw [full_ket,full_ket,M.evolve_snoc,S.evolve_snoc,pow_succ',← smul_smul,
    atom_smul,coupling_apply,map_smul]

theorem slice_eq (ha : 0 ≤ a) (K : Letters n) (j : Fin 3) (t : ℝ) :
    slice (S.full.ket M (snoc K j)) t =
      coupling (M.field j t) (S.field j t) (S.full.word t M K) := by
  rw [slice,Setting.word,← ContinuousLinearMap.integral_comp_comm _
    (S.full.ket_integrable ha t M K)]
  simp_rw [ket_snoc]

theorem zero_word (K : Letters 0) (T : ℝ) :
    S.full.word T M K = atom M.e S.e := by
  have h (x : Times 0) : S.full.ket M K x = atom M.e S.e := by
    rw [full_ket,pow_zero,one_smul]
    rfl
  simp only [Setting.word,h,setIntegral_const,Measure.real,empty_volume,ENNReal.toReal_one,one_smul]

theorem layer_start (T : ℝ) :
    S.full.vectorLayer T M 0 = atom M.e S.e := by
  simp [Setting.vectorLayer,zero_word]

theorem sum_words {V : Type*} [AddCommMonoid V] (f : Letters (n+1) → V) :
    ∑ J, f J = ∑ j : Fin 3, ∑ K : Letters n, f (snoc K j) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 3)) f,
    Fintype.sum_prod_type]
  rfl

#print axioms ket_snoc
#print axioms slice_eq
#print axioms layer_start

end Joint
end QuantumLearning.Control
