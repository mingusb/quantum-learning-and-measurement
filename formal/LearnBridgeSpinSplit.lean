import LearnBridgeSpinSuffix

/-!
# Parseval identity after retaining a qubit register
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
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

open Setting
namespace Register
open UniformSpace
open scoped TensorProduct

def Splits (v w : Joint E (Q H)) :=
  inner ℂ v w = inner ℂ (send first v) (send first w) +
    inner ℂ (send second v) (send second w)

theorem Splits.symm {v w : Joint E (Q H)} (h : Splits v w) : Splits w v := by
  unfold Splits at h ⊢
  have he := congrArg (starRingEnd ℂ) h
  rwa [map_add,inner_conj_symm,inner_conj_symm,inner_conj_symm] at he

theorem Splits.extend (v : Joint E (Q H)) (h : ∀ x y, Splits v (atom x y))
    (w : Joint E (Q H)) : Splits v w := by
  have hh : innerSL ℂ v =
      (innerSL ℂ (send first v)).comp (send first) +
      (innerSL ℂ (send second v)).comp (send second) := by
    apply Joint.ext
    intro x y
    exact h x y
  exact DFunLike.congr_fun hh w

theorem splits_pure (v w : E) (x y : Q H) : Splits (atom v x) (atom w y) := by
  simp only [Splits,send_atom,fst_apply,snd_apply]
  simp only [atom,Completion.inner_coe,TensorProduct.inner_tmul,
    inner_apply,mul_add]

theorem splits_all (v w : Joint E (Q H)) : Splits v w :=
  Splits.extend v (fun x y => (Splits.extend (atom x y)
    (fun z u => splits_pure x z y u) v).symm) w

theorem mass_split (v : Joint E (Q H)) :
    ‖v‖^2 = ‖send first v‖^2 + ‖send second v‖^2 := by
  have h := congrArg RCLike.re (show inner ℂ v v = _ from (splits_all v v))
  rw [map_add,inner_self_eq_norm_sq,inner_self_eq_norm_sq,inner_self_eq_norm_sq] at h
  exact h

#print axioms splits_all
#print axioms mass_split

end Register
end Spin
end QuantumLearning.Control
