import StopBridgeQueryCounts

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
namespace Queries

variable {H : Fin p → Mat n} {Θ Ψ : Operation n n} {X R : Mat n}

open Phase.EchoMemory (matrix_product matrix_action)

def gateCounts (f g : (Fin p → ℝ) → Mat n) : Set ℕ :=
  {m | ∃ (h : Type) (_ : Fintype h) (K : Matrix (n × h) (Slots m n × n) ℂ),
    ChannelTest K ∧ (∀ X, returned K (f 0) X = g 0 * X * (g 0)ᴴ) ∧
    ∀ i X, HasDerivAt (fun t : ℝ => returned K (f (Pi.single i t)) X)
      (deriv (fun t : ℝ => g (Pi.single i t) * X * (g (Pi.single i t))ᴴ) 0) 0}

theorem gate_partial {g : (Fin p → ℝ) → Mat n} (hg : g 0 = 1)
    (hh : ∀ i, (H i).IsHermitian)
    (hd : ∀ i, HasDerivAt (fun t : ℝ => g (Pi.single i t)) (Complex.I • H i) 0)
    (i : Fin p) (X : Mat n) :
    HasDerivAt (fun t : ℝ => g (Pi.single i t) * X * (g (Pi.single i t))ᴴ)
      (shifts H i X) 0 := by
  have he := matrix_product (matrix_product (hd i) (hasDerivAt_const (0:ℝ) X))
    (dagger_diff (hd i))
  simpa only [shifts,infinitesimal,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_zero,hg,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,zero_add,add_zero,
    conjTranspose_one,conjTranspose_smul,(hh i).eq,Complex.star_def,Complex.conj_I,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_neg,neg_smul,← sub_eq_add_neg,← smul_sub] using he

theorem gate_counts {g : (Fin p → ℝ) → Mat n} (hg : g 0 = 1)
    (hh : ∀ i, (H i).IsHermitian)
    (hd : ∀ i, HasDerivAt (fun t : ℝ => g (Pi.single i t)) (Complex.I • H i) 0) :
    gateCounts f g = counts f H := by
  ext m
  simp only [gateCounts,counts,Requests,Set.mem_ofPred_eq,hg,Matrix.one_mul,conjTranspose_one,
    Matrix.mul_one,(gate_partial hg hh hd _ _).deriv]
  constructor
  · rintro ⟨h,_,K,hc,hz,he⟩
    exact ⟨h,_,K,hc,LinearMap.ext hz,he⟩
  rintro ⟨h,_,K,hc,hz,he⟩
  exact ⟨h,_,K,hc,fun X => LinearMap.congr_fun hz X,he⟩

theorem Full.adjoint_count (hf : Full H) (hs : Sensor f (tangent H)) :
    gateCounts f (fun θ => (f θ)ᴴ) = counts f (inverseTask n ∘ H) := by
  have hz : f 0 = 1 := hs.nominal
  apply gate_counts (by simp [hz]) (fun i => (hf.hermitian i).neg)
  intro i
  have hd := dagger_diff (hs.diff i)
  change HasDerivAt _ (Complex.I • (-H i)) _
  simpa [tangent,conjTranspose_smul,(hf.hermitian i).eq] using hd

theorem Full.transpose_count (hf : Full H) (hs : Sensor f (tangent H)) :
    gateCounts f (fun θ => (f θ)ᵀ) = counts f (transposeMap n ∘ H) := by
  have hz : f 0 = 1 := hs.nominal
  apply gate_counts (by simp [hz]) (fun i => (hf.hermitian i).transpose)
  intro i
  simpa [tangent,transpose_apply] using matrix_action (transposeMap n) (hs.diff i)

theorem Full.conjugate_count (hf : Full H) (hs : Sensor f (tangent H)) :
    gateCounts f (fun θ => (f θ).map star) = counts f (conjugateTask n ∘ H) := by
  have hz : f 0 = 1 := hs.nominal
  apply gate_counts (by rw [hz,← conjTranspose_transpose,conjTranspose_one,Matrix.transpose_one])
    (fun i => (hf.hermitian i).transpose.neg)
  intro i
  have hd := matrix_action (transposeMap n) (dagger_diff (hs.diff i))
  change HasDerivAt _ (Complex.I • (-(H i)ᵀ)) _
  simpa [tangent,conjTranspose_smul,(hf.hermitian i).eq,transpose_apply,conjTranspose_transpose] using hd

#print axioms Full.adjoint_count
#print axioms Full.transpose_count
#print axioms Full.conjugate_count
end Queries
end Phase.Operations
