import GateTetraTable

/-!
# Positive matrices from integer weighted sums of squares
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n k : Type} [Fintype k] [DecidableEq k]

def ofInt (A : n → n → ℤ) : Mat n := Matrix.of fun i j => (A i j : ℂ)

lemma factor (A : n → n → ℤ) (L : k → n → ℤ) (d : k → ℤ) (c : ℤ)
    (hc : 0 < c) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i j, ∑ l, L l i * d l * L l j = c * A i j) :
    (ofInt A).PosSemidef := by
  let M : Matrix n k ℂ := Matrix.of fun i l => (L l i : ℂ)
  have h : (diagonal (fun l => (d l : ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro l
    exact_mod_cast hd l
  have ht : M * diagonal (fun l => (d l : ℂ)) * Mᴴ = (c:ℂ) • ofInt A := by
    ext i j
    simp only [M,Matrix.mul_apply (N := Mᴴ),Matrix.mul_diagonal,conjTranspose_apply,
      Matrix.of_apply,Complex.star_def,map_intCast,Matrix.smul_apply,smul_eq_mul,ofInt]
    exact_mod_cast he i j
  have hp := h.mul_mul_conjTranspose_same M
  rw [ht] at hp
  have hn : (0:ℂ) < c := by exact_mod_cast hc
  have ho := hp.smul (inv_nonneg.mpr hn.le)
  rwa [inv_smul_smul₀ hn.ne'] at ho

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.factor

