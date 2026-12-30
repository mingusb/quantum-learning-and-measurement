import ResetBridgePortSignal
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

omit [Nonempty n] in
lemma carry_block (O : Type) [DecidableEq O] [Fintype O]
    (h : (fromBlocks H Z Zᴴ K).PosSemidef) :
    (fromBlocks (carry O H) (carry O Z) (carry O Z)ᴴ (carry O K)).PosSemidef := by
  let f : (O × n) ⊕ (O × n) → O × (n ⊕ n) :=
    Sum.elim (fun i => (i.1,Sum.inl i.2)) (fun j => (j.1,Sum.inr j.2))
  rw [carry_adjoint]
  convert (liftPSD (B := O) h).submatrix f using 1
  ext i j
  cases i <;> cases j <;> rfl

omit [Nonempty n] in
lemma dilute_block (O : Type) [DecidableEq O] [Fintype O]
    (h : (fromBlocks H Z Zᴴ K).PosSemidef) :
    (fromBlocks (dilute O H) (dilute O Z) (dilute O Z)ᴴ (dilute O K)).PosSemidef := by
  unfold dilute
  rw [conjTranspose_smul,star_trivial,← fromBlocks_smul]
  exact (carry_block O h).smul (by positivity)

def padMap (O : Type) [DecidableEq O] : Mat n →ₗ[ℝ] Mat (O × n) where
  toFun X := carry O X
  map_add' _ _ := Matrix.kronecker_add _ _ _
  map_smul' c X := Matrix.kronecker_smul c _ X

omit [Nonempty n] in
theorem CanonRotor.extend (h : CanonRotor V F)
    (hi : Fintype.card I ≠ 0) (ho : Fintype.card O ≠ 0) :
    CanonRotor (stepSpace V O I) (fun t => carry O (carry I (F t))) := by
  refine ⟨⟨fun t => carry_step (h.physical t) I O,fun L =>
    h.coeff ((L.comp (padMap O)).comp (padMap I))⟩,?_⟩
  obtain ⟨E,G,Z,he,hg,hz,hr⟩ := h.phase
  refine ⟨_,_,_,he.dilute_step hi ho,hg.dilute_step hi ho,
    dilute_block O (dilute_block I hz),fun t => ?_⟩
  rw [dilute_trace ho,dilute_trace hi,hr]

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.carry_block
#print axioms QuantumLearning.Reset.Reuse.Compete.dilute_block
#print axioms QuantumLearning.Reset.Reuse.Compete.CanonRotor.extend
