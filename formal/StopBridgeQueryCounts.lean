import StopBridgeAnyCount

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

def counts (f : (Fin p → ℝ) → Mat n) (G : Fin p → Mat n) : Set ℕ :=
  {m | Requests m f LinearMap.id (shifts G)}

variable [Nonempty n]

theorem Full.inversion (hf : Full H) (hs : Sensor f (tangent H))
    (hn : 2 ≤ Fintype.card n) :
    IsLeast (counts f (inverseTask n ∘ H)) (Fintype.card n ^ 2 - 1) := by
  have h : 4 ≤ Fintype.card n ^ 2 := by nlinarith
  exact ⟨hf.sufficient hs inverse_preserves (by omega) (inverse_design hn),
    fun _ ht => hf.inverse_lower (hf.required hs inverse_preserves ht)⟩

theorem Full.transposition (hf : Full H) (hs : Sensor f (tangent H))
    (hn : 2 ≤ Fintype.card n) :
    IsLeast (counts f (transposeMap n ∘ H)) (Fintype.card n + 1) :=
  ⟨hf.sufficient hs transpose_preserves (by omega) transpose_design,
    fun _ ht => hf.transpose_lower hn (hf.required hs transpose_preserves ht)⟩

theorem Full.conjugation (hf : Full H) (hs : Sensor f (tangent H))
    (hn : 2 ≤ Fintype.card n) :
    IsLeast (counts f (conjugateTask n ∘ H)) (Fintype.card n - 1) :=
  ⟨hf.sufficient hs conjugate_preserves (by omega) (conjugate_design hn),
    fun _ ht => hf.conjugate_lower (hf.required hs conjugate_preserves ht)⟩

#print axioms Full.inversion
#print axioms Full.transposition
#print axioms Full.conjugation
end Queries
end Phase.Operations
