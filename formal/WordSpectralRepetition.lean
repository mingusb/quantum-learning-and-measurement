import WordSpectralIdentical

/-!
# A parallel experiment simulates every homogeneous normalized output
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}

def Universal (U V : Mat n) (B : Strategy m n) :=
  ∀ {q : Type} [Fintype q] (A : Matrix q (Slots m n) ℂ), OnUnits A →
    Transforms (emitted B U) (emitted B V) (homogeneous A U) (homogeneous A V)

theorem universal_repeated [Nonempty n] (m : ℕ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    ∃ B : Strategy m n, Universal U V B := by
  obtain ⟨P⟩ := choosePair hu hv
  obtain ⟨B,hB⟩ := parallel_overlap m P
  refine ⟨B,?_⟩
  intro q hq A h
  exact simulate (emitted_unit B hu) (emitted_unit B hv) (h _ hu) (h _ hv)
    (hB.trans_le (h.compare hu P))

def total (A : Matrix q (Slots m n) ℂ) (C : Mat (Slots m n)) : Mat q := A*C*Aᴴ

omit [DecidableEq n] [Fintype q] in
lemma total_pure (A : Matrix q (Slots m n) ℂ) (U : Mat n) :
    total A (copies m (choiOp U)) =
      vecMulVec (homogeneous A U).ofLp (star (homogeneous A U).ofLp) := by
  rw [total,product_outer,mul_vecMulVec,vecMulVec_mul]
  simp only [homogeneous,WithLp.ofLp_toLp,star_mulVec]

omit [DecidableEq n] in
lemma total_norm (A : Matrix q (Slots m n) ℂ) (U : Mat n) :
    (total A (copies m (choiOp U))).trace = (↑(‖homogeneous A U‖^2) : ℂ) := by
  rw [total_pure,trace_vecMulVec,← GatePair.self,EuclideanSpace.inner_eq_star_dotProduct]

theorem on_units (h : ∀ X, Xᴴ * X = 1 → (total A (copies m (choiOp X))).trace = 1) :
    OnUnits A := by
  intro X hx
  apply to_norm
  rw [GatePair.self,← total_norm,h X hx]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.universal_repeated
#print axioms QuantumLearning.WordSpectral.total_pure
#print axioms QuantumLearning.WordSpectral.total_norm
#print axioms QuantumLearning.WordSpectral.on_units

