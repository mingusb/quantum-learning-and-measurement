import WordSpectralDistribution
import WordSpectralDiagonal

/-!
# One relative spectrum with a common rotation chosen for both bounds
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}


lemma multiply (h : Uᴴ * U = 1) (k : Vᴴ * V = 1) : (U*V)ᴴ * (U*V) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,h,Matrix.one_mul,k]

structure Pair (U V : Mat n) where
  basis : Mat n
  turn : ℂ
  e : n → ℂ
  b : ℝ
  unit : basisᴴ * basis = 1
  norm_turn : ‖turn‖ = 1
  diag : basisᴴ * (Uᴴ * (turn • V)) * basis = diagonal e
  pos : 0 ≤ b
  le : b ≤ π/2
  boundary : boundedPair (convexHull ℝ (Set.range e)) b
  line : b < π/2 → ∃ a : n → ℝ, (∀ j, |a j| ≤ b) ∧ ∀ j, e j = phase (a j)

theorem choosePair [Nonempty n] (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    Nonempty (Pair U V) := by
  have hl : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  obtain ⟨Q,e,hq,hd,he⟩ := diagonalize
    (multiply (show Uᴴᴴ * Uᴴ = 1 by rw [conjTranspose_conjTranspose,hl]) hv)
  by_cases h : (0:ℂ) ∈ convexHull ℝ (Set.range e)
  · refine ⟨⟨Q,1,e,π/2,hq,norm_one,?_,pi_div_two_pos.le,le_rfl,?_,?_⟩⟩
    · rwa [one_smul]
    · simpa only [boundedPair,lt_self_iff_false,ite_false] using h
    · exact fun hh => False.elim (lt_irrefl _ hh)
  obtain ⟨b,hb,⟨r⟩⟩ := short_arc he h
  refine ⟨⟨Q,r.turn,fun j => r.turn * e j,b,hq,r.unit,?_,hb.1,hb.2.le,?_,
    fun _ => ⟨r.angle,r.bound,r.point⟩⟩⟩
  · rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,hd]
    ext i j
    by_cases hij : i = j
    · simp [hij]
    simp [hij]
  rw [boundedPair,ite_eq_left hb.2]
  obtain ⟨l,hl'⟩ := r.low
  obtain ⟨j,hj⟩ := r.high
  exact ⟨subset_convexHull ℝ _ ⟨j,(r.point j).trans (congrArg phase hj)⟩,
    subset_convexHull ℝ _ ⟨l,(r.point l).trans (congrArg phase hl')⟩⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.multiply
#print axioms QuantumLearning.WordSpectral.choosePair

