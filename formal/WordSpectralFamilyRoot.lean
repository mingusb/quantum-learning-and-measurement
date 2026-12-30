import WordSpectralFamilyOutput

/-!
# Reading a positive family of effects as the diagonal of a quantum output
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory
open Real

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {o : Ω → Type} [DecidableEq ι] [Fintype Ω] [∀ w, Fintype (o w)]


variable {d q : Type} [Fintype d] [DecidableEq d] [Fintype q]

def squareRoot (H : q → Mat d) : d → Matrix q d ℂ :=
  fun k => Matrix.of fun j i => CFC.sqrt (H j) k i

omit [Fintype q] in
theorem effect_entry {H : q → Mat d} (hp : ∀ j, (H j).PosSemidef) (X : Mat d) (j : q) :
    operators (squareRoot H) X j j = (H j * X).trace := by
  let R := CFC.sqrt (H j)
  have hr : Rᴴ * R = H j := by
    rw [show Rᴴ = R from (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H j))).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (hp j).nonneg
  have he : operators (squareRoot H) X j j = (R * X * Rᴴ).trace := by
    simp only [R,operators,Matrix.sum_apply,trace,diag_apply,squareRoot,Matrix.of_apply,
      Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [he,trace_mul_comm,← Matrix.mul_assoc,hr]

abbrev Effects (n : ι → Type) (slots : Ω → Finset ι) (o : Ω → Type) :=
  ∀ w, o w → Mat (Row n (slots w))

structure Allowed (H : Effects n slots o) : Prop where
  positive : ∀ w j, (H w j).PosSemidef
  normalized : ∀ C : Channels n, (∀ i,Channel (C i)) →
    ∑ w, ∑ j, (H w j * inputMatrix (slots w) C).trace = 1

variable {H : Effects n slots o}

theorem Allowed.read (h : Allowed H) :
    Physical (n:=n) (slots:=slots) (o:=o) (d:=fun w => Row n (slots w))
      (fun w => squareRoot (H w)) := by
  intro C hc
  simp only [Matrix.trace,diag_apply,effect_entry (h.positive _)]
  exact h.normalized C hc

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.effect_entry
#print axioms QuantumLearning.WordSpectral.Allowed.read

