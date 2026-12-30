import EchoChannelCap

/-!
# Discarding the inaccessible environment

The output of the purified experiment consists of system b and
environment e. Tracing out e leaves the system and the untouched
reference in their original order. This postprocessing contracts the
trace norm of arbitrary differences.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {b e r : Type} [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r]

def channelOmit (j : e) : Matrix b (b × e) ℂ :=
  (1 : Mat (b × e)).submatrix (fun i => (i,j)) id

theorem channelOmit_complete :
    ∑ j : e, (channelOmit (b := b) j)ᴴ * channelOmit (b := b) j = 1 := by
  have he : channelStack (channelOmit (e := e) (b := b)) = 1 := rfl
  rw [← channelStack_gram, he, Matrix.conjTranspose_one, Matrix.one_mul]

omit [Fintype b] [Fintype e] [Fintype r] in
lemma channelOmit_entry (j : e) (x : b × r) (v : (b × e) × r) :
    channelTail (r := r) (channelOmit j) x v = (1 : Mat ((b × e) × r)) ((x.1,j),x.2) v := by
  rw [← Matrix.one_kronecker_one]
  rfl

def channelDiscard (X : Mat ((b × e) × r)) : Mat (b × r) := channelAmplify channelOmit X

theorem channelDiscard_apply (X : Mat ((b × e) × r)) (x y : b × r) :
    channelDiscard X x y = ∑ j, X ((x.1,j),x.2) ((y.1,j),y.2) := by
  rw [channelDiscard, channelAmplify, channelMap, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, channelOmit_entry, Matrix.one_apply]

theorem channelDiscard_trace (X : Mat ((b × e) × r)) :
    (channelDiscard X).trace = X.trace :=
  channelAmplify_trace channelOmit_complete X

theorem channelDiscard_positive {X : Mat ((b × e) × r)} (hx : X.PosSemidef) :
    (channelDiscard X).PosSemidef :=
  channelAmplify_positive _ hx

theorem channelDiscard_bound (X Y : Mat ((b × e) × r)) :
    channelTraceNorm (channelDiscard X - channelDiscard Y) ≤ channelTraceNorm (X - Y) := by
  have hs : channelDiscard X - channelDiscard Y = channelDiscard (X - Y) := by
    ext i j
    simp only [Matrix.sub_apply, channelDiscard_apply, Finset.sum_sub_distrib]
  rw [hs]
  exact channelAmplify_contract channelOmit_complete _

#print axioms channelOmit_complete
#print axioms channelDiscard_apply
#print axioms channelDiscard_bound

end Phase.UnitaryMemory
