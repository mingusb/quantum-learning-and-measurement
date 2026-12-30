import StreamLaw
import StreamSlots
import PaperAuditJointStrict
import StopBridgeReferenceSet

/-!
# The complete linear response of a fixed measurement
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open StopBridge Reset.Precision
variable {ι E : Type} {n : ι → Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {f : E → ∀ i, Mat (n i)} {D : ∀ i, E →L[ℝ] Mat (n i)}

variable [Fintype ι] [DecidableEq ι] {Y : Type} [Fintype Y]
  {H : Y → Mat (∀ i, n i)}

def fixedLaw (H : Y → Mat (∀ i, n i)) (f : E → ∀ i, Mat (n i))
    (y : Y) (x : E) := rp (H y) (Stream.tensor (f x))

variable [FiniteDimensional ℝ E]

def response (X : ∀ i, Mat (n i)) (D : ∀ i, E →L[ℝ] Mat (n i))
    (T : Mat (∀ i, n i)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun v => rp T (Stream.tangent X (fun i => D i v))
    map_add' := by
      intro x y
      simp only [Stream.tangent,map_add,Stream.slot_add,Finset.sum_add_distrib,rp_add]
    map_smul' := by
      intro a x
      simp only [Stream.tangent,map_smul,Stream.slot_smul_real,← Finset.smul_sum,rp_smul,
        RingHom.id_apply,smul_eq_mul] } : E →ₗ[ℝ] ℝ)

omit [Fintype Y] in
theorem differentiated (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (H : Y → Mat (∀ i, n i)) (y : Y) (v : E) :
    HasDerivAt (StopBridge.line v (fixedLaw H f y)) (response (f 0) D (H y) v) 0 := by
  have h := Stream.law_derivative (f := fun t : ℝ => f (t • v)) (hf v) H y
  rw [zero_smul] at h
  exact h

def sample (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (hh : ∀ y, (H y).PosSemidef) (ht : Stream.normalized S (∑ y, H y)) :
    StopBridge.Reference E Y where
  Q := fixedLaw H f
  D := fun y => response (f 0) D (H y)
  law := {
    smooth := fun v => ⟨fun y t => rp_nonneg (hh y)
      (Stream.tensor_psd (fun i => (hp (t • v) i).1)),
      fun y => (differentiated hf H y v).differentiableAt⟩
    total := fun x => Stream.law_normalized (f := fun _ => f x) (t := 0) ht (hp x) }
  slope := differentiated hf H

#print axioms response
#print axioms differentiated
#print axioms sample
end QuantumLearning.Several
