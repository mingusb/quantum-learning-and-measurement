import PaperAuditSeveralCoin
import PaperAuditSeveralBit

/-!
# Exact reduction of a one-slot quantum instrument to a binary experiment
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

abbrev sensors (i : Fin p) : Finset (Fin p) := {i}
abbrev bits (_ : Fin p) := Bool
abbrev entries (i : Fin p) := Row bits (sensors i)
abbrev datum (i : Fin p) : sensors i := ⟨i,Finset.mem_singleton_self i⟩

def readBit (i : Fin p) : entries i ≃ Bool where
  toFun x := x (datum i)
  invFun b := fun _ => b
  left_inv x := by
    funext j
    have hj : j = datum i := Subtype.ext (Finset.mem_singleton.mp j.property)
    rw [hj]
  right_inv _ := rfl

def liftBit (i : Fin p) (X : Mat Bool) : Mat (entries i) :=
  X.submatrix (readBit i) (readBit i)

lemma one_tensor (Y : Fin p → Mat Bool) (i : Fin p) :
    Stream.tensor (onWord (sensors i) Y) = liftBit i (Y i) := by
  ext x y
  rw [Stream.tensor_apply,Finset.prod_eq_single (datum i)]
  · rfl
  · intro j _ hj
    exact (hj (Subtype.ext (Finset.mem_singleton.mp j.property))).elim
  · exact fun h => False.elim (h (Finset.mem_univ _))

lemma effect_law (i : Fin p) (A : Mat (entries i)) (t : ℝ) :
    rp A (liftBit i (bit t)) = rp A (liftBit i 1) + t * rp A (liftBit i tilt) := by
  rw [← rp_smul,← rp_add]
  rfl

lemma effect_sign (i : Fin p) (A : Mat (entries i)) (ha : A.PosSemidef) :
    0 ≤ rp A (liftBit i 1) + rp A (liftBit i tilt) ∧
    0 ≤ rp A (liftBit i 1) - rp A (liftBit i tilt) := by
  have h (t : ℝ) (ht : |t| ≤ 1) : 0 ≤ rp A (liftBit i 1) + t * rp A (liftBit i tilt) := by
    rw [← effect_law]
    exact rp_nonneg ha ((bit_proc ht).1.submatrix _)
  exact ⟨by simpa using h 1 (by norm_num),by simpa [sub_eq_add_neg] using h (-1) (by norm_num)⟩

#print axioms one_tensor
#print axioms effect_law
#print axioms effect_sign
end QuantumLearning.Several.Fisher
