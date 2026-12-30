import PaperAuditSeveralCeiling

/-!
# A valid tester may choose a bit at random and read it without error
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

def inspect (w : Params p) (i : Fin p) (b : Bool) : Mat (entries i) :=
  diagonal (fun x => if x = (readBit i).symm b then ((w i / 2 : ℝ) : ℂ) else 0)

lemma bit_read (w : Params p) (i : Fin p) (b : Bool) (Y : Mat Bool) :
    (inspect w i b * liftBit i Y).trace = ((w i/2:ℝ):ℂ) * Y b b := by
  simp only [inspect,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [liftBit]

lemma inspection {w : Params p} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    Test sensors bitSpace (inspect w) := by
  constructor
  · intro i b
    rw [inspect,posSemidef_diagonal_iff]
    intro x
    split
    · apply Complex.nonneg_iff.mpr
      simp
      exact div_nonneg (hw i) (by norm_num)
    · exact le_rfl
  intro Y hy
  have hh (i : Fin p) : ∑ b, (inspect w i b * Stream.tensor (onWord (sensors i) Y)).trace =
      (w i:ℂ) := by
    simp only [one_tensor,bit_read,← Finset.mul_sum]
    change ((w i / 2 : ℝ) : ℂ) * (Y i).trace = _
    rw [bit_trace (hy i)]
    push_cast
    ring
  simp only [hh,← Complex.ofReal_sum,ht,Complex.ofReal_one]

lemma inspect_law (w : Params p) (i : Fin p) (b : Bool) :
    bitsLaw (inspect w) ⟨i,b⟩ = toss i (w i / 2) ((w i / 2) * signBit b) := by
  rw [sensor_law]
  simp [rp,bit_read,tilt]

#print axioms bit_read
#print axioms inspection
#print axioms inspect_law
end QuantumLearning.Several.Fisher
