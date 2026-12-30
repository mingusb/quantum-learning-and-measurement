import PaperAuditSeveralUniversal

/-!
# A commuting family of one-output probes with unit local information
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ}

def signBit (b : Bool) : ℝ := if b then 1 else -1
def tilt : Mat Bool := diagonal (fun i => (signBit i : ℂ))
def bit (t : ℝ) : Mat Bool := 1 + t • tilt
def classicalBit : Submodule ℝ (Mat Bool) := Submodule.span ℝ {tilt}

lemma bit_diag (t : ℝ) :
    bit t = diagonal (fun i => ((1 + t * signBit i : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [bit,tilt,Complex.real_smul]
  · simp [bit,tilt,h]

lemma bit_proc {t : ℝ} (ht : |t| ≤ 1) : proc classicalBit (bit t) := by
  constructor
  · rw [bit_diag,posSemidef_diagonal_iff]
    intro i
    obtain ⟨h,h'⟩ := abs_le.mp ht
    apply Complex.nonneg_iff.mpr
    cases i <;> simp [signBit] <;> linarith
  rw [bit,add_sub_cancel_left, classicalBit,Submodule.mem_span_singleton]
  exact ⟨t,rfl⟩

lemma bit_trace {X : Mat Bool} (h : proc classicalBit X) : X.trace = 2 := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h.2
  have he : X = bit r := by rw [bit,hr,add_sub_cancel]
  rw [he,bit_diag,trace_diagonal,Fintype.sum_bool]
  simp [signBit]
  ring

lemma classicalBit_traceless : traceless classicalBit := by
  intro X hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
  simp [tilt,trace_smul,signBit]

def source (x : Params p) (i : Fin p) : Mat Bool := bit (Real.sin (x i))

lemma source_proc (x : Params p) (i : Fin p) : proc classicalBit (source x i) :=
  bit_proc (Real.abs_sin_le_one _)

#print axioms bit_diag
#print axioms bit_proc
#print axioms bit_trace
#print axioms classicalBit_traceless
#print axioms source_proc
end QuantumLearning.Several.Fisher
