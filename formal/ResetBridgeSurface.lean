import ResetBridgeTen
import StopBridgeDeclared
import StopBridgePairReport

/-!
# Directional records for a finite-dimensional process family

The origin is the nominal parameter. Only derivatives along lines
through that point are required. A local model can be extended away
from the origin by a fixed valid process.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


structure Surface (V : Submodule ℝ (Mat n)) (f : E → Mat n)
    (A : E →L[ℝ] Mat n) : Prop where
  proper : traceless V
  valid : ∀ x, proc V (f x)
  slope : ∀ v, HasDerivAt (StopBridge.line v f) (A v) 0

@[simp] theorem at_origin {α : Type} (f : E → Mat α) (v : E) :
    StopBridge.line v f 0 = f 0 := by simp [StopBridge.line]

def earned (P : Ω → E → ℝ) (v : E) := StopFilter.information (observe v P)

def outcomes (H : Ω → Mat (Fin M → n)) (f : E → Mat n) (y : Ω) (x : E) :=
  rp (H y) (copies M (f x))

def allInfo (V : Submodule ℝ (Mat n)) (f : E → Mat n) (A : E →L[ℝ] Mat n)
    (v : E) (m : ℕ) := jAll V m (f 0) (A v)

def two (V : Submodule ℝ (Mat n)) (f : E → Mat n) (A : E →L[ℝ] Mat n)
    (v : E) (m : ℕ) := design V (f 0) (A v) m

namespace Surface
variable (h : Surface V f A)

include h

omit [Nonempty n] in
theorem tangent_data (v : E) :
    (A v).IsHermitian ∧ ∃ U W : Mat n, f 0 = U * Uᴴ ∧ A v = W * Uᴴ + U * Wᴴ := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (h.valid 0).1.nonneg
  rw [star_eq_conjTranspose] at hU
  obtain ⟨_,_,hd,_,_,W,hw⟩ := curve_data (by norm_num : (0:ℝ) ∈ Set.Ioo (-1) 1)
    (fun x _ => h.valid (x • v)) (h.slope v) ((at_origin f v).trans hU)
  exact ⟨hd,U,W,hU,hw⟩

theorem ten (v : E) (hm : 0 < M) :
    two V f A v M ≤ allInfo V f A v M ∧ allInfo V f A v M ≤ 10 * two V f A v M := by
  simpa only [two,allInfo,at_origin] using design_bounds (f := StopBridge.line v f) h.proper
    (by norm_num : (0:ℝ) ∈ Set.Ioo (-1) 1) (fun x _ => h.valid (x • v)) (h.slope v) hm

theorem star_positive (v : E) : 0 ≤ jStar V (f 0) (A v) := by
  simpa only [at_origin] using star_nonneg (f := StopBridge.line v f) h.proper
    (by norm_num : (0:ℝ) ∈ Set.Ioo (-1) 1) (fun x _ => h.valid (x • v)) (h.slope v)

variable {H : Ω → Mat (Fin M → n)}

omit [Nonempty n] in
theorem outcome_law (hh : ∀ i, (H i).PosSemidef) (ht : normalized V (∑ i, H i)) :
    Law (outcomes H f) := by
  refine ⟨fun v => ⟨fun i t => ?_,fun i => ?_⟩,fun x => ?_⟩
  · exact rp_nonneg (hh i) (copies_psd _ (h.valid (t • v)).1)
  · exact (law_derivative (h.slope v) H i).differentiableAt
  · simp only [outcomes,rp,← Complex.re_sum,← trace_sum,← Matrix.sum_mul]
    exact congrArg Complex.re (ht (fun _ => f x) (fun _ => h.valid x))

omit [Nonempty n] in
theorem outcome_info (hh : ∀ i, (H i).PosSemidef) (v : E) :
    earned (outcomes H f) v = fisher H (f 0) (A v) := by
  change lawInformation H (StopBridge.line v f) 0 = _
  rw [lawInformation_eq (h.valid _).1 (h.slope v) hh,at_origin]

theorem outcome_bound (hh : ∀ i, (H i).PosSemidef) (ht : normalized V (∑ i, H i)) (v : E) :
    earned (outcomes H f) v ≤ allInfo V f A v M := by
  obtain ⟨_,U,W,hu,hw⟩ := h.tangent_data v
  rw [h.outcome_info hh]
  exact fisher_le_jAll h.proper (h.valid 0) hu ⟨W,hw⟩ hh ht

end Surface
end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.Surface.ten
#print axioms QuantumLearning.Reset.Precision.Surface.outcome_info
#print axioms QuantumLearning.Reset.Precision.Surface.outcome_bound
