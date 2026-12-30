import StopHullSensor
import FisherSLD

/-!
# Information of an unnormalized archive

The trace may depend on the parameter and may even vanish at zero.
The information stored in this branch includes the contribution from
observing the branch label. A finite measurement always realizes it.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

variable {α Ω : Type} [Fintype α] [DecidableEq α] [Fintype Ω]
  {f : ℝ → Mat α} {H : Ω → Mat α} {L B : Mat α}

structure Regular (f : ℝ → Mat α) : Prop where
  psd : ∀ x, (f x).PosSemidef
  diff : DifferentiableAt ℝ f 0

structure POVM (H : Ω → Mat α) : Prop where
  positive : ∀ i, (H i).PosSemidef
  total : ∑ i, H i = 1

def read (H : Ω → Mat α) (f : ℝ → Mat α) (i : Ω) (x : ℝ) := rp (H i) (f x)

def mass (f : ℝ → Mat α) (x : ℝ) := (f x).trace.re

theorem mass_rp (f : ℝ → Mat α) (x : ℝ) :
    mass f x = rp 1 (f x) := by simp [mass,rp]

omit [DecidableEq α] in
theorem Regular.mass_nonneg (hf : Regular f) (x : ℝ) : 0 ≤ mass f x :=
  (Complex.nonneg_iff.mp (hf.psd x).trace_nonneg).1

theorem POVM.read_total (h : POVM H) (f : ℝ → Mat α) (x : ℝ) :
    ∑ i, read H f i x = mass f x := by
  simp only [read,rp,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,h.total,one_mul,mass]

theorem POVM.information (h : POVM H) (hf : Regular f) :
    StopFilter.information (read H f) = oneFisher H (f 0) (deriv f 0) := by
  refine sum_congr rfl fun i _ => ?_
  have hd : HasDerivAt (read H f i) (rp (H i) (deriv f 0)) 0 :=
    hasDerivAt_rp hf.diff.hasDerivAt (H i)
  rw [StopFilter.contribution,hd.deriv]
  have hp : 0 ≤ read H f i 0 := rp_nonneg (h.positive i) (hf.psd 0)
  rcases hp.eq_or_lt with hz | hp
  · rw [← hz,ite_eq_right (lt_irrefl _)]
    change 0 = _ / read H f i 0
    rw [← hz,div_zero]
  rw [ite_eq_left hp]
  rfl

/-- Half the usual symmetric logarithmic derivative. -/
structure LogSlope (f : ℝ → Mat α) (L : Mat α) : Prop where
  herm : L.IsHermitian
  equation : deriv f 0 = L * f 0 + f 0 * L

theorem Regular.factor (hf : Regular f) : ∃ U : Mat α, f 0 = U * Uᴴ := by
  obtain ⟨U,h⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (hf.psd 0).nonneg
  exact ⟨U,h⟩

theorem Regular.slope (hf : Regular f) : ∃ L, LogSlope f L := by
  obtain ⟨U,hu⟩ := hf.factor
  obtain ⟨W,hw⟩ := admissible_of_psd_curve (Filter.Eventually.of_forall hf.psd)
    hf.diff.hasDerivAt hu
  obtain ⟨L,hl,he⟩ := half_sld U W
  exact ⟨L,hl,by rw [hw,hu,he]⟩

open Classical in
def qfi (f : ℝ → Mat α) : ℝ :=
  if h : Regular f then 2 * rp (Classical.choose h.slope) (deriv f 0) else 0

omit [DecidableEq α] in
theorem LogSlope.pair (h : LogSlope f L) (k : LogSlope f B) :
    rp L (deriv f 0) = rp B (deriv f 0) := by
  have h₁ : rp L (deriv f 0) = rp L (B * f 0 + f 0 * B) := congrArg _ k.equation
  have h₂ : rp B (deriv f 0) = rp B (L * f 0 + f 0 * L) := congrArg _ h.equation
  rw [h₁,h₂]
  simp only [rp, Matrix.mul_add,trace_add,← Matrix.mul_assoc]
  rw [trace_mul_cycle L (f 0) B,trace_mul_cycle B (f 0) L,add_comm]

theorem LogSlope.qfi_eq (hl : LogSlope f L) (hf : Regular f) :
    qfi f = 2 * rp L (deriv f 0) := by
  rw [qfi,dite_eq_left hf,(Classical.choose_spec hf.slope).pair hl]

theorem LogSlope.energy (hl : LogSlope f L) (hf : Regular f) {U : Mat α}
    (hu : f 0 = U * Uᴴ) : qfi f = 4 * rp 1 ((L * U) * (L * U)ᴴ) := by
  have he : (L * U) * (L * U)ᴴ = L * f 0 * L := by
    rw [conjTranspose_mul,hl.herm.eq,hu]
    simp only [Matrix.mul_assoc]
  rw [hl.qfi_eq hf,he,hl.equation,rp,rp,one_mul,Matrix.mul_add,trace_add,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← trace_mul_cycle L (f 0) L,Complex.add_re]
  ring

omit [DecidableEq α] in
theorem LogSlope.transport (hl : LogSlope f L) {U : Mat α} (hu : f 0 = U * Uᴴ) :
    deriv f 0 = L * U * Uᴴ + U * (L * U)ᴴ := by
  rw [hl.equation,hu,conjTranspose_mul,hl.herm.eq]
  simp only [Matrix.mul_assoc]

theorem POVM.le_qfi (h : POVM H) (hf : Regular f) :
    StopFilter.information (read H f) ≤ qfi f := by
  obtain ⟨U,hu⟩ := hf.factor
  obtain ⟨L,hl⟩ := hf.slope
  rw [h.information hf,hl.energy hf hu,← h.total]
  exact oneFisher_le hu (hl.transport hu) h.positive

theorem Regular.measured (hf : Regular f) :
    ∃ H : α → Mat α, POVM H ∧ StopFilter.information (read H f) = qfi f := by
  obtain ⟨U,hu⟩ := hf.factor
  obtain ⟨L,hl⟩ := hf.slope
  obtain ⟨Q,d,_,hr,he⟩ := real_spectrum hl.herm
  have ht : POVM (rowEffect Qᴴ) :=
    ⟨rowEffect_psd _, by rw [rowEffect_sum,conjTranspose_conjTranspose,hr]⟩
  have hw : Qᴴ * (L * U) = diagonal (fun i => (d i : ℂ)) * (Qᴴ * U) := by
    rw [← he, Matrix.mul_assoc (Qᴴ * L) Q, ← Matrix.mul_assoc Q Qᴴ,hr,one_mul,
      Matrix.mul_assoc]
  refine ⟨_,ht,?_⟩
  rw [ht.information hf,hl.energy hf hu,← ht.total,oneFisher,rp_comm,rp_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [rp_comm ((L * U) * (L * U)ᴴ)]
  exact row_saturation hu (hl.transport hu) hw _

theorem qfi_constant (X : Mat α) : qfi (fun _ => X) = 0 := by
  unfold qfi
  split <;> simp [rp]

#print axioms POVM.read_total
#print axioms POVM.information
#print axioms Regular.slope
#print axioms LogSlope.qfi_eq
#print axioms LogSlope.energy
#print axioms POVM.le_qfi
#print axioms Regular.measured
#print axioms qfi_constant

end QuantumLearning.StopBridge
