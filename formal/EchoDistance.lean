import EchoOverlap
import EchoPowers

/-!
# Overlap controls the trace distance after any number of repetitions
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


variable {ι : Type} [Fintype ι] {X Y E F : Mat ι}

variable [DecidableEq ι]

theorem rp_complement (a : Mat ι) (ht : X.trace = 1) :
    rp X (1-a) = 1-rp X a := by simp [rp,Matrix.mul_sub,ht]

theorem binary_distance (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (he : E.PosSemidef)
    (hg : (1-E).PosSemidef) : (rp X E-rp Y E)^2 ≤ 1-rp X Y := by
  have hh := root_sum hx hy he hg (add_sub_cancel _ _)
  rw [rp_complement _ tx,rp_complement _ ty] at hh
  have h1 := rp_nonneg hx hg
  have h2 := rp_nonneg hy hg
  rw [rp_complement _ tx] at h1
  rw [rp_complement _ ty] at h2
  exact binary_loss (rp_nonneg hx he) (rp_nonneg hy he) (sub_nonneg.mp h1)
    (sub_nonneg.mp h2) (rp_nonneg hx hy) hh

open QuantumLearning.Block.Lower in
theorem trace_overlap (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) :
    (traceNorm (X-Y)/2)^2 ≤ 1-rp X Y := by
  have hh : IsSelfAdjoint (X-Y) := by
    change (X-Y)ᴴ = X-Y
    rw [conjTranspose_sub,hx.isHermitian.eq,hy.isHermitian.eq]
  obtain ⟨E,he,hs⟩ := helstrom hh
  have hp : ∀ R : Mat ι, pair R (X-Y) = rp X R - rp Y R := by
    intro R
    rw [rp_comm X R,rp_comm Y R]
    change (R*(X-Y)).trace.re = (R*X).trace.re - (R*Y).trace.re
    rw [Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [← hs,hp,hp,rp_complement _ tx,rp_complement _ ty,
    show 1-rp X E - (1-rp Y E) = -(rp X E-rp Y E) by ring,abs_neg,
    show ∀ x : ℝ, (x+x)/2=x from fun _ => by ring,sq_abs]
  exact binary_distance hx hy tx ty (Matrix.nonneg_iff_posSemidef.mp he.nonneg)
    (Matrix.nonneg_iff_posSemidef.mp he.one_sub_nonneg)

open QuantumLearning.Block.Lower in
theorem trace_repeat (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) {b : ℝ} (hb : 1 - rp X Y ≤ b) (n : ℕ) :
    traceNorm (copies n X-copies n Y)/2 ≤ Real.sqrt (n*b) := by
  have hh := trace_overlap (copies_psd n hx) (copies_psd n hy)
    (by rw [copies_trace,tx,one_pow]) (by rw [copies_trace,ty,one_pow])
  rw [rp_repeat n hx hy] at hh
  exact Real.le_sqrt_of_sq_le (hh.trans (repeat_deficit (rp_nonneg hx hy) hb n))

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.trace_overlap
#print axioms Phase.UnitaryMemory.trace_repeat

