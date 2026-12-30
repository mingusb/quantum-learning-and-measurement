import UnitaryDerivative
import UnitaryMaster

/-!
# Necessity of the unitary covariance program

The experiment is any finite set of positive effects normalized on every
independent product of trace-preserving Choi matrices. Its real centered
estimates determine the cross block by pairing the nominal amplitude
with the average insertion in each outcome.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator

variable {m p r : ℕ} {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]
    {H : Ω → Mat (Slots m n)} {f : (Fin p → ℝ) → Mat n}
    {A : Option (Fin p) → Mat n} {Y : Fin r → Ω → ℝ}
    {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}

def testerCross (H : Ω → Mat (Slots m n)) (A : Option (Fin p) → Mat n)
    (Y : Fin r → Ω → ℝ) : Matrix (Fin r) (Option (Fin p)) ℂ :=
  ∑ ω, (estimateColumns (productKet m (A none)) Y ω)ᴴ * H ω * meanColumns m A

lemma testerCross_apply (H : Ω → Mat (Slots m n)) (A : Option (Fin p) → Mat n)
    (Y : Fin r → Ω → ℝ) (a : Fin r) (i : Option (Fin p)) :
    testerCross H A Y a i = ∑ ω, (Y a ω : ℂ) * overlap (H ω) A i := by
  rw [testerCross, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun ω _ => estimate_cross _ _ _ _ _ _ _

lemma testerCross_zero (hm : 0 < m) (ht : JointTester H) (hf : Sensor f A)
    (he : Estimates (outputLaw H f) Y G V) (a : Fin r) : testerCross H A Y a none = 0 := by
  rw [testerCross_apply]
  simp_rw [nominal_overlap hm ht hf, mul_comm (Y a _ : ℂ), ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, he.centered, Complex.ofReal_zero]

lemma testerCross_gain (hm : 0 < m) (ht : JointTester H) (hf : Sensor f A)
    (he : Estimates (outputLaw H f) Y G V) (a : Fin r) (i : Fin p) :
    2 * (m : ℝ) * (testerCross H A Y a (some i)).re = G a i := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun ω _ => (output_derivative hm ht hf ω i).mul_const (Y a ω))
  refine Eq.trans ?_ (hd.unique (he.response a i))
  rw [testerCross_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma tester_covariance (ht : JointTester H) (hf : Sensor f A)
    (he : Estimates (outputLaw H f) Y G V) :
    ∑ ω, (estimateColumns (productKet m (A none)) Y ω)ᴴ * H ω *
      estimateColumns (productKet m (A none)) Y ω = V.map Complex.ofReal := by
  ext a b
  rw [Matrix.sum_apply, Matrix.map_apply, ← he.covariance, Complex.ofReal_sum, ← hf.nominal]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [estimate_second, output_complex ht, Complex.ofReal_mul, Complex.ofReal_mul]

/-- Every unrestricted experiment and centered estimator in the stated
finite-outcome unitary model supplies a feasible single-input Gram witness. -/
theorem tester_feasible [Nonempty n] (hm : 0 < m) (ht : JointTester H) (hf : Sensor f A)
    (he : Estimates (outputLaw H f) Y G V) :
    ∃ (ρ : Mat n) (L : Matrix (Fin r) (Option (Fin p)) ℂ), Feasible m A G V ρ L := by
  obtain ⟨ρ, hρ, htr, hd⟩ := input_density hm ht (A := A) hf.nominal_unitary
  refine ⟨ρ, testerCross H A Y, hρ, htr, ?_, testerCross_zero hm ht hf he,
    testerCross_gain hm ht hf he⟩
  have hg := block_sum_gram H ht.positive
    (estimateColumns (productKet m (A none)) Y) (meanColumns m A)
  rw [tester_covariance ht hf he] at hg
  exact enlarge_bottom hg hd

#print axioms tester_feasible
end Phase.UnitaryMemory
