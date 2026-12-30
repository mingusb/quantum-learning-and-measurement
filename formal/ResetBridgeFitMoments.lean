import ResetBridgeFitReports
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {q q' : Report n}

lemma scale_one (hv : traceless V) (hp : X.PosSemidef) :
    ∃ A : Mat n, A.PosSemidef ∧ A.trace.re = 1 ∧ X.trace.re • A = X := by
  by_cases ht : X.trace.re = 0
  · have hu := uniform_tester hv
    exact ⟨_, hu.1, by rw [hu.trace,Complex.one_re],
      by rw [ht, zero_smul]; exact (trace_re_zero hp ht).symm⟩
  refine ⟨X.trace.re⁻¹ • X, hp.smul (inv_nonneg.mpr (Complex.nonneg_iff.mp hp.trace_nonneg).1),
    ?_, smul_inv_smul₀ ht X⟩
  rw [trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_cancel₀ ht]

theorem bundle_mem (hv : traceless V) (hp : ∀ i, (H i).PosSemidef)
    (ht : tester V (∑ i, H i)) (hf : ∀ i, |f i| ≤ 1) : bundle H f ∈ reports V := by
  refine ⟨?_, by rw [bundle_eq]; exact ht⟩
  choose A ha htr he using fun i => scale_one hv (hp i)
  have hw : ∑ i, (H i).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ht.trace, Complex.one_re]
  apply mem_convexHull_iff_exists_fintype.mpr
  refine ⟨Ω, inferInstance, fun i => (H i).trace.re, fun i => triple (A i, f i),
    fun i => (Complex.nonneg_iff.mp (hp i).trace_nonneg).1, hw,
    fun i => ⟨_, ⟨⟨ha i, htr i⟩, abs_le.mp (hf i)⟩, rfl⟩, ?_⟩
  exact Finset.sum_congr rfl fun i _ => by rw [triple_scale]; simp only [he i]

def mean (q : Report n) (X : Mat n) := rp q.2.1 X
def square (q : Report n) (X : Mat n) := rp q.2.2 X

omit [DecidableEq n] [Nonempty n] in
lemma bundle_mean (H : Ω → Mat n) (f : Ω → ℝ) (X : Mat n) :
    mean (bundle H f) X = ∑ i, f i * rp (H i) X := by
  simp only [mean,bundle_eq,moment]
  rw [rp_comm, rp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [rp_smul, rp_comm X]

omit [DecidableEq n] [Nonempty n] in
lemma bundle_square (H : Ω → Mat n) (f : Ω → ℝ) (X : Mat n) :
    square (bundle H f) X = ∑ i, (f i) ^ 2 * rp (H i) X := by
  rw [← bundle_mean]
  simp only [bundle_eq,mean,square,Reset.second]

omit [Nonempty n] in
lemma square_bounds (hq : q ∈ reports V) (hx : proc V X) : 0 ≤ square q X ∧ square q X ≤ 1 := by
  obtain ⟨Ω, _, H, f, hp, ht, hf, rfl⟩ := realized hq
  rw [bundle_square]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (rp_nonneg (hp i) hx.1),?_⟩
  rw [← ht.rp_eq hx, rp_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [rp_comm X]
    exact mul_le_of_le_one_left (rp_nonneg (hp i) hx.1) (by simpa using sq_le_sq.mpr (show
      |f i| ≤ |(1 : ℝ)| by simpa using hf i))

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.bundle_mem
#print axioms QuantumLearning.Reset.Reuse.Fit.square_bounds
