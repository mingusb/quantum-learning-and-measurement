import GateTetraList
import PhaseDual

/-!
# Normalization on deterministic tests characterizes the process slice
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


open scoped Matrix.Norms.L2Operator
open _root_.Phase.Metrology

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {V : Submodule ℝ (Mat I)} {X : Mat I}

lemma converse_span (hv : traceless V)
    (hn : ∀ T, tester V T → rp X T = 1)
    {A : Mat I} (ha : IsSelfAdjoint A) (hz : ∀ P, proc V P → rp P A = 0) :
    rp X A = 0 := by
  let d : ℝ := Fintype.card I
  have hd : 0 < d := by unfold d; positivity
  let c : ℝ := ‖A‖ + 1
  have hc : 0 < c := by unfold c; positivity
  have hp : (c • (1:Mat I) - A).PosSemidef := by
    apply Matrix.le_iff.mp
    have h := IsSelfAdjoint.le_algebraMap_norm_self _ ha
    rw [Algebra.algebraMap_eq_smul_one] at h
    apply h.trans
    rw [show c = ‖A‖ + 1 from rfl, add_smul, one_smul]
    exact le_add_of_nonneg_right zero_le_one
  have he : tester V ((c*d)⁻¹ • (c • (1:Mat I) - A)) := by
    apply (tester_iff (hp.smul (inv_nonneg.mpr (mul_pos hc hd).le))).mpr
    intro P hP
    rw [rp_smul,rp_sub,rp_smul,rp_one,hz P hP,sub_zero,hP.trace_re hv]
    exact inv_mul_cancel₀ (mul_pos hc hd).ne'
  have hx := hn _ (uniform_tester hv)
  change rp X (d⁻¹ • 1) = 1 at hx
  rw [rp_smul,rp_one,← div_eq_inv_mul,div_eq_iff hd.ne',one_mul] at hx
  have hf := hn _ he
  rw [rp_smul,rp_sub,rp_smul,rp_one,hx,← div_eq_inv_mul,div_eq_iff (mul_pos hc hd).ne',one_mul] at hf
  linarith only [hf]

theorem deterministic_of_tests (hv : traceless V) (hp : X.PosSemidef)
    (hn : ∀ T, tester V T → rp X T = 1) : proc V X := by
  have hx : X ∈ Submodule.span ℝ {P | proc V P} := by
    apply mem_span_of_rp
    intro A ha
    have hr : IsSelfAdjoint (A + Aᴴ) := by
      rw [isSelfAdjoint_iff,star_eq_conjTranspose,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
    have he := converse_span hv hn hr (fun P h => by rw [rp_add,rp_conj h.1.isHermitian,ha P h,add_zero])
    rw [rp_add,rp_conj hp.isHermitian] at he
    linarith
  obtain ⟨_,P,hpP,he⟩ := scaled_proc hv hp hx
  have hu := hn _ (uniform_tester hv)
  rw [rp_smul,rp_one,← div_eq_inv_mul] at hu
  rw [hu,one_smul] at he
  rwa [he]

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.converse_span
#print axioms QuantumLearning.GateTetra.deterministic_of_tests

