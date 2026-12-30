import WordSpectralAngle

/-!
# A single call on a common pure input with an arbitrary reference
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory Real
variable {d n : Type} [Fintype n] [Fintype d]
  {Q T U V : Mat n} {p : d → ℝ} {x : d → n}

variable [DecidableEq n] (P : Pair U V) (B : Matrix n d ℂ)

omit [DecidableEq n] in
lemma pure_band {f : ℝ → Mat n} {b : ℝ}
    (h : ∀ i j, Band b (fun t => f t i j)) : Band b (fun t => pureKet B (f t)) := by
  apply ket_band
  rintro ⟨i,k⟩
  unfold pureKet pureVec
  apply sum_band
  intro j
  simp only [mul_comm _ (B j k)]
  exact (h i j).const_mul _

theorem Pair.common (hu : Uᴴ * U = 1) (hb : (B*Bᴴ).trace = 1) :
    cos P.b ≤ ‖⟪pureKet B U,pureKet B V⟫_ℂ‖ := by
  rcases P.le.eq_or_lt with he|he
  · rw [he,cos_pi_div_two]
    exact norm_nonneg _
  obtain ⟨f,hs,hf,hv,hg⟩ := P.traverse hu
  have h := (pure_band B hg).endpoint_bound P.le
    (fun t => by rw [pureKet_unit rfl hb (hv t),one_pow])
  rw [hs,hf he] at h
  exact h.trans ((Complex.re_le_norm _).trans_eq (by rw [pureKet_inner,pureKet_inner,
    Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,P.norm_turn,one_mul]))

omit [DecidableEq n] in
theorem input_trace (h : ‖pureVec B‖ = 1) : (B * Bᴴ).trace = 1 := by
  rw [trace_mul_comm,← pureVec_inner]
  exact of_norm h

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.pure_band
#print axioms QuantumLearning.WordSpectral.Pair.common
#print axioms QuantumLearning.WordSpectral.input_trace

