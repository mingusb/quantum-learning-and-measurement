import WordSpectralResponse

/-!
# Choosing a point off a finite unitary spectrum
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}

theorem pole (U : Mat n) : ∃ z : ℂ, ‖z‖ = 1 ∧ IsUnit (z • (1 : Mat n) - U) := by
  let t : ℕ → ℝ := fun j => 1 / (j + 1:ℝ)
  have ht : StrictAnti t := by
    intro j k h
    exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)
  have hb (j : ℕ) : t j ≤ π := by
    have h : t j ≤ 1 := (div_le_self zero_le_one (by simp))
    linarith [Real.pi_gt_three]
  let y (j : ℕ) := Complex.exp ((t j:ℂ)*Complex.I)
  have hinj : Function.Injective y := by
    have h : StrictMono (fun i => (y i).re) := by
      intro i j hij
      simp only [y,Complex.exp_ofReal_mul_I_re]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by unfold t; positivity) (hb i) (ht hij)
    exact fun i j e => h.injective (congrArg Complex.re e)
  obtain ⟨j,hj⟩ := (U.finite_spectrum.preimage hinj.injOn).exists_notMem
  exact ⟨y j,Complex.norm_exp_ofReal_mul_I _,by
    simpa [Set.mem_preimage,spectrum.mem_iff,Algebra.algebraMap_eq_smul_one] using hj⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.pole

