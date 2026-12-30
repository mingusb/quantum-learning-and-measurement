import EchoObstructComm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vanishing first variation and nonzero quadratic phase
-/

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section
namespace Phase.UnitaryMemory

private lemma echo_axis_deriv (A : Mat (Fin 2)) :
    HasDerivAt (fun t : ℝ => Real.cos t • (1 : Mat (Fin 2)) + Real.sin t • A) A 0 := by
  simpa using ((Real.hasDerivAt_cos 0).smul_const (1 : Mat (Fin 2))).fun_add
    ((Real.hasDerivAt_sin 0).smul_const A)

private lemma echo_negative_deriv {A : Mat (Fin 2)} {f : ℝ → Mat (Fin 2)}
    (h : HasDerivAt f A 0) : HasDerivAt (fun t : ℝ => f (-t)) (-A) 0 := by
  have hh : HasDerivAt f A (-(0 : ℝ)) := by simpa
  simpa [Function.comp_def] using hh.scomp 0 (hasDerivAt_id' (0 : ℝ)).fun_neg

theorem echoComm_deriv : HasDerivAt echoComm 0 0 := by
  let A : Mat (Fin 2) := !![0, Complex.I; Complex.I, 0]
  let B : Mat (Fin 2) := !![0, 1; -1, 0]
  have hx : HasDerivAt echoX A 0 := by
    convert echo_axis_deriv A using 1
    funext t
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [echoX, A, Complex.real_smul]
  have hy : HasDerivAt echoY B 0 := by
    convert echo_axis_deriv B using 1
    funext t
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [echoY, B, Complex.real_smul]
  have hx0 : echoX 0 = 1 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [echoX]
  have hy0 : echoY 0 = 1 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [echoY]
  have hh := ((hx.fun_mul hy).fun_mul (echo_negative_deriv hx)).fun_mul (echo_negative_deriv hy)
  simpa only [neg_zero, hx0, hy0, Matrix.one_mul, Matrix.mul_one, add_neg_cancel_right,
    add_neg_cancel_comm, add_neg_cancel, add_neg_cancel_left] using! hh

theorem echoTarget_quadratic (state : Bool) :
    Tendsto (fun u : ℝ => -(echoTarget state u).im / u^2) (𝓝[≠] 0) (𝓝 4) := by
  let k : ℝ := if state then 4 else 2
  have hs : Tendsto (fun u : ℝ => Real.sin u ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Real.continuous_sin.continuousWithinAt (x := (0 : ℝ))
      (s := ({0}ᶜ : Set ℝ))).tendsto.pow 2
  have hh : Tendsto
      (fun u : ℝ => 4 * (Real.sin u/u)^2 * (1-Real.sin u^2) * (1-k*(Real.sin u^2)^2))
      (𝓝[≠] 0) (𝓝 4) := by
    simpa using ((((Real.tendsto_sin_div_nhdsNE_zero.pow 2).const_mul 4).mul
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hs)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hs.pow 2).const_mul k)))
  apply hh.congr'
  refine Filter.Eventually.of_forall fun u => ?_
  dsimp only
  rw [echoTarget_im, div_pow]
  unfold k
  ring

#print axioms echoComm_deriv
#print axioms echoTarget_quadratic
end Phase.UnitaryMemory
