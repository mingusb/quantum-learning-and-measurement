import ResetBridgeStandard

/-!
# The centered quadrature uses all feasible phases and cross blocks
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


variable {U G F K T Y Z W : Mat n}


def centeredBit (P : Bool → E → ℝ) (i : Bool) : ℝ :=
  (if i then 1 else -1) - (P true 0 - P false 0)

lemma centered_bit_moments {P : Bool → E → ℝ} {g : E →L[ℝ] ℝ} (hp : Law P)
    (hg : ∀ v, deriv (StopBridge.line v (P true)) 0 - deriv (StopBridge.line v (P false)) 0 = g v) :
    Moments P (centeredBit P) g := by
  have he : P false 0 = 1-P true 0 := by
    have h := hp.total 0
    rw [Fintype.sum_bool] at h
    exact eq_sub_of_add_eq' h
  refine ⟨?_,?_,?_⟩
  · simp [centeredBit,he]
    ring
  · unfold StopBridge.second
    simp only [Fintype.sum_bool,centeredBit,he,↓reduceIte,Bool.false_eq_true]
    nlinarith only [sq_nonneg (1-2*P true 0)]
  intro v
  have h := hp.stationary v
  rw [Fintype.sum_bool] at h
  rw [← hg,Fintype.sum_bool]
  simp only [centeredBit,↓reduceIte,Bool.false_eq_true]
  linear_combination -(P true 0 - P false 0)*h

def color (X : Mat n) (M : ℕ) (p : Mat n × ℂ) : Mat n :=
  (p.2 * ((M:ℂ)*(X*p.1).trace^(M-1))) • p.1

def angles (V : Submodule ℝ (Mat n)) : Set (Mat n × ℂ) :=
  {Z | cross V Z} ×ˢ {u | u*conj u = 1}

theorem angle_compact (V : Submodule ℝ (Mat n)) : IsCompact (angles V) := by
  apply (cross_compact V).prod
  apply (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset
  · apply isClosed_eq _ continuous_const
    fun_prop
  intro u hu
  have h := congrArg norm (show u*conj u = 1 from hu)
  rw [norm_mul,Complex.norm_conj,norm_one] at h
  exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg u])

omit [DecidableEq n] [Nonempty n] in
lemma color_continuous (X : Mat n) (M : ℕ) : Continuous (color X M) := by
  unfold color
  fun_prop

omit [DecidableEq n] [Nonempty n] in
lemma color_eval (X D Z : Mat n) (u : ℂ) (M : ℕ) :
    rp D (color X M (Z,u)) =
      (u*((M:ℂ)*(X*Z).trace^(M-1)*(D*Z).trace)).re := by
  simp only [rp,color,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_assoc]

omit [Nonempty n] in
theorem Surface.phase_report (h : Surface V f A) {u : ℂ} (hz : cross V Z)
    (hu : u * conj u = 1) (M : ℕ) :
    Moments (binary (probability M Z u f)) (centeredBit (binary (probability M Z u f)))
      (gradient A (color (f 0) M (Z,u))) := by
  apply centered_bit_moments (h.meter (.phase hz hu))
  intro v
  obtain ⟨F,G,hf,hg,hb⟩ := hz
  have hj := quadrature_joint M hf hg hb hu
  rw [binary_effects h.valid hj (fun _ hy => quadrature_probability M hf hg hy Z u)]
  have he (H : Mat (Fin M → n)) :
      deriv (StopBridge.line v (fun x => rp H (copies M (f x)))) 0 =
      rp H (tangent M (f 0) (A v)) := by
    have hd := (law_derivative (h.slope v) (fun _ : Unit => H) ()).deriv
    rw [at_origin] at hd
    exact hd
  have ht : (tangent M (f 0) (A v)).IsHermitian := by
    rw [IsHermitian,tangent_adj,(h.valid 0).1.isHermitian.eq,(h.tangent_data v).1.eq]
  let q := fun a => quadrature (copies M F) (copies M Z) (copies M G) a
  change deriv (StopBridge.line v (fun x => rp (q u) (copies M (f x)))) 0 -
    deriv (StopBridge.line v (fun x => rp (q (-u)) (copies M (f x)))) 0 = _
  rw [he,he]
  unfold q
  rw [quadrature_difference ht,trace_power_tangent,gradient_apply,color_eval]

theorem Surface.response_phase (h : Surface V f A) (hm : 0 < M) (v : E) :
    ∃ p ∈ angles V, R V M (f 0) (A v) ≤ gradient A (color (f 0) M p) v := by
  obtain ⟨Z,hz,hy,he⟩ := R_attained M h.proper (h.valid 0) (A v)
  obtain ⟨u,hu,ha⟩ := align ((M:ℂ)*(f 0*Z).trace^(M-1)*(A v*Z).trace)
  refine ⟨(Z,u),⟨hz,hu⟩,?_⟩
  rw [gradient_apply,color_eval,ha,Complex.ofReal_re,norm_mul,norm_mul,
    Complex.norm_natCast,norm_pow,← he]
  exact rScore_le_sScore hm (h.valid 0) hz hy (A v)

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.angle_compact
#print axioms QuantumLearning.Reset.Precision.Surface.phase_report
#print axioms QuantumLearning.Reset.Precision.Surface.response_phase
