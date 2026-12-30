import DustFocusLog

/-!
# Symmetry of the logarithmic velocity before the first caustic
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

/-- A classical path with positive determinant on the entire observation interval. -/
structure Path (T : ℝ) (S : Mat) (K : ℝ → Mat) where
  J : ℝ → Mat
  V : ℝ → Mat
  init : J 0 = 1
  speed : V 0 = S
  parity : Sᵀ = S
  tidal : ∀ t ∈ Icc 0 T, (K t)ᵀ = K t
  smooth : ContinuousOn K (Icc 0 T)
  regular : ∀ t ∈ Icc 0 T, 0 < (J t).det
  velocity : ∀ t ∈ Icc 0 T, HasDerivAt J (V t) t
  acceleration : ∀ t ∈ Icc 0 T, HasDerivAt V (K t * J t) t

variable {T t : ℝ} {S : Mat} {K : ℝ → Mat} (p : Path T S K)

def wronskian (s : ℝ) := (p.J s)ᵀ*p.V s - (p.V s)ᵀ*p.J s
def C (s : ℝ) := rate p.J p.V s

theorem constant_w (h : t ∈ Icc 0 T) : HasDerivAt (wronskian p) 0 t := by
  have hd := p.velocity t h
  have hv := p.acceleration t h
  have a := h
  have b := ((trp_rate hd).fun_mul hv).sub ((trp_rate hv).fun_mul hd)
  simpa only [transpose_mul,p.tidal t a,mul_assoc,add_comm,sub_self] using! b

theorem vanishes (h : t ∈ Icc 0 T) : (p.J t)ᵀ*p.V t = (p.V t)ᵀ*p.J t := by
  have hd (x : ℝ) (hx : x ∈ uIcc 0 t) : HasDerivAt (wronskian p) ((fun _ => (0:Mat)) x) x := by
    rw [uIcc_of_le h.1] at hx
    exact constant_w p (Icc_subset_Icc_right h.2 hx)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  have h₀ : wronskian p 0 = 0 := by simp [wronskian,p.init,p.speed,p.parity]
  rw [h₀,sub_zero] at he
  simp only [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

theorem symmetric (h : t ∈ Icc 0 T) : (C p t)ᵀ = C p t := by
  have h₁ := congrArg Matrix.transpose (cancelR (p.regular t h))
  rw [transpose_mul,transpose_one] at h₁
  have hz := congrArg (fun A : Mat => (p.J t)⁻¹ᵀ*A*(p.J t)⁻¹) (vanishes p h)
  rw [← mul_assoc (p.J t)⁻¹ᵀ (p.J t)ᵀ,h₁,one_mul,← mul_assoc _ (p.V t)ᵀ,mul_assoc _ (p.J t) (p.J t)⁻¹,
    cancelR (p.regular t h),mul_one] at hz
  unfold C rate
  rw [transpose_mul]
  exact hz.symm

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.constant_w
#print axioms QuantumLearning.Receiver.Grain.Focus.vanishes
#print axioms QuantumLearning.Receiver.Grain.Focus.symmetric

