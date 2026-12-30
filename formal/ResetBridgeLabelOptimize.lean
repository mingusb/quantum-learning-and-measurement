import ResetBridgeLabelProjection

/-!
# The finite-budget improvement for a hidden label
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Labels

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {Ω : Type v} [Fintype Ω] {Λ : Type w} [Fintype Λ] {M : ℕ}

variable {H : Ω → Mat (Fin (M+1) → n)} (s : Source Λ V)


theorem estimate {m J K I : ℝ} (hm : 0 ≤ m)
    (h : ∀ a b : ℝ, 2*(a+m*b)*I ≤ (m+1)*(a^2*J + I + b^2*(m*K)))
    {a b : ℝ} (he : a+m*b = m+1) : I ≤ a^2*J + m*b^2*K := by
  have h' := h a b
  rw [he] at h'
  apply le_of_mul_le_mul_left _ (show 0 < m+1 by linarith)
  linarith only [h']

theorem interpolate {m J K I : ℝ} (hm : 0 ≤ m) (hj : 0 ≤ J) (hk : 0 < K)
    (h : ∀ a b : ℝ, 2*(a+m*b)*I ≤ (m+1)*(a^2 * J + I + b^2*(m*K))) :
    I ≤ (m+1)^2 * J / (1 + m*J/K) := by
  let a := (m+1)*K / (K+m*J)
  let b := (m+1)*J / (K+m*J)
  have hd : 0 < K+m*J := by positivity
  have he : a+m*b = m+1 := by
    unfold a b
    field_simp
  apply (estimate hm h he).trans_eq
  have he' : 1+m*J/K = (K+m*J)/K := by rw [add_div,div_self hk.ne']
  rw [he']
  unfold a b
  field_simp

variable [Nonempty n]

theorem Source.record_upper (hv : traceless V)
    (hh : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    fisher H s.X s.D ≤ ((M:ℝ)+1) * s.K := by
  have he := estimate (by positivity) (s.quadratic hh ht) (a:=1) (b:=1) (by ring)
  linarith only [he,(s.J_range hv).2]

theorem Source.record_finite (hv : traceless V) (hk : 0 < s.K)
    (hh : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    fisher H s.X s.D ≤ ((M:ℝ)+1)^2*s.J / (1 + M*s.J/s.K) :=
  interpolate (by positivity) (s.J_range hv).1 hk (s.quadratic hh ht)

end QuantumLearning.Reset.Labels

#print axioms QuantumLearning.Reset.Labels.Source.record_upper
#print axioms QuantumLearning.Reset.Labels.Source.record_finite
