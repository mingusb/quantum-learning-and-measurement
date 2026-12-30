import StopBridgeDyadJoint
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}


variable {H : Ω → Mat (Fin n → A)} {p : ℝ}

def Scale (V : Submodule ℝ (Mat A)) (H : Ω → Mat (Fin n → A)) (p : ℝ) :=
  ∀ Y : Fin n → Mat A, (∀ i, proc V (Y i)) → ∑ y, rp (H y) (Phase.tensor Y) = p

omit [Nonempty A] in
lemma scale_normalize (hh : ∀ y, (H y).PosSemidef) (ht : Scale V H p) (hp : 0 < p) :
    normalized V (∑ y, p⁻¹ • H y) := by
  intro Y hy
  have he := congrArg Complex.ofReal (ht Y hy)
  have hf (i) := trace_real (hh i).isHermitian (Phase.tensor_psd Y (fun j => (hy j).1)).isHermitian
  simp only [Complex.ofReal_sum,hf,← trace_sum,← Matrix.sum_mul] at he
  rw [← Finset.smul_sum,Matrix.smul_mul,trace_smul,he,Complex.real_smul,Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

omit [DecidableEq A] [Nonempty A] in
lemma scale_fisher (H : Ω → Mat (Fin n → A)) (X T : Mat A) (hp : 0 < p) :
    Metrology.fisher H X T =
      p * Metrology.fisher (fun y => p⁻¹ • H y) X T := by
  rw [Metrology.fisher,Metrology.fisher,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hr (W : Mat (Fin n → A)) : rp (p⁻¹ • H i) W = p⁻¹ * rp (H i) W := by
    rw [rp_comm,rp_smul,rp_comm W]
  rw [hr,hr,mul_pow]
  by_cases he : rp (H i) (copies n X) = 0
  · simp [he]
  field_simp

lemma scale_bound (s : Surface V f D) (hh : ∀ y, (H y).PosSemidef) (ht : Scale V H p) (v : E) :
    Metrology.fisher H (f 0) (D v) ≤ p * allInfo V f D v n := by
  have ht0 : ∑ y, rp (H y) (copies n (f 0)) = p :=
    ht (fun _ => f 0) (fun _ => s.valid 0)
  have hn (y : Ω) (_ : y ∈ univ) : 0 ≤ rp (H y) (copies n (f 0)) :=
    rp_nonneg (hh y) (copies_psd _ (s.valid 0).1)
  rcases ((sum_nonneg hn).trans_eq ht0).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,Metrology.fisher]
    have he := (sum_eq_zero_iff_of_nonneg hn).mp (ht0.trans hz.symm)
    exact (sum_eq_zero (fun y hy => by rw [he y hy,div_zero])).le
  rw [scale_fisher H _ _ hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hs (i : Ω) := (hh i).smul (inv_nonneg.mpr hp.le)
  rw [← s.outcome_info hs]
  exact s.outcome_bound hs (scale_normalize hh ht hp) v

#print axioms scale_normalize
#print axioms scale_fisher
#print axioms scale_bound
end QuantumLearning.StopBridge.Dyadic
