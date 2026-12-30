import StopBridgeTestProbe

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
variable {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} {G : Mat ι}

structure Quality (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) (G : Mat ι) : Prop where
  nominal : Pᴴ * P = 1
  center : ∀ i, (W i)ᴴ * P = 0
  products : ∀ i j, (W i)ᴴ * W j = G i j • (1 : Mat a)
  stable : Window G
  total : G.trace = Fintype.card ι

def directions (a : Type) [DecidableEq a] (C : Mat n) (H : ι → Mat n) :=
  fun i => attach a (kick (H i)*C)

theorem Suitable.quality {C : Mat n} {H : ι → Mat n} (hs : Suitable C H)
    (a : Type) [Fintype a] [DecidableEq a] :
    Quality (attach a C) (directions a C H) (gram (C*Cᴴ) H) := by
  refine ⟨attach_isometry hs.state,?_,?_,hs.stable,gram_trace hs.balanced hs.state⟩
  · intro i
    rw [directions,attach_gram,hs_attach,kick,conjTranspose_smul,(hs.hermitian i).eq,
      Matrix.mul_smul,trace_smul,hs.centered,smul_zero,zero_smul]
  intro i j
  rw [directions,directions,attach_gram,hs_act,kick_product (hs.hermitian i)]
  rfl

omit [DecidableEq b]
variable [Nonempty a]

theorem Quality.normalized (hq : Quality P W G) :
    Score.Reference (normalize P) (normalize ∘ W) := by
  have hn : (Fintype.card a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (i j : ι) : ⟪normalize (W i),normalize (W j)⟫_ℂ = G i j := by
    rw [normalize_inner,hs,hq.products,trace_smul,smul_eq_mul,trace_one,mul_div_cancel_right₀ _ hn]
  refine ⟨?_,?_,?_,Score.bessel he hq.stable⟩
  · rw [normalize_norm,hs,hq.nominal,trace_one,Complex.natCast_re]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro i
    rw [Function.comp_apply,normalize_inner,hs,hq.center,trace_zero,zero_div]
  have ht := congrArg Complex.re hq.total
  rw [Matrix.trace,Complex.re_sum,Complex.natCast_re] at ht
  simp only [Function.comp_apply,← inner_self_eq_norm_sq (𝕜:=ℂ),he,RCLike.re_to_complex]
  exact ht

theorem Quality.agreement (hq : Quality P W G) : evaluation P P (outer P P) = 1 := by
  have hn : (Fintype.card a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eval_outer,normalize_inner,hs,hq.nominal,trace_one,div_self hn,mul_one,Complex.one_re]

theorem Quality.target (hq : Quality P W G) (m : ℕ) :
    statistic P W (fun i => (m : ℂ) • response P (W i)) = (m : ℝ) * Fintype.card ι := by
  have hn : (Fintype.card a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [statistic]
  simp only [eval_scale,← Finset.mul_sum]
  congr 1
  rw [← hq.normalized.energy]
  apply sum_congr rfl
  intro i _
  have hp : ⟪normalize P,normalize P⟫_ℂ = 1 := by
    rw [normalize_inner,hs,hq.nominal,trace_one,div_self hn]
  have hz := hq.normalized.centered i
  rw [Function.comp_apply] at hz
  rw [eval_prime,hp,one_smul,hz,zero_mul,Complex.zero_re,add_zero,
    ← RCLike.re_to_complex,inner_self_eq_norm_sq]
  rfl

#print axioms Suitable.quality
#print axioms Quality.normalized
#print axioms Quality.target
end Phase.EchoMemory.Probes
