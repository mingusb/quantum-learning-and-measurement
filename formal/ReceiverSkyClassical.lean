import ReceiverSkyProduct

/-!
# At positive masses the limit equals the ordinary Fisher information
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 580000

variable {A : Type*} [Fintype A]

def fisher (p : ℝ → A → ℝ) (φ : ℝ) :=
  ∑ i, (deriv (fun x => p x i) φ)^2 / p φ i

lemma one_mass {f : ℝ → ℝ} {φ : ℝ} (h : DifferentiableAt ℝ f φ) (h0 : 0 < f φ) :
    Tendsto (fun t => 4*(Real.sqrt (f (φ+t))-Real.sqrt (f φ))^2 / t^2)
      (𝓝[≠] 0) (𝓝 ((deriv f φ)^2 / f φ)) := by
  have g := ((hasDerivAt_iff_tendsto_slope_zero.mp (h.hasDerivAt.sqrt h0.ne')).pow 2).const_mul (4:ℝ)
  rw [show 4*(deriv f φ/(2*Real.sqrt (f φ)))^2 = (deriv f φ)^2 / f φ by
    rw [div_pow,mul_pow,Real.sq_sqrt h0.le]; ring] at g
  refine g.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul,div_eq_mul_inv,← inv_pow]
  ring

theorem ordinary {p : ℝ → A → ℝ} {φ : ℝ}
    (hd : ∀ i, DifferentiableAt ℝ (fun x => p x i) φ) (hp : ∀ i, 0 < p φ i) :
    Info p φ (fisher p φ) := by
  let s (i : A) (t : ℝ) :=
    4*(Real.sqrt (p (φ+t) i)-Real.sqrt (p φ i))^2 / t^2
  let b (i : A) := (deriv (fun x => p x i) φ)^2 / p φ i
  have t : ∀ i ∈ Finset.univ, Tendsto (s i) (𝓝[≠] 0) (𝓝 (b i)) :=
    fun i _ => one_mass (f:=fun x => p x i) (hd i) (hp i)
  have g := tendsto_finsetSum Finset.univ t
  refine g.congr' (Eventually.of_forall fun x => ?_)
  change (∑ i, s i x) = 4*roots (p (φ+x)) (p φ)/x^2
  rw [roots,Finset.mul_sum,Finset.sum_div]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.one_mass
#print axioms QuantumLearning.Receiver.Decision.Sky.ordinary
