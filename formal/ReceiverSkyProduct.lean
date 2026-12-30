import ReceiverSkySize

/-!
# Independent quantum degrees of freedom and exactly unchanged observations
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

variable {A B : Type*} [Fintype A] [Fintype B]

def joint (p : A → ℝ) (q : B → ℝ) (z : A × B) := p z.1*q z.2

omit [Fintype A] in
theorem marginal (p : A → ℝ) {q : B → ℝ} (hq : Law q) :
    (fun a => ∑ b, joint p q (a,b)) = p := by
  funext a
  simp only [joint,← Finset.mul_sum,hq.2,mul_one]

theorem joint_law {p : A → ℝ} {q : B → ℝ} (hp : Law p) (hq : Law q) : Law (joint p q) := by
  refine ⟨fun z => mul_nonneg (hp.1 _) (hq.1 _),?_⟩
  rw [Fintype.sum_prod_type,marginal p hq,hp.2]

lemma root_formula {p q : A → ℝ} (hp : Law p) (hq : Law q) :
    roots p q = 2-2*affinity p q := by
  have e (i : A) : (Real.sqrt (p i)-Real.sqrt (q i))^2 =
      p i+q i-2*(Real.sqrt (p i)*Real.sqrt (q i)) := by
    rw [sub_sq,Real.sq_sqrt (hp.1 i),Real.sq_sqrt (hq.1 i)]
    ring
  simp only [roots,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,hp.2,hq.2,affinity]
  ring

lemma joint_affinity {p p' : A → ℝ} (q q' : B → ℝ) (hp : Law p) (hp' : Law p') :
    affinity (joint p q) (joint p' q') = affinity p p'*affinity q q' := by
  simp only [affinity,joint,Fintype.sum_prod_type,Real.sqrt_mul (hp.1 _),
    Real.sqrt_mul (hp'.1 _),Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem product_distance {p p' : A → ℝ} {q q' : B → ℝ}
    (hp : Law p) (hp' : Law p') (hq : Law q) (hq' : Law q') :
    roots (joint p q) (joint p' q') =
      roots p p' + roots q q' - roots p p' * roots q q' / 2 := by
  rw [root_formula (joint_law hp hq) (joint_law hp' hq'),root_formula hp hp',
    root_formula hq hq',joint_affinity _ _ hp hp']
  ring

def Info (p : ℝ → A → ℝ) (φ I : ℝ) :=
  Rate (fun x y => roots (p x) (p y)) φ I

theorem small_roots {p : ℝ → A → ℝ} {φ I : ℝ} (hp : Info p φ I) :
    Tendsto (fun h : ℝ => roots (p (φ+h)) (p φ)) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun h : ℝ => h^2/4) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h0.pow 2).div_const 4
  unfold Info Rate at hp
  have g := hp.mul h
  rw [mul_zero] at g
  refine g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  field_simp

theorem product_rate {p : ℝ → A → ℝ} {q : ℝ → B → ℝ}
    (hp : ∀ x, Law (p x)) (hq : ∀ x, Law (q x))
    {φ I J : ℝ} (hi : Info p φ I) (hj : Info q φ J) :
    Info (fun x => joint (p x) (q x)) φ (I+J) := by
  have hs := small_roots hj
  unfold Info Rate at hi hj
  have h := (hi.add hj).sub ((hi.mul hs).div_const 2)
  rw [mul_zero,zero_div,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [product_distance (hp _) (hp _) (hq _) (hq _)]
  ring

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.marginal
#print axioms QuantumLearning.Receiver.Decision.Sky.joint_law
#print axioms QuantumLearning.Receiver.Decision.Sky.root_formula
#print axioms QuantumLearning.Receiver.Decision.Sky.joint_affinity
#print axioms QuantumLearning.Receiver.Decision.Sky.product_distance
#print axioms QuantumLearning.Receiver.Decision.Sky.small_roots
#print axioms QuantumLearning.Receiver.Decision.Sky.product_rate

