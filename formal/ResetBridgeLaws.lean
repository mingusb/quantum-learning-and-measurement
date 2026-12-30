import ResetBridgeUpper

/-!
# Products of finite records and binary randomized decisions
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

namespace Records

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

def Law (p : Ω → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

def Decision (g : Ω → ℝ) : Prop := ∀ y, g y ∈ Set.Icc (0:ℝ) 1

def avg (p g : Ω → ℝ) : ℝ := ∑ y, p y * g y

def expect (p : Ω → ℝ) (g : Ω → ℂ) : ℂ := ∑ y, (p y : ℂ) * g y

def independentLaw (p : ι → Ω → ℝ) (y : ι → Ω) : ℝ := ∏ i, p i (y i)

def product (g : ι → Ω → ℂ) (y : ι → Ω) : ℂ := ∏ i, g i (y i)

variable {p q : Ω → ℝ} {g : Ω → ℂ}

theorem independent_is_law [DecidableEq ι] {p : ι → Ω → ℝ} (hp : ∀ i, Law (p i)) :
    Law (independentLaw p) := by
  constructor
  · exact fun y => Finset.prod_nonneg fun i _ => (hp i).1 _
  · rw [show (∑ y, independentLaw p y) = ∏ i, ∑ j, p i j by
      exact (Fintype.prod_sum (κ := fun _ : ι => Ω) p).symm]
    exact Finset.prod_eq_one fun i _ => (hp i).2

theorem expect_product [DecidableEq ι] (p : ι → Ω → ℝ) (g : ι → Ω → ℂ) :
    expect (independentLaw p) (product g) = ∏ i, expect (p i) (g i) := by
  unfold expect independentLaw product
  rw [Fintype.prod_sum (κ := fun _ : ι => Ω) (fun i y => (p i y : ℂ) * g i y)]
  exact Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_prod,Finset.prod_mul_distrib]

omit [Fintype Ω] in
lemma product_disk {g : ι → Ω → ℂ} (h : ∀ i y, ‖g i y‖ ≤ 1) (y : ι → Ω) :
    ‖product g y‖ ≤ 1 := by
  rw [product,norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => h i _)

lemma expect_disk (hp : Law p) (hg : ∀ y, ‖g y‖ ≤ 1) : ‖expect p g‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum ?_).trans_eq hp.2
  intro i _
  rw [norm_mul,Complex.norm_of_nonneg (hp.1 i)]
  exact mul_le_of_le_one_right (hp.1 i) (hg i)

lemma avg_bounds (hp : Law p) {f : Ω → ℝ} (hf : Decision f) :
    avg p f ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hf i).1,
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hp.1 i) (hf i).2).trans_eq hp.2⟩

lemma avg_bounded (hp : Law p) {f : Ω → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    |avg p f| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans_eq hp.2)
  intro i _
  rw [abs_mul,abs_of_nonneg (hp.1 i)]
  exact mul_le_of_le_one_right (hp.1 i) (hf i)

def project (g : Ω → ℂ) (u : ℂ) (y : Ω) : ℝ := (1+(u*g y).re)/2

lemma project_expect (hp : Law p) (g : Ω → ℂ) (u : ℂ) :
    avg p (project g u) = (1+(u*expect p g).re)/2 := by
  rw [avg,expect,Finset.mul_sum,Complex.re_sum]
  simp only [project,← mul_div_assoc,mul_add,mul_one,← Finset.sum_div,Finset.sum_add_distrib,hp.2]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,Complex.mul_re (p i : ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem binary_projection (hp : Law p) (hq : Law q) (hg : ∀ y, ‖g y‖ ≤ 1) :
    ∃ a, Decision a ∧ avg q a - avg p a = ‖expect q g - expect p g‖/2 := by
  obtain ⟨u,hu,he⟩ := align (expect q g - expect p g)
  have hu' : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_mul,Complex.norm_conj,norm_one] at h
    nlinarith [norm_nonneg u]
  refine ⟨project g u,?_,?_⟩
  · intro y
    have h := Complex.abs_re_le_norm (u*g y)
    rw [norm_mul,hu',one_mul] at h
    obtain ⟨hl,hr⟩ := abs_le.mp (h.trans (hg y))
    unfold project
    exact ⟨by linarith,by linarith⟩
  rw [project_expect hp,project_expect hq,← sub_div,add_sub_add_left_eq_sub,← Complex.sub_re,
    ← mul_sub,he,Complex.ofReal_re]

theorem product_projection [DecidableEq ι] {p q : ι → Ω → ℝ} {g : ι → Ω → ℂ}
    (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i)) (hg : ∀ i y, ‖g i y‖ ≤ 1) :
    ∃ a, Decision a ∧ avg (independentLaw q) a - avg (independentLaw p) a =
      ‖(∏ i,expect (q i) (g i)) - ∏ i,expect (p i) (g i)‖/2 := by
  obtain ⟨a,ha,he⟩ := binary_projection (independent_is_law hp)
    (independent_is_law hq) (product_disk hg)
  rw [expect_product,expect_product] at he
  exact ⟨a,ha,he⟩

end Records
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Records.binary_projection
#print axioms QuantumLearning.Reset.Records.product_projection
