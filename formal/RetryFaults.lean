import RetryReadout

/-! # A one-device law without a flag for a failed query

The four weights describe every combination of correctness and third-call
use. On a fault in the first two calls the joint distribution is arbitrary.
After a clean pair, a fault in the third call can lose the whole retry branch.
-/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

structure Trial where
  right : ℝ
  wrong : ℝ
  lateRight : ℝ
  lateWrong : ℝ
  nr : 0 ≤ right
  nw : 0 ≤ wrong
  nlr : 0 ≤ lateRight
  nlw : 0 ≤ lateWrong
  total : right + wrong + lateRight + lateWrong = 1

def Trial.errors (P : Trial) : ℝ := P.wrong + P.lateWrong
def Trial.retries (P : Trial) : ℝ := P.lateRight + P.lateWrong

lemma Trial.error_unit (P : Trial) : P.errors ∈ Set.Icc (0:ℝ) 1 := by
  unfold errors
  exact ⟨add_nonneg P.nw P.nlw, by linarith [P.nr,P.nlr,P.total]⟩

lemma Trial.retry_unit (P : Trial) : P.retries ∈ Set.Icc (0:ℝ) 1 := by
  unfold retries
  exact ⟨add_nonneg P.nlr P.nlw, by linarith [P.nr,P.nw,P.total]⟩

def mix (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (A B : Trial) : Trial where
  right := s*A.right + (1-s)*B.right
  wrong := s*A.wrong + (1-s)*B.wrong
  lateRight := s*A.lateRight + (1-s)*B.lateRight
  lateWrong := s*A.lateWrong + (1-s)*B.lateWrong
  nr := add_nonneg (mul_nonneg hs.1 A.nr) (mul_nonneg (sub_nonneg.mpr hs.2) B.nr)
  nw := add_nonneg (mul_nonneg hs.1 A.nw) (mul_nonneg (sub_nonneg.mpr hs.2) B.nw)
  nlr := add_nonneg (mul_nonneg hs.1 A.nlr) (mul_nonneg (sub_nonneg.mpr hs.2) B.nlr)
  nlw := add_nonneg (mul_nonneg hs.1 A.nlw) (mul_nonneg (sub_nonneg.mpr hs.2) B.nlw)
  total := by linear_combination s * A.total + (1-s) * B.total

lemma mix_bound (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (A B : Trial) :
    (mix s hs A B).errors ≤ A.errors + (1-s) ∧
    (mix s hs A B).retries ≤ A.retries + (1-s) := by
  constructor
  · have hf := mul_nonneg (sub_nonneg.mpr hs.2) A.error_unit.1
    have hg := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr B.error_unit.2)
    simp only [Trial.errors,mix] at *
    linarith
  · have hf := mul_nonneg (sub_nonneg.mpr hs.2) A.retry_unit.1
    have hg := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr B.retry_unit.2)
    simp only [Trial.retries,mix] at *
    linarith

def correct (k : ℝ) : ℝ := (1-rate k)*k^2/denom k

lemma first_total (k : ℝ) : correct k + cleanError k = 1 - rate k := by
  have hd := denom_pos k
  unfold correct cleanError
  field_simp
  unfold denom
  ring

theorem clean_born {k : ℝ} (hk : w k < x) (g : Label) :
    Complex.normSq ((guess k * post) g g) = correct k ∧
    miss k g = cleanError k ∧
    Complex.normSq ((frameᴴ * call (again k * post)) g g) = rate k ∧
    correct k + cleanError k + rate k = 1 := by
  rw [first_law hk,error_prob hk,third_law hk,first_total]
  simp [correct]

/-- Conditional on the first two calls being clean, d is the conditional chance of
an erroneous answer after requesting the last call. -/
def afterPair (k : ℝ) (hk : w k < x) (d : ℝ) (hd : d ∈ Set.Icc (0:ℝ) noise) :
    Trial where
  right := correct k
  wrong := cleanError k
  lateRight := rate k * (1-d)
  lateWrong := rate k * d
  nr := div_nonneg (mul_nonneg (sub_nonneg.mpr (rate_unit hk).2.le) (sq_nonneg k))
      (denom_pos k).le
  nw := div_nonneg (mul_nonneg (sub_nonneg.mpr (rate_unit hk).2.le) (by norm_num))
      (denom_pos k).le
  nlr := mul_nonneg (rate_unit hk).1.le (sub_nonneg.mpr (hd.2.trans (by norm_num [noise])))
  nlw := mul_nonneg (rate_unit hk).1.le hd.1
  total := by rw [first_total]; ring

structure Faults where
  first : ℝ
  second : ℝ
  third : ℝ
  hfirst : first ∈ Set.Icc (0:ℝ) noise
  hsecond : second ∈ Set.Icc (0:ℝ) noise
  hthird : third ∈ Set.Icc (0:ℝ) noise
  lost : ℝ
  hlost : lost ∈ Set.Icc (0:ℝ) 1
  badPair : Trial

def successPair (F : Faults) : ℝ := (1-F.first)*(1-F.second)

lemma pair_prob (F : Faults) : successPair F ∈ Set.Icc (0:ℝ) 1 := by
  have h : noise ≤ 1 := by norm_num [noise]
  exact ⟨mul_nonneg (sub_nonneg.mpr (F.hfirst.2.trans h)) (sub_nonneg.mpr (F.hsecond.2.trans h)),
    (mul_le_of_le_one_left (sub_nonneg.mpr (F.hsecond.2.trans h))
      (sub_le_self _ F.hfirst.1)).trans (sub_le_self _ F.hsecond.1)⟩

lemma bad_pair_bound (F : Faults) : 1 - successPair F ≤ 2*noise := by
  unfold successPair
  linarith [F.hfirst.2,F.hsecond.2,mul_nonneg F.hfirst.1 F.hsecond.1]

lemma late_loss (F : Faults) : F.third*F.lost ∈ Set.Icc (0:ℝ) noise :=
  ⟨mul_nonneg F.hthird.1 F.hlost.1,
    (mul_le_of_le_one_right F.hthird.1 F.hlost.2).trans F.hthird.2⟩

def device (k : ℝ) (hk : w k < x) (F : Faults) : Trial :=
  mix (successPair F) (pair_prob F)
    (afterPair k hk (F.third*F.lost) (late_loss F)) F.badPair

theorem device_bounds {k : ℝ} (hk : w k < x) (F : Faults) :
    (device k hk F).errors ≤ errorCap k ∧ (device k hk F).retries ≤ retryCap k := by
  let A := afterPair k hk (F.third*F.lost) (late_loss F)
  obtain ⟨he,hr⟩ := mix_bound (successPair F) (pair_prob F) A F.badPair
  refine ⟨he.trans ?_,hr.trans ?_⟩
  · change cleanError k + rate k * (F.third*F.lost) + _ ≤ _
    unfold errorCap
    linarith [bad_pair_bound F,mul_le_mul_of_nonneg_left (late_loss F).2 (rate_unit hk).1.le]
  · change rate k * (1-F.third*F.lost) + rate k * (F.third*F.lost) + _ ≤ _
    unfold retryCap
    linarith [bad_pair_bound F]

theorem per_device (F : Faults) :
    (device 186 admissible186 F).errors < 97/1000000 ∧
    (device 186 admissible186 F).retries < 57/10000 :=
  ⟨(device_bounds admissible186 F).1.trans_lt robust186.1,
    (device_bounds admissible186 F).2.trans_lt robust186.2⟩

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.clean_born
#print axioms QuantumLearning.GateTetra.Retry.device_bounds
#print axioms QuantumLearning.GateTetra.Retry.per_device
