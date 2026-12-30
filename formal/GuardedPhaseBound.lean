import GuardedPhaseProduct
import Mathlib.Data.Finset.Lattice.Fold

/-!
# A certificate for a single coherence qubit

The strengths are independently bounded by one. A positive probability
vector determines trial strengths and an upper bound valid for every
choice in the cube. At a clipped coordinate, the upper bound uses the
sign of the clipping slack. Interior coordinates introduce no slack.
-/

open Finset
noncomputable section
namespace QuantumLearning.GuardedPhase

/-- The branch at mass one needs no division by zero. -/
def cap (C p : ℝ) := if C*(1-p) ≤ p then 1 else √(p/(C*(1-p)))

variable {c a z : ℝ}

theorem cap_one (c : ℝ) : cap c 1 = 1 := by simp [cap]

theorem cap_formula (hc : 0 < c) (ha : a < 1) :
    cap c a = min 1 (√(a/(c*(1-a)))) := by
  have h := mul_pos hc (sub_pos.mpr ha)
  unfold cap
  split
  next hle =>
    exact (min_eq_left (Real.one_le_sqrt.mpr ((one_le_div h).mpr hle))).symm
  next hlt =>
    exact (min_eq_right (Real.sqrt_le_one.mpr ((div_le_one h).mpr (le_of_not_ge hlt)))).symm

theorem cap_spec (ha : 0 < a) (c : ℝ) :
    0 < cap c a ∧ cap c a ≤ 1 ∧ c*(1-a)*(cap c a)^2 ≤ a ∧
      (cap c a < 1 → c*(1-a)*(cap c a)^2 = a) := by
  unfold cap
  split
  next hle => simpa using hle
  next hlt =>
    have h := ha.trans (lt_of_not_ge hlt)
    have he : c*(1-a)*(√(a/(c*(1-a))))^2 = a := by
      rw [Real.sq_sqrt (div_nonneg ha.le h.le), mul_div_cancel₀ _ h.ne']
    exact ⟨Real.sqrt_pos.mpr (div_pos ha h),
      Real.sqrt_le_one.mpr ((div_le_one h).mpr (le_of_not_ge hlt)), he.le, fun _ => he⟩

/-- Interior stationarity or the one-sided condition at the upper cap. -/
theorem eq_cap (ha : 0 < a) (hz : 0 < z) (hz' : z ≤ 1)
    (h : c*(1-a)*z^2 ≤ a) (hi : z < 1 → c*(1-a)*z^2 = a) :
    z = cap c a := by
  rcases hz'.eq_or_lt with he|hl
  · subst z
    simp only [one_pow,mul_one] at h
    exact (ite_eq_left h : cap c a = 1).symm
  have he := hi hl
  have hc : 0 < c*(1-a) := pos_of_mul_pos_left (he.trans_gt ha) (sq_nonneg _)
  have hlt : a < c*(1-a) :=
    he.symm.trans_lt (mul_lt_of_lt_one_right hc (by nlinarith only [hz,hl]))
  rw [cap, ite_eq_right hlt.not_ge, ← Real.sqrt_sq hz.le]
  exact congrArg Real.sqrt ((eq_div_iff hc.ne').mpr ((mul_comm _ _).trans he))

theorem factor_cap (ha : 0 < a) (hz : z ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    factor a (z/cap c a) * (1+c*(cap c a)^2) ≤ 1+c*z^2 := by
  obtain ⟨ht,ht',hu,he⟩ := cap_spec ha c
  have hgap : (1+c*z^2) - factor a (z/cap c a) * (1+c*(cap c a)^2) =
      (a-c*(1-a)*(cap c a)^2)*(1-(z/cap c a)^2) := by
    unfold factor
    field_simp
    ring
  rw [← sub_nonneg, hgap]
  rcases ht'.eq_or_lt with h|h
  · refine mul_nonneg (sub_nonneg.mpr hu) ?_
    rw [h,div_one]
    nlinarith only [hz.1,hz.2]
  · rw [he h,sub_self,zero_mul]

variable {ι : Type*}

def cube (ι : Type*) : Set (ι → ℝ) := {b | ∀ i, b i ∈ Set.Icc (0 : ℝ) 1}

def strengths (C p : ι → ℝ) (i : ι) := cap (C i) (p i)

variable [Fintype ι] {p b C d : ι → ℝ}

def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}

def signal (d b : ι → ℝ) := ∑ i, d i * b i

def normalizer (C b : ι → ℝ) := ∏ i, √(1 + C i * (b i)^2)

def response (d C b : ι → ℝ) := signal d b / normalizer C b

theorem response_product (d C b : ι → ℝ) :
    response d C b = (∑ i, d i * b i) * ∏ i, (√(1+C i*(b i)^2))⁻¹ := by
  rw [response, signal, normalizer, div_eq_mul_inv, prod_inv_distrib]

theorem strengths_pos (hp : p ∈ simplex ι) (C : ι → ℝ) (i : ι) :
    0 < strengths C p i := (cap_spec (hp.1 i) _).1

theorem strengths_mem (hp : p ∈ simplex ι) (C : ι → ℝ) :
    strengths C p ∈ cube ι := fun i =>
  ⟨(strengths_pos hp C i).le, (cap_spec (hp.1 i) _).2.1⟩

theorem normalizer_pos (hC : ∀ i, 0 < C i) (b : ι → ℝ) :
    0 < normalizer C b := by
  refine prod_pos fun i _ => ?_
  have := hC i
  positivity

theorem normalizer_sq (hC : ∀ i, 0 < C i) (b : ι → ℝ) :
    normalizer C b ^ 2 = ∏ i, (1+C i*(b i)^2) := by
  rw [normalizer, ← prod_pow]
  exact prod_congr rfl fun i _ => Real.sq_sqrt
    (add_nonneg zero_le_one (mul_nonneg (hC i).le (sq_nonneg _)))

/-- Comparison after normalizing each strength by its trial value. -/
def relative (C p b : ι → ℝ) := ∑ i, p i * (b i / strengths C p i)

theorem product_bound (hp : p ∈ simplex ι) (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι) :
    (∏ i, factor (p i) (b i / strengths C p i)) * (normalizer C (strengths C p))^2 ≤
      (normalizer C b)^2 := by
  rw [normalizer_sq hC, normalizer_sq hC, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (factor_nonneg (hp.1 i).le ?_ _)
    (add_nonneg zero_le_one (mul_nonneg (hC i).le (sq_nonneg _)))) (fun i _ =>
      factor_cap (hp.1 i) (hb i) _)
  exact (single_le_sum (fun j _ => (hp.1 j).le) (mem_univ _)).trans_eq hp.2

theorem relative_bound (hp : p ∈ simplex ι) (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι) :
    relative C p b * normalizer C (strengths C p) ≤ normalizer C b := by
  apply le_of_sq_le_sq _ (normalizer_pos hC b).le
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (weighted_product (fun i => (hp.1 i).le) hp.2
    (fun i => b i / strengths C p i)) (sq_nonneg _)).trans (product_bound hp hC hb)

theorem relative_eq (hp : p ∈ simplex ι) (hC : ∀ i, 0 < C i)
    (hb : b ∈ cube ι) (hn : 3 ≤ Fintype.card ι)
    (he : relative C p b * normalizer C (strengths C p) = normalizer C b) :
    b = strengths C p := by
  have hprod := product_bound hp hC hb
  rw [← he,mul_pow] at hprod
  have hsq := le_of_mul_le_mul_right hprod (sq_pos_of_pos (normalizer_pos hC _))
  have hle := weighted_product (fun i => (hp.1 i).le) hp.2 (fun i => b i / strengths C p i)
  have h := weighted_product_eq hp.1
    (fun i => div_nonneg (hb i).1 (strengths_pos hp C i).le) hp.2 hn (le_antisymm hle hsq)
  exact funext fun i => (div_eq_one_iff_eq (strengths_pos hp C i).ne').mp (h i)

/-- A scalar bound on all rescaled responses controls their sum. -/
theorem signal_bound {R : ℝ} (hp : p ∈ simplex ι) (hb : b ∈ cube ι)
    (hr : ∀ i, d i * strengths C p i ≤ R * p i) :
    signal d b ≤ R * relative C p b := by
  rw [signal,relative,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  have ht := strengths_pos hp C i
  have h := mul_le_mul_of_nonneg_right (hr i) (div_nonneg (hb i).1 ht.le)
  rwa [mul_assoc, mul_div_cancel₀ _ ht.ne'] at h

theorem response_bound_of_le {R : ℝ} (hp : p ∈ simplex ι) (hC : ∀ i, 0 < C i)
    (hb : b ∈ cube ι) (hR : 0 ≤ R) (hr : ∀ i, d i * strengths C p i ≤ R * p i) :
    response d C b ≤ R / normalizer C (strengths C p) := by
  rw [response, div_le_div_iff₀ (normalizer_pos hC _) (normalizer_pos hC _)]
  refine (mul_le_mul_of_nonneg_right (signal_bound hp hb hr) (normalizer_pos hC _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (relative_bound hp hC hb) hR

variable [Nonempty ι]

def peak (d C p : ι → ℝ) :=
  univ.sup' univ_nonempty fun i => d i * strengths C p i / p i

def certificate (d C p : ι → ℝ) := peak d C p / normalizer C (strengths C p)

theorem le_peak (hp : p ∈ simplex ι) (d C : ι → ℝ) (i : ι) :
    d i * strengths C p i ≤ peak d C p * p i :=
  (div_le_iff₀ (hp.1 i)).mp (le_sup' (fun j => d j * strengths C p j / p j) (mem_univ i))

theorem peak_pos (hp : p ∈ simplex ι) (hd : ∀ i, 0 < d i) (C : ι → ℝ) :
    0 < peak d C p := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact pos_of_mul_pos_left ((mul_pos (hd i) (strengths_pos hp C i)).trans_le
    (le_peak hp d C i)) (hp.1 i).le

/-- Every positive probability vector supplies a global upper bound. -/
theorem response_bound (hp : p ∈ simplex ι) (hd : ∀ i, 0 < d i)
    (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι) :
    response d C b ≤ certificate d C p :=
  response_bound_of_le hp hC hb (peak_pos hp hd _).le (le_peak hp d C)

/-- For three or more panels, attaining the bound fixes every strength. -/
theorem equality_strengths (hp : p ∈ simplex ι) (hd : ∀ i, 0 < d i)
    (hC : ∀ i, 0 < C i) (hb : b ∈ cube ι) (hn : 3 ≤ Fintype.card ι)
    (he : response d C b = certificate d C p) : b = strengths C p := by
  rw [response,certificate,div_eq_div_iff (normalizer_pos hC _).ne'
    (normalizer_pos hC _).ne'] at he
  apply relative_eq hp hC hb hn
  refine le_antisymm (relative_bound hp hC hb) (le_of_mul_le_mul_left ?_ (peak_pos hp hd C))
  rw [← he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (signal_bound hp hb (le_peak hp d C))
    (normalizer_pos hC _).le

theorem certificate_product (d C p : ι → ℝ) :
    certificate d C p = (∏ i, (√(1+C i*(strengths C p i)^2))⁻¹) *
      univ.sup' univ_nonempty (fun i => d i * strengths C p i / p i) := by
  rw [certificate, peak, normalizer, div_eq_mul_inv, prod_inv_distrib, mul_comm]

/-- The scale is common across every term of the maximum. -/
def Balanced (d C p : ι → ℝ) : Prop :=
  ∃ R : ℝ, ∀ i, d i * strengths C p i = R * p i

theorem peak_eq (hp : p ∈ simplex ι) {R : ℝ}
    (hr : ∀ i, d i * strengths C p i = R * p i) :
    peak d C p = R := by
  refine le_antisymm (sup'_le _ _ fun i _ => (div_le_iff₀ (hp.1 i)).mpr (hr i).le) ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le_of_mul_le_mul_right ((hr i).symm.trans_le (le_peak hp d C i)) (hp.1 i)

theorem balanced_attains (hp : p ∈ simplex ι) (h : Balanced d C p) :
    response d C (strengths C p) = certificate d C p := by
  obtain ⟨R,hr⟩ := h
  have hs : signal d (strengths C p) = R := by
    rw [signal, sum_congr rfl (fun i _ => hr i), ← mul_sum, hp.2, mul_one]
  rw [response, certificate, hs, peak_eq hp hr]

end QuantumLearning.GuardedPhase

#print axioms QuantumLearning.GuardedPhase.cap_one
#print axioms QuantumLearning.GuardedPhase.cap_formula
#print axioms QuantumLearning.GuardedPhase.cap_spec
#print axioms QuantumLearning.GuardedPhase.eq_cap
#print axioms QuantumLearning.GuardedPhase.factor_cap
#print axioms QuantumLearning.GuardedPhase.response_product
#print axioms QuantumLearning.GuardedPhase.strengths_pos
#print axioms QuantumLearning.GuardedPhase.strengths_mem
#print axioms QuantumLearning.GuardedPhase.normalizer_pos
#print axioms QuantumLearning.GuardedPhase.normalizer_sq
#print axioms QuantumLearning.GuardedPhase.product_bound
#print axioms QuantumLearning.GuardedPhase.relative_bound
#print axioms QuantumLearning.GuardedPhase.relative_eq
#print axioms QuantumLearning.GuardedPhase.signal_bound
#print axioms QuantumLearning.GuardedPhase.response_bound_of_le
#print axioms QuantumLearning.GuardedPhase.le_peak
#print axioms QuantumLearning.GuardedPhase.peak_pos
#print axioms QuantumLearning.GuardedPhase.response_bound
#print axioms QuantumLearning.GuardedPhase.equality_strengths
#print axioms QuantumLearning.GuardedPhase.certificate_product
#print axioms QuantumLearning.GuardedPhase.peak_eq
#print axioms QuantumLearning.GuardedPhase.balanced_attains
