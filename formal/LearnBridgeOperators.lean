import LearnBridgeSingletonTest

/-!
# Ordered complex operator products and normalized real tests
-/

open MeasureTheory Finset
open scoped Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
open ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ}

abbrev Ops (X : Fin n → Type*) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  ∀ i : Fin n, X i → E →L[ℂ] E

def act : ∀ {n : ℕ} {X : Fin n → Type*}, Ops X E → E → (∀ i, X i) → E
  | 0, _, _, w, _ => w
  | n+1, _, A, w, x => A 0 (x 0) (act (n := n) (fun i => A i.succ) w (Fin.tail x))

def amp (A : Ops X E) (v w : E) (x : ∀ i, X i) := inner ℂ v (act A w x)

def StrongOps (A : Ops X E) := ∀ i v, StronglyMeasurable (fun x => A i x v)

def Limited (A : Ops X E) (a : ℝ) := ∀ i x, ‖A i x‖ ≤ a

variable {A : Ops X E}

local instance realIPs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

def normal (a : ℝ) (A : Ops X E) : Chain X (fun _ => E) :=
  fun i x => a⁻¹ • (A i x).restrictScalars ℝ

omit [∀ i, MeasurableSpace (X i)] in
theorem normal_contract (ha : 0 < a) (hA : Limited A a) :
    Contracts (normal a A) := by
  intro i x
  unfold normal
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹),
    ContinuousLinearMap.norm_restrictScalars]
  exact (inv_mul_le_iff₀ ha).mpr (by rw [mul_one]; exact hA i x)

theorem normal_measurable (a : ℝ) (hm : StrongOps A) : pointwise (normal a A) :=
  fun i v => (hm i v).const_smul a⁻¹

omit [∀ i, MeasurableSpace (X i)] in
theorem normal_act (a : ℝ) (A : Ops X E) (w : E) (x : ∀ i, X i) :
    run (normal a A) w x = (a⁻¹)^n • act A w x := by
  induction n with
  | zero => simp only [run, act, pow_zero, one_smul]
  | succ n ih =>
    rw [run, act]
    change a⁻¹ • A 0 (x 0) (run (normal a (fun i : Fin n => A i.succ)) w (Fin.tail x)) = _
    rw [ih, ContinuousLinearMap.map_smul_of_tower, smul_smul, pow_succ']

omit [∀ i, MeasurableSpace (X i)] in
theorem normal_form (a b : ℝ) (A : Ops X E) (v w : E) (x : ∀ i, X i) :
    coefficient (normal a A) (b⁻¹ • v) (b⁻¹ • w) x =
      (a^n * b^2)⁻¹ * (amp A v w x).re := by
  have hs (x : ∀ i, X i) : act A (b⁻¹ • w) x = b⁻¹ • act A w x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [act, act, ih _ (Fin.tail x) (Fin.tail x), ContinuousLinearMap.map_smul_of_tower]
  rw [coefficient, normal_act, hs, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right]
  change b⁻¹ * ((a⁻¹)^n * (b⁻¹ * (amp A v w x).re)) = _
  rw [mul_inv, ← inv_pow, ← inv_pow]
  ring

#print axioms normal_contract
#print axioms normal_form

end QuantumLearning.Control
