import LearnBridgeAverageStability

/-!
# Uniformity over compact families of ordered moments
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {M : X → Device.{u} a} {d : X → X → ℝ}
  {K : Letters q} {J : Letters p}

def UniformSmall (u : ℕ → X → ℝ) :=
  ∀ ε > 0, ∀ᶠ m in atTop, ∀ x, u m x ≤ ε

theorem small_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → X → ℝ)
    (hf : ∀ i, UniformSmall (f i)) :
    UniformSmall (fun m x => ∑ i ∈ S, f i m x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε he
    exact Eventually.of_forall fun _ _ => by simpa using he.le
  | @insert i s hi ih =>
    intro ε he
    filter_upwards [hf i _ (half_pos he), ih _ (half_pos he)] with m hm hh
    intro x
    rw [sum_insert hi]
    exact (add_le_add (hm x) (hh x)).trans_eq (add_halves ε)

theorem uniform_moment (ha : 0 < a) (hT : 0 < T) (hc : CompactMoments ha T M)
    (K : Letters q) (J : Letters p) :
    UniformSmall (fun m x => gap T (M x).bath ((M x).bath.averaged hT m) K J) := by
  intro ε he
  by_cases hn : 1 ≤ q+p
  · have h₁ : 0 < ε/4 := by positivity
    obtain ⟨A,hA⟩ := (compact_iff_covered ha T M).mp hc q p K J _ (by positivity : 0 < ε/8)
    have hu : ∀ᶠ m in atTop, ∀ y ∈ A,
        gap T (M y).bath ((M y).bath.averaged hT m) K J ≤ ε/4 :=
      (eventually_all_finset A).mpr fun y _ => average_single ha hT _ K J h₁
    have hv := step_limit (((q+p).choose 2 : ℝ) * (2*a^(q+p)) * T^(q+p))
    filter_upwards [hu,hv.eventually (gt_mem_nhds h₁),eventually_gt_atTop 0] with m hh hm hp
    intro x
    obtain ⟨y,hy,hxy⟩ := hA x
    refine (average_uniform_pair ha hT hp hn (M x).bath (M y).bath K J).trans ?_
    unfold discrepancy at hxy
    have hx := hh y hy
    change _ / (m:ℝ) < ε/4 at hm
    linarith
  obtain rfl : q = 0 := by omega
  obtain rfl : p = 0 := by omega
  exact Eventually.of_forall fun _ _ => by simpa [gap,moment_empty] using he.le

theorem uniform_partial (ha : 0 < a) (hT : 0 < T) (hc : CompactMoments ha T M) (n : ℕ) :
    UniformSmall (fun m x => partialGap T (M x).bath ((M x).bath.averaged hT m) n) := by
  refine small_sum (range n) (fun i m x =>
    orderGap T (M x).bath ((M x).bath.averaged hT m) (i+1)) ?_
  intro i
  let f := fun q (K : Letters q) (J : Letters (i+1-q)) m x =>
    gap T (M x).bath ((M x).bath.averaged hT m) K J
  exact small_sum (range (i+1+1)) (fun q m x => ∑ K, ∑ J, f q K J m x)
    (fun q => small_sum univ (fun K m x => ∑ J, f q K J m x)
      (fun K => small_sum univ (f q K) (uniform_moment ha hT hc K)))

#print axioms uniform_moment
#print axioms uniform_partial

end QuantumLearning.Control
