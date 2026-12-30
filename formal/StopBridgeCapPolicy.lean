import StopBridgeCapStock
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace CoherenceLimit
open Budget
variable {d : Choices} {u : ℕ → Tree} {w : ℕ → ℝ} {v : ℝ}


def control (L : ℕ) : Policy ℕ where
  rule n _ := packed (rule L n)
  next n i := n - i

lemma child_stock (hl : 0 < L) (ht : Stock (stock L m) (.node d u)) (hi : i ∈ d.set) :
    Stock (stock L (m-i)) (u i) := by
  have hh := ht.child hi
  rwa [stock_erase hl (ht.available.mp hi)] at hh

lemma node_positive (ht : Stock (stock L m) (.node d u)) : 0 < m :=
  (d.positive _ d.last_mem).trans_le (stock_whole ht).limit

lemma node_support (ht : Stock (stock L m) (.node d u)) :
    Supported L d (rule L m) :=
  fun _ _ hp => ht.available.mpr (rule_support (node_positive ht) hp)

lemma control_valid (hl : 0 < L) (ht : Stock (stock L m) t) :
    (control L).valid t m := by
  induction t generalizing m with
  | endRun => exact True.intro
  | node d u ih =>
    rw [Policy.valid]
    exact ⟨(node_support ht).weights (stock_bounded hl ht).last
      (rule_law hl (node_positive ht)).toIsLaw,
      fun i hi => ih _ (child_stock hl ht hi)⟩

theorem control_value (hl : 0 < L) (ht : Stock (stock L m) t) :
    (control L).value t m = StopCap.stopped L m := by
  induction t generalizing m with
  | endRun =>
    have he : m = 0 := (stock_whole ht [] (by simp [Tree.allowed])).symm
    rw [Policy.value,he,StopCap.stopped_zero]
  | node d u ih =>
    have hp := node_positive ht
    have hw := (rule_law hl hp).toIsLaw
    have ha := node_support ht
    have hh := (stock_bounded hl ht).last
    have he (i) (hi : i ∈ d.set) :
        (control L).rule m d i * (control L).value (u i) ((control L).next m i) =
        packed (rule L m) i * StopCap.stopped L (m-i) :=
      congrArg (packed (rule L m) i * ·) (ih i (child_stock hl ht hi))
    rw [Policy.value,sum_congr rfl he,ha.sum hh hw (fun i => StopCap.stopped L (m-i)),
      ← reward_extend (fun _ hi => d.le_last hi) _ hh]
    rw [show (control L).rule m d = packed (rule L m) from rfl,ha.reward hh hw]
    exact rule_step hl hp

theorem optimal_filter (hl : 0 < L) (ht : Stock (stock L m) t) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ) (record : Ω → List ℕ),
      (control L).Runs t m P ∧ QubitTree t.layout P ∧ Physical t.layout P ∧
      (∀ z, (record z : Multiset ℕ) = stock L m) ∧
      StopFilter.information (observe 1 P) = StopCap.stopped L m ∧
      StopFilter.information (observe 1 P) = t.stopped := by
  obtain ⟨Ω,f,P,hp⟩ := Policy.realizes (control_valid hl ht)
  obtain ⟨record,hr,_⟩ := hp.decode
  refine ⟨Ω,f,P,record,hp,hp.qubit,hp.qubit.physical,fun z => (ht _).mp (hr z),?_⟩
  rw [hp.information,control_value hl ht,(stock_exact hl ht).1]
  exact ⟨rfl,rfl⟩

#print axioms control_valid
#print axioms control_value
#print axioms optimal_filter
end CoherenceLimit
end QuantumLearning.StopBridge.Prices
