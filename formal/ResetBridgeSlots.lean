import ResetBridgeEndpoints

/-!
# Placing an endpoint law in an arbitrary current menu
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


structure Slots (s : Schedule) (m : Menu) where
  ix : Fin s.R → Fin m.L
  duration : ∀ j, (ix j).val + 1 = s.duration j
  allowed : ∀ j, m.allowed (ix j)

namespace Slots

variable (e : Slots s m)

theorem strict : StrictMono e.ix := by
  intro i j h
  have hh := Endpoint.strict s h
  rw [← e.duration,← e.duration] at hh
  exact Nat.lt_of_succ_lt_succ hh

def q (i : Fin m.L) := ∑ j : Fin s.R, if e.ix j = i then s.q j else 0

lemma at_ix (j : Fin s.R) : e.q (e.ix j) = s.q j := by
  simp [q,e.strict.injective.eq_iff]

lemma off_ix {i : Fin m.L} (hi : ∀ j, e.ix j ≠ i) : e.q i = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (hi j)

theorem law : m.Law e.q := by
  refine ⟨fun i => sum_nonneg fun j _ => ite_nonneg (s.mass.positive j) le_rfl,?_,?_⟩
  · unfold q
    rw [sum_comm]
    simpa using s.mass.total
  · exact fun _ hi => e.off_ix fun j h => hi (h ▸ e.allowed j)

theorem tails (i : Fin m.L) : tailMass e.q i.castSucc = survival s i.val := by
  rw [tailMass,survival]
  unfold q
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_eq (b := fun _ => s.q j),← e.duration]
  simp [mem_past]

theorem signal (hγ : ∀ i, m.γ i = γ) : m.signal e.q = γ.θ * s.H := by
  have hb : s.grid.b s.R ≤ m.L := by
    rw [← last,← e.duration]
    exact (e.ix _).isLt
  have he (i) : (m.γ i).θ = γ.θ := by rw [hγ]
  rw [Menu.signal,← sum_survival s hb,sum_range,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [he,e.tails]

theorem last_earned :
    m.earned e.q (e.ix s.terminal).succ = m.signal e.q := by
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  have h : e.ix s.terminal < i := by simpa [mem_past] using hi
  have he : survival s i.val = 0 := by
    refine sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr ?_)
    rw [← e.duration]
    exact Nat.lt_of_le_of_lt (e.strict.monotone (terminal_max s j)) h
  rw [e.tails,he,Real.sqrt_zero,mul_zero]

theorem at_end :
    tailMass e.q (e.ix s.terminal).castSucc = s.pLast := by
  rw [e.tails,survival]
  have h (j : Fin s.R) : (e.ix s.terminal).val < s.duration j ↔ j = s.terminal := by
    rw [← e.duration,Nat.lt_succ_iff,← Fin.le_def,e.strict.le_iff_le]
    exact ⟨fun hj => (terminal_max s j).antisymm hj,fun hj => hj.ge⟩
  simp only [h,sum_ite_eq',mem_univ,ite_true]
  rfl

end Slots
end Endpoint
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Endpoint.Slots.law
#print axioms QuantumLearning.GatePair.Endpoint.Slots.signal
#print axioms QuantumLearning.GatePair.Endpoint.Slots.at_end
