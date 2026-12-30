import ResetBridgeBurst

/-!
# All earlier endings can be ignored, with the full signal at the last endpoint
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


def multiplier (s : Schedule) (γ : Angle) (j : Fin s.R) :=
  if j = s.terminal then ending s γ else 1

namespace Slots

variable (e : Slots s m)

lemma accum (hγ : ∀ i, m.γ i = γ) (k : Fin (m.L+1)) :
    m.earned e.q k ∈ Set.Icc (0:ℝ) (γ.θ*s.H) := by
  rw [← e.signal hγ]
  exact m.earned_range _ _

lemma alive {k : Fin (m.L+1)} (hk : k ≤ (e.ix s.terminal).castSucc) :
    s.pLast ≤ tailMass e.q k :=
  e.at_end.symm.trans_le (tail_antitone e.law.1 hk)

theorem supports (hγ : ∀ i, m.γ i = γ) (h : Weak s γ) :
    m.Supports e.q (Menu.later (e.ix s.terminal) 1 (ending s γ)) := by
  let u := fun k => rate s γ*(m.earned e.q k)^2
  refine e.law.threshold (u := u) ?_ ?_ ?_ h.ending_range ?_
  · simp [u,Menu.earned_zero]
  · intro k hk
    exact ⟨mul_nonneg h.rate_range.1 (sq_nonneg _),h.reserve (e.alive hk) (e.accum hγ k)⟩
  · intro i hi hc hr
    have he := e.accum hγ i.succ
    rw [Menu.earned_next,hγ i] at he
    unfold u
    rw [Menu.earned_next,hγ i]
    exact h.gain (e.alive (Fin.castSucc_le_castSucc_iff.mpr hi)) (e.accum hγ _) he hc hr
  · unfold u
    rw [e.at_end,e.last_earned,e.signal hγ,ending,sub_sub_cancel,burst,
      mul_left_comm,mul_div_cancel₀ _ h.pos.ne']

lemma multiplier_ix (γ : Angle) (j : Fin s.R) :
    Menu.later (e.ix s.terminal) 1 (ending s γ) (e.ix j) = multiplier s γ j := by
  unfold Menu.later multiplier
  by_cases h : j = s.terminal
  · simp [h]
  · rw [ite_eq_left (e.strict ((terminal_max _ _).lt_of_ne h)),ite_eq_right h]

theorem terminal_pair (hγ : ∀ i, m.γ i = γ) (h : Weak s γ) :
    ∃ p : m.Path, ∀ j, (p.stop (e.ix j)).a = s.q j ∧ (p.stop (e.ix j)).b = s.q j ∧
      (p.stop (e.ix j)).c ≤ s.q j * multiplier s γ j := by
  obtain ⟨p,hp⟩ := e.supports hγ h
  exact ⟨p,fun j => by simpa only [e.at_ix,e.multiplier_ix] using hp (e.ix j)⟩

end Slots
end Endpoint
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Endpoint.Slots.supports
#print axioms QuantumLearning.GatePair.Endpoint.Slots.terminal_pair
