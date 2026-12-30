import ResetBridgeRenewBudget
open Finset
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.GatePair QuantumLearning.StopBridge.Declared

variable {Ω : Type} [Fintype Ω] {depth : Ω → ℕ} {m k b n : ℕ}
  {L : Set (List ℕ)} {γ : Angle}

def coarsen (m : ℕ) (p : Ω → ℝ) (depth : Ω → ℕ) (i : Fin m) :=
  ∑ z, if depth z = duration i then p z else 0

lemma coarsen_sum (p : Ω → ℝ) (hd : ∀ z, 0 < depth z) (hm : ∀ z, depth z ≤ m)
    (g : ℕ → ℝ) :
    ∑ i : Fin m, coarsen m p depth i * g (duration i) = ∑ z, p z * g (depth z) := by
  unfold coarsen
  simp only [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  let i : Fin m := ⟨depth z - 1, by have := hd z; have := hm z; omega⟩
  have hi : duration i = depth z := Nat.sub_add_cancel (hd z)
  rw [sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    have he : depth z ≠ duration j := by
      intro ht
      apply hj
      exact Fin.ext (Nat.add_right_cancel (ht.symm.trans hi.symm))
    rw [ite_eq_right he,zero_mul]
  · simp

lemma coarsen_gain (p : Ω → ℝ) (hd : ∀ z, 0 < depth z) (hm : ∀ z, depth z ≤ m) :
    gain (coarsen m p depth) duration m = gain p depth m := by
  refine sum_congr rfl fun j _ => congrArg Real.sqrt ?_
  simpa only [survival,mul_ite,mul_one,mul_zero] using
    coarsen_sum p hd hm (fun i => if j < i then 1 else 0)

lemma coarsen_choice {p : Ω → ℝ} (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hd : ∀ z, 0 < depth z) (hm : ∀ z, depth z ≤ m)
    (hl : ∀ z, (after L (depth z)).Nonempty) : Choice L (coarsen m p depth) := by
  refine ⟨fun i => sum_nonneg fun z _ => ?_,?_,?_⟩
  · split
    · exact hp z
    · exact le_rfl
  · simpa only [mul_one,ht] using coarsen_sum p hd hm (fun _ => 1)
  intro i hi
  refine sum_eq_zero fun z _ => ite_eq_right ?_
  exact fun he => hi (he ▸ hl z)

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.coarsen_sum
#print axioms QuantumLearning.Reset.Renewal.coarsen_gain
#print axioms QuantumLearning.Reset.Renewal.coarsen_choice
