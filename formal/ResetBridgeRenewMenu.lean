import ResetBridgeRenewQuantum
import ResetBridgeLower
open Finset
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.GatePair QuantumLearning.StopBridge.Declared

variable {Ω : Type} [Fintype Ω] {depth : Ω → ℕ} {m k b n : ℕ}
  {L : Set (List ℕ)} {γ : Angle}

def available (m : ℕ) (L : Set (List ℕ)) : Prop := ∃ i : Fin m, (after L (i.val+1)).Nonempty

def menu (γ : Angle) (h : available m L) : Menu where
  L := m
  γ := fun _ => γ
  allowed := fun i => (after L (i.val+1)).Nonempty
  available := h

lemma permitted (hl : Schedules m L) (hi : (after L n).Nonempty) :
    0 < n ∧ n ≤ m ∧ Schedules (m-n) (after L n) := by
  obtain ⟨l,h⟩ := hi
  refine ⟨hl.positive (n::l) h _ List.mem_cons_self,
    hl.le (l := n::l) h List.mem_cons_self,⟨⟨l,h⟩,?_,?_⟩⟩
  · intro t ht
    have he := hl.total (n::t) ht
    rw [List.sum_cons] at he
    omega
  · exact fun t ht i hi => hl.positive (n::t) ht i (List.mem_cons_of_mem _ hi)

lemma active (hl : Schedules m L) (hm : 0 < m) : available m L := by
  obtain ⟨l,h⟩ := hl.nonempty
  cases l with
  | nil => have := hl.total [] h; simp at this; omega
  | cons i l =>
    have hf : (after L i).Nonempty := ⟨l,h⟩
    obtain ⟨hi,hb,_⟩ := permitted hl hf
    refine ⟨⟨i-1,by omega⟩,?_⟩
    simpa only [Nat.sub_add_cancel hi] using hf

def design (γ : Angle) (m : ℕ) (L : Set (List ℕ)) : GatePair.Tree := by
  classical
  exact if h : available m L then
    .node (menu γ h) (fun i : Fin m => design γ (m-(i.val+1)) (after L (i.val+1)))
    else .done
termination_by m
decreasing_by
  exact Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (by omega)

lemma unfold_design (γ : Angle) (ha : available m L) :
    design γ m L = .node (menu γ ha)
      (fun i : Fin m => design γ (m-(i.val+1)) (after L (i.val+1))) := by
  rw [design,dite_eq_left ha]

lemma design_zero (γ : Angle) (L : Set (List ℕ)) : design γ 0 L = .done := by
  have hn : ¬ available 0 L := fun ⟨i,_⟩ => Fin.elim0 i
  rw [design,dite_eq_right hn]

def unitAngle : Angle := ⟨1,by norm_num,by linarith [Real.pi_gt_three]⟩

def F (m : ℕ) (L : Set (List ℕ)) := (design unitAngle m L).info

lemma F_zero (L : Set (List ℕ)) : F 0 L = 0 := by rw [F,design_zero,Tree.info]

lemma F_nonneg (m : ℕ) (L : Set (List ℕ)) : 0 ≤ F m L := Tree.info_nonneg _

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.permitted
#print axioms QuantumLearning.Reset.Renewal.active
#print axioms QuantumLearning.Reset.Renewal.unfold_design
#print axioms QuantumLearning.Reset.Renewal.F_zero
#print axioms QuantumLearning.Reset.Renewal.F_nonneg
