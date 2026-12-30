import ReceiverJacobiContribution

/-!
# Enclosure of the total slope change for a partition
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


def acceptedAll : List Limits → List (List Frame) → Bool
  | [], [] => true
  | z::zs, fs::ls => checkOne z fs && acceptedAll zs ls
  | _, _ => false

def sumAll (f : Row → Limits → ℝ) (rs : List Row) (zs : List Limits) :=
  (List.zipWith f rs zs).sum

variable {w : Fit} {rs : List Row} {ls : List (List Frame)} {v : ℝ} {zs : List Limits}

theorem offset_bounds (hw : Window storeFit.center storedRadius w)
    (hc : acceptedAll zs ls = true)
    (h : List.Forall₂ (Envelope w) rs (grouped (experiment v ls))) :
    sumAll lo rs zs * reference^2 ≤ offset w (experiment v ls) ∧
    offset w (experiment v ls) ≤ sumAll hi rs zs * reference^2 := by
  induction ls generalizing rs zs with
  | nil =>
    cases h
    simp [sumAll,offset,experiment]
  | cons fs ls ih =>
    cases zs with
    | nil => simp [acceptedAll] at hc
    | cons z zs =>
      simp only [acceptedAll,Bool.and_eq_true] at hc
      cases h with
      | @cons r _ rs _ ha hb =>
        obtain ⟨a,b⟩ := block_gain (v:=v) hw hc.1 ha
        obtain ⟨c,d⟩ := ih hc.2 hb
        have hh : offset w (experiment v (fs::ls)) =
            gain w (series v fs) + offset w (experiment v ls) := rfl
        rw [hh,sumAll,sumAll,List.zipWith_cons_cons,List.zipWith_cons_cons,List.sum_cons,
          List.sum_cons,add_mul,add_mul]
        exact ⟨add_le_add a c,add_le_add b d⟩

end QuantumLearning.Receiver.Robust.Jacobi

#print axioms QuantumLearning.Receiver.Robust.Jacobi.offset_bounds

