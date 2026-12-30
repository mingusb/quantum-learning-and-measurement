import ReceiverDecisionDriftEarth
import ReceiverDecisionFamilyMinimax

/-!
# A few samples give a lower bound for every uniform approximation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def selectRows (xs : List Sample) (ids : List (ℕ × ℕ)) : List Sample :=
  ids.filterMap fun h => xs[h.1]?.map fun a => {a with w := h.2}

def total (xs : List Sample) : ℕ := (xs.map Sample.w).sum

def Fits (m : Mask) (xs : List Sample) (z : Four ℂ) (M : ℝ) : Prop :=
  ∀ a ∈ xs, ‖residual m a z‖ ≤ M

variable {xs : List Sample} {m : Mask} {z : Four ℂ} {M : ℝ}

theorem restricted (h : Fits m xs z M) (ids : List (ℕ × ℕ)) :
    Fits m (selectRows xs ids) z M := by
  intro a ha
  obtain ⟨⟨i,w⟩,_,hi⟩ := List.mem_filterMap.mp ha
  simp only [Option.map_eq_some_iff] at hi
  obtain ⟨b,hb,rfl⟩ := hi
  exact h b (List.mem_of_getElem? hb)

theorem cap_sum (h : Fits m xs z M) :
    cost m xs z ≤ (total xs:ℝ)*M := by
  induction xs with
  | nil => simp [cost,total]
  | cons a xs ih =>
    have hh : Fits m xs z M := fun b hb => h b (List.mem_cons_of_mem a hb)
    have hv := h a (List.mem_cons_self ..)
    simp only [cost,total,List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)) (ih hh)

def err (p : FitData) (a : Sample) :=
  minus (scale p.d a.e) (calcI (basis p.m a) p.b)

def attest (p : FitData) (xs : List Sample) := run p xs (xs.map fun a => ⟨err p a,p.u⟩)

def fitsAll (p : FitData) (xs : List Sample) :=
  xs.all fun a => decide ((err p a).power ≤ p.u^2)

theorem fits_upper {p : FitData} (hd : 0 < p.d) (h : fitsAll p xs = true) :
    Fits p.m xs (trial p.b p.d) ((p.u:ℝ)/p.d) := by
  intro a ha
  have ht := shorter (err p a) p.u (of_decide_eq_true ((List.all_eq_true.mp h) _ ha))
  rw [err,coord_minus,coord_scale,eval_trial _ _ _ hd,← mul_sub,norm_mul,Complex.norm_natCast] at ht
  rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < p.d),mul_comm]
  exact ht

end QuantumLearning.Receiver.Decision.Drift.Cutoff

#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.restricted
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.cap_sum
#print axioms QuantumLearning.Receiver.Decision.Drift.Cutoff.fits_upper

