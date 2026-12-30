import ReceiverDecisionSignCentered

/-!
# Shifting a common background in opposite directions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Sensor E Bool} {N : Submodule ℝ E} {e : E} {g : ℝ}

def imbalance (R : Sensor E Bool) (e z x : E) :=
  R.law (x+z-e) true - R.law (x+e) true

omit [NormedSpace ℝ E] in
theorem balanced_shift (R : Sensor E Bool) (e z x : E) :
    2*signs R x (e-z) - 2*signs R x e = imbalance R e z x - imbalance R e z (x-z) := by
  unfold signs imbalance
  rw [sub_add_cancel,show x+(e-z)=x-z+e by abel,show x-(e-z)=x+z-e by abel]
  ring

theorem uniform_shift (hc : centered R) (hg : ∀ x ∈ N, g ≤ signs R x e)
    {z : E} (hz : z ∈ N) : g ≤ rise ‖e-z‖ := by
  let S := imbalance R e z '' (N : Set E)
  have hn : S.Nonempty := N.nonempty.image _
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (sub_le_self _ ((R.normalized _).1 true)).trans ((R.normalized _).le_one true)
  have he : sSup S ≤ sSup S + 2*(rise ‖e-z‖ - g) := by
    apply csSup_le hn
    rintro _ ⟨x,hx,rfl⟩
    have hu : imbalance R e z (x-z) ≤ sSup S := le_csSup hb ⟨_,N.sub_mem hx hz,rfl⟩
    linarith only [hu,balanced_shift R e z x,hc x (e-z),hg x hx]
  linarith only [he]

theorem sign_upper (hc : centered R) (hg : ∀ x ∈ N, g ≤ signs R x e) :
    g ≤ Real.sin (separation e N)^2 := by
  have h : Continuous rise := by unfold rise clip; fun_prop
  let a := Metric.infDist e (N : Set E)
  change g ≤ rise a
  apply ge_of_tendsto (h.continuousWithinAt (s:=Ioi a) (x:=a))
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨z,hz,hl⟩ := (Metric.infDist_lt_iff N.nonempty).mp (show a < r from hr)
  rw [dist_eq_norm] at hl
  exact (uniform_shift hc hg hz).trans (rise_le (norm_nonneg _) hl.le)

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.balanced_shift
#print axioms QuantumLearning.Receiver.Decision.uniform_shift
#print axioms QuantumLearning.Receiver.Decision.sign_upper

