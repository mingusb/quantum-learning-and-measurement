import DustCubic

/-!
# Impulse across a shared endpoint of consecutive panels
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def carried (ps : List Panel) (z : Point) (t : ℝ) :=
    pair z + (6:ℝ) • impulse (wave ps) t

theorem carried_cont {ps : List Panel} (h : Joined ps) (z : Point) :
    Continuous (carried ps z) :=
  by
    have hc := impulse_cont (continuous_wave h)
    unfold carried
    fun_prop

theorem initial_panel (p : Panel) (ps : List Panel) (z : Point)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    carried (p::ps) z t = accumulated z p t := by
  have he : (∫ s in (0:ℝ)..t, (6:ℝ) • wave (p::ps) s) =
      ∫ s in (0:ℝ)..t, (6:ℝ) • arc p s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    simp only [wave,ite_eq_left (hs.2.trans ht.2)]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := accumulated z p) (f' := fun s => (6:ℝ) • arc p s)
    (a := 0) (b := t) (fun s _ => accumulated_rate z p s)
    ((show Continuous (fun s => (6:ℝ) • arc p s) by
      have hc := arc_continuous p
      fun_prop).intervalIntegrable _ _)
  rw [carried,impulse,← intervalIntegral.integral_smul,he,hi,start,add_sub_cancel]

theorem impulse_next {p : Panel} {ps : List Panel} (h : Joined (p::ps))
    (hn : ps ≠ []) {t : ℝ} (ht : 0 ≤ t) :
    impulse (wave (p::ps)) (1+t) =
    impulse (wave (p::ps)) 1 + impulse (wave ps) t := by
  have hc := continuous_wave h
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 (1+t))
  unfold impulse
  rw [← hs]
  congr 1
  have hu := intervalIntegral.integral_comp_add_left (a := 0) (b := t) (wave (p::ps)) 1
  rw [add_zero] at hu
  rw [← hu]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact fun _ hs => wave_tail h hn hs.1

theorem carry {p : Panel} {ps : List Panel} (z : Point) (h : Joined (p::ps))
    (hn : ps ≠ []) {t : ℝ} (ht : 0 ≤ t) :
    carried (p::ps) z (1+t) = carried ps (advancePoint z p) t := by
  have hh := initial_panel p ps z (right_mem_Icc.mpr zero_le_one)
  rw [end_point] at hh
  rw [carried,impulse_next h hn ht,smul_add,← add_assoc,← carried,hh,carried]

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.carried_cont
#print axioms QuantumLearning.Receiver.Grain.initial_panel
#print axioms QuantumLearning.Receiver.Grain.impulse_next
#print axioms QuantumLearning.Receiver.Grain.carry

