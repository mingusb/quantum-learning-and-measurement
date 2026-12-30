import ReceiverSkySphere

/-!
# The exact transverse trajectory and the two signed probabilities determine one another
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

variable {e p p' : ℝ} {x y u v : ℝ → ℂ}

theorem wave_equal {t : ℝ} (h : (solar e p).incident t = (solar e p').incident t) :
    record (middle e p) = record (middle e p') := by
  rw [Orbit.retarded,Orbit.retarded] at h
  have ha : 0 < amplitude := lt_of_lt_of_le (by norm_num) amplitude_limits.1
  have ha' : (amplitude:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have eq : Orbit.harmonic aspect ((solar e p).angle t) =
      Orbit.harmonic aspect ((solar e p').angle t) := mul_left_cancel₀ ha' h
  have hc := congrArg Complex.re eq
  have hs := congrArg Complex.im eq
  simp only [Orbit.harmonic] at hc hs
  have he := mul_left_cancel₀ (by positivity : 1+aspect^2 ≠ 0) hc
  have hn : aspect ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) source_aspect.1)
  have hf := mul_left_cancel₀ (by positivity : 2*aspect ≠ 0) hs
  have hφ (r : ℝ) : middle e r = 2*(solar e r).angle t + 2*rate*(50000-t) := by
    simp only [middle,solar,Orbit.angle]
    ring
  funext i
  simp only [record,first,second,hφ,Real.cos_add,Real.sin_add,he,hf]

theorem record_imp_wave (h : record (middle e p) = record (middle e p')) :
    (solar e p).incident = (solar e p').incident := by
  let d : Direction := ⟨aspect,source_aspect.2.trans (by norm_num),0,1,norm_one⟩
  funext t
  have a := all_directions e d p p' h t
  simpa only [pattern,d,atDirection,sub_zero,one_mul,solar] using a

theorem path_imp_record {B : ℝ → ℂ → ℂ → ℂ} {F : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hx : x 0 ≠ 0)
    (h : Trajectory B (F+(solar e p).incident) T x v)
    (g : Trajectory B (F+(solar e p').incident) T y u)
    (he : EqOn x y (Icc 0 T)) :
    record (middle e p) = record (middle e p') := by
  have hne : ∀ᶠ s in 𝓝[>] (0:ℝ), x s ≠ 0 :=
    ((h.position 0 (left_mem_Icc.mpr hT.le)).continuousAt.eventually_ne hx).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,ht,hx'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hT)).and hne).exists
  apply wave_equal (t:=t)
  by_contra hbad
  obtain ⟨a,ha,hsep⟩ := earlier_motion h g ht hx'
    (show (F+(solar e p).incident) t ≠ (F+(solar e p').incident) t by
      simpa only [Pi.add_apply,ne_eq,add_right_inj] using hbad)
  obtain ⟨s,hs,hs'⟩ := exists_between ha.2
  exact hsep s ⟨hs,hs'⟩ (he ⟨ha.1.trans hs.le,hs'.le.trans ht.2⟩)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.wave_equal
#print axioms QuantumLearning.Receiver.Decision.Sky.record_imp_wave
#print axioms QuantumLearning.Receiver.Decision.Sky.path_imp_record

