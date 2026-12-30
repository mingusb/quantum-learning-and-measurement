import DustFocusWronskian

/-!
# Velocity gradient, inverse metric and logarithmic area
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)


/-- Select the extended metric attached to the matrix operator norm. -/
scoped instance en : ENormedAddMonoid Mat :=
  (fun (E : Type) [NormedAddCommGroup E] => (inferInstance : ENormedAddMonoid E)) Mat

scoped instance tm : TopologicalSpace.PseudoMetrizableSpace Mat :=
  (fun (E : Type) [NormedAddCommGroup E] =>
    (inferInstance : TopologicalSpace.PseudoMetrizableSpace E)) Mat

scoped instance ce : ContinuousENorm Mat :=
  (fun (E : Type) [NormedAddCommGroup E] => (inferInstance : ContinuousENorm E)) Mat

def axes (s : ℝ) := (p.J s)⁻¹ * ((p.J s)⁻¹)ᵀ
def future (s : ℝ) := ∫ u in s..T, axes p u
def H (s : ℝ) := p.J s * future p s * (p.J s)ᵀ
def areaLog (s : ℝ) := Real.log (p.J s).det

theorem apply_C (h : t ∈ Icc 0 T) : C p t * p.J t = p.V t := by
  unfold C rate
  rw [mul_assoc,cancelL (p.regular t h),mul_one]

theorem initial_C : C p 0 = S := by simp [C,rate,p.speed,p.init]

theorem riccati (h : t ∈ Icc 0 T) : HasDerivAt (C p) (K t-C p t*C p t) t :=
  flow_rate (p.velocity t h) (p.acceleration t h) (p.regular t h)

theorem J_cont : ContinuousOn p.J (Icc 0 T) :=
  continuousOn_of_forall_continuousAt fun _ h => (p.velocity _ h).continuousAt

theorem C_cont : ContinuousOn (C p) (Icc 0 T) :=
  continuousOn_of_forall_continuousAt fun _ h => (riccati p h).continuousAt

theorem log_deriv (h : t ∈ Icc 0 T) : HasDerivAt (areaLog p) (trace (C p t)) t :=
  log_rate (p.velocity t h) (p.regular t h)

theorem log_cont : ContinuousOn (areaLog p) (Icc 0 T) :=
  continuousOn_of_forall_continuousAt fun _ h => (log_deriv p h).continuousAt

theorem axes_cont : ContinuousOn (axes p) (Icc 0 T) := by
  apply continuousOn_of_forall_continuousAt
  intro u hu
  have h := inverse_rate (p.velocity u hu) (p.regular u hu)
  exact (h.fun_mul (trp_rate h)).continuousAt

theorem axes_integral (h : t ∈ Icc 0 T) : IntervalIntegrable (axes p) volume t T :=
  ContinuousOn.intervalIntegrable_of_Icc h.2 ((axes_cont p).mono (Icc_subset_Icc_left h.1))

theorem future_cont (ht : 0 ≤ T) : ContinuousOn (future p) (Icc 0 T) := by
  have ha := axes_integral p (left_mem_Icc.mpr ht)
  have hf := intervalIntegral.continuousOn_primitive_interval' ha right_mem_uIcc
  rw [uIcc_of_le ht] at hf
  unfold future
  simp_rw [intervalIntegral.integral_symm T _]
  exact hf.neg

theorem future_rate (h : t ∈ Ioo 0 T) :
    HasDerivAt (future p) (-axes p t) t := by
  have hc := axes_cont p
  exact intervalIntegral.integral_hasDerivAt_left (axes_integral p (Ioo_subset_Icc_self h))
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t h)
    (hc.continuousAt (Icc_mem_nhds h.1 h.2))

end QuantumLearning.Receiver.Grain.Focus

#print axioms QuantumLearning.Receiver.Grain.Focus.apply_C
#print axioms QuantumLearning.Receiver.Grain.Focus.initial_C
#print axioms QuantumLearning.Receiver.Grain.Focus.riccati
#print axioms QuantumLearning.Receiver.Grain.Focus.J_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.C_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.log_deriv
#print axioms QuantumLearning.Receiver.Grain.Focus.log_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.axes_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.axes_integral
#print axioms QuantumLearning.Receiver.Grain.Focus.future_cont
#print axioms QuantumLearning.Receiver.Grain.Focus.future_rate

