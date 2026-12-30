import ReceiverDecisionDriftColumns

/-!
# Pointwise upper and lower bounds using only integer witnesses
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


open scoped ComplexConjugate

structure Mask where
  dc : Bool
  slope : Bool
  bend : Bool
  other : Bool

def knownOnly : Mask := ⟨false,false,false,false⟩
def foreground : Mask := ⟨false,false,false,true⟩
def offset : Mask := ⟨true,false,false,false⟩
def drift : Mask := ⟨true,true,false,false⟩
def combined : Mask := ⟨true,true,false,true⟩
def curvature : Mask := ⟨true,true,true,true⟩

structure Sample where
  w : ℕ
  t : ℤ
  e : Point
  f : Point
  r : ℕ

def basis (m : Mask) (a : Sample) : Four Point :=
  ⟨if m.dc then realPoint 1 else zero,
   if m.slope then realPoint a.t else zero,
   if m.bend then realPoint (a.t^2) else zero,
   if m.other then a.f else zero⟩

structure Test where
  y : Point
  up : ℕ

structure FitData where
  m : Mask
  b : Four Point
  d : ℕ
  u : ℕ

def residual (m : Mask) (a : Sample) (z : Four ℂ) : ℂ :=
  coord a.e - eval (basis m a) z

def passes (p : FitData) (a : Sample) (g : Test) : Bool :=
  decide (g.y.power ≤ p.u^2) &&
  decide ((minus (scale p.d a.e) (calcI (basis p.m a) p.b)).power ≤ g.up^2) &&
  decide (a.r^2 ≤ a.e.power) && decide (a.e.power ≤ (a.r+1)^2)

theorem fit_bound {p : FitData} {a : Sample} {g : Test} (hd : 0 < p.d)
    (h : passes p a g = true) : (p.d:ℝ) * ‖residual p.m a (trial p.b p.d)‖ ≤ (g.up : ℝ) := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := shorter _ _ h.1.1.2
  rw [coord_minus,coord_scale,eval_trial _ _ _ hd,← mul_sub,norm_mul,Complex.norm_natCast] at hh
  exact hh

theorem base_bound {p : FitData} {a : Sample} {g : Test} (h : passes p a g = true) :
    (a.r:ℝ) ≤ ‖coord a.e‖ ∧ ‖coord a.e‖ ≤ (a.r:ℝ)+1 := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨longer _ _ h.1.2,by simpa using shorter _ _ h.2⟩

theorem support_bound {p : FitData} {a : Sample} {g : Test} (h : passes p a g = true)
    (v : ℂ) : (conj (coord g.y) * v).re ≤ (p.u:ℝ) * ‖v‖ := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right (shorter _ _ h.1.1.1) (norm_nonneg _)

end QuantumLearning.Receiver.Decision.Drift

#print axioms QuantumLearning.Receiver.Decision.Drift.fit_bound
#print axioms QuantumLearning.Receiver.Decision.Drift.base_bound
#print axioms QuantumLearning.Receiver.Decision.Drift.support_bound

