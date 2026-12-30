import ReceiverDecisionThreshold

/-!
# Integer arithmetic for tidal samples and their dual vectors
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


open scoped ComplexConjugate

def zero : Point := ⟨0,0⟩
def realPoint (i : ℤ) : Point := ⟨i,0⟩
def plus (p q : Point) : Point := ⟨p.x+q.x,p.y+q.y⟩
def minus (p q : Point) : Point := ⟨p.x-q.x,p.y-q.y⟩
def times (p q : Point) : Point := ⟨p.x*q.x-p.y*q.y,p.x*q.y+p.y*q.x⟩
def scale (w : ℕ) (p : Point) : Point := ⟨w*p.x,w*p.y⟩
def starP (p : Point) : Point := ⟨p.x,-p.y⟩

@[simp] theorem coord_zero : coord zero = 0 := by apply Complex.ext <;> simp [coord,zero]
@[simp] theorem coord_real (i : ℤ) : coord (realPoint i) = i := by apply Complex.ext <;> simp [coord,realPoint]
@[simp] theorem coord_plus (p q : Point) : coord (plus p q) = coord p + coord q := by
  apply Complex.ext <;> simp [coord,plus]
@[simp] theorem coord_minus (p q : Point) : coord (minus p q) = coord p - coord q := by
  apply Complex.ext <;> simp [coord,minus]
@[simp] theorem coord_times (p q : Point) : coord (times p q) = coord p * coord q := by
  apply Complex.ext <;> simp [coord,times]
@[simp] theorem coord_scale (w : ℕ) (p : Point) : coord (scale w p) = w * coord p := by
  apply Complex.ext <;> simp [coord,scale]
@[simp] theorem coord_star (p : Point) : coord (starP p) = conj (coord p) := by
  apply Complex.ext <;> simp [coord,starP]

theorem power_norm (p : Point) : ‖coord p‖ = Real.sqrt p.power := by
  simpa only [sub_zero,Complex.zero_re,Complex.zero_im,length_zero,Point.amplitude]
    using point_length p 0

theorem shorter (p : Point) (r : ℕ) (h : p.power ≤ r^2) : ‖coord p‖ ≤ (r : ℝ) := by
  rw [power_norm,Real.sqrt_le_iff]
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast h⟩

theorem longer (p : Point) (r : ℕ) (h : r^2 ≤ p.power) : (r : ℝ) ≤ ‖coord p‖ := by
  rw [power_norm]
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast h)

end QuantumLearning.Receiver.Decision.Drift

#print axioms QuantumLearning.Receiver.Decision.Drift.power_norm
#print axioms QuantumLearning.Receiver.Decision.Drift.shorter
#print axioms QuantumLearning.Receiver.Decision.Drift.longer

