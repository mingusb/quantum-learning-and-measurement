import ReceiverSkySpinRun

/-!
# From two uncertain signal families to two opposite arcs
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Set E} {a b : E} {q : ℝ} {N : Submodule ℝ E}

def edge (q : ℝ) := Real.cos (q*(π/2))

theorem edge_range (hq : 0 ≤ q) (ho : q ≤ 1) : 0 ≤ edge q ∧ edge q ≤ 1 := by
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos],
    mul_le_of_le_one_left (by positivity) ho⟩,Real.cos_le_one _⟩

theorem arc_control (ho : q ≤ 1) (hs : supported A B a b N q)
    (hd : 3*(π/2) ≤ rangeOf a b N) :
    ∃ r : E → ℝ, paid r ∧
      (∀ x ∈ A, ∀ z ∈ N, edge q ≤ (tone (2*r (x+z))).re) ∧
      (∀ y ∈ B, ∀ z ∈ N, (tone (2*r (y+z))).re ≤ -edge q) := by
  let D := rangeOf a b N
  let k := (π/2)/D
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hk : 0 ≤ k := by unfold k;positivity
  have hh : 3*k ≤ 1 := by
    rw [show 3*k = 3*(π/2)/D by unfold k;ring]
    exact (div_le_one hp).mpr hd
  have he : k*D = π/2 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨L,hL,hD,h₁,h₂⟩ := hs
  let r (x : E) := k*L.eval (x-a)
  have hc (s : ℝ) (ht : |s| ≤ q/2*D) : edge q ≤ Real.cos (2*(k*s)) := by
    rw [← Real.cos_abs]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos])
    rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have ht' := mul_le_mul_of_nonneg_left ht hk
    linarith only [ht',congrArg (fun x => q*x) he]
  refine ⟨r,?_,?_,?_⟩
  · intro x y
    unfold r
    rw [← mul_sub,abs_mul,abs_of_nonneg hk,← mul_assoc,← map_sub,sub_sub_sub_cancel_right]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (L.bound _)
  · intro x hx z hz
    rw [tone_real,show r (x+z)=k*L.eval (x-a) by
      unfold r;rw [add_sub_right_comm,map_add,hL _ hz,add_zero]]
    exact hc _ (h₁ x hx)
  · intro y hy z hz
    have hh' : r (y+z)=k*L.eval (y-b)+π/2 := by
      unfold r;rw [show y+z-a=y-b+(b-a)+z by abel,map_add,hL _ hz,add_zero,map_add,hD,mul_add,he]
    rw [tone_real,hh',show 2*(k*L.eval (y-b)+π/2) = 2*(k*L.eval (y-b))+π by ring,
      Real.cos_add_pi,neg_le_neg_iff]
    exact hc _ (h₂ y hy)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.edge_range
#print axioms QuantumLearning.Receiver.Decision.Sky.arc_control
