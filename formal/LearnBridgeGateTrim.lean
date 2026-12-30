import LearnBridgeGateLarge
import LearnBridgeDarkStages

/-!
# Removing repeated clipped logarithms including the two-point band
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0:ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}

structure Trim (x : ℝ) (N L : ℕ) : Prop where
  size : 2 ≤ x
  count : L ≤ N
  first : Info.depth (L+1) x = Info.depth (N+1) x
  reduced : ∀ i ≤ L, 1 < Info.depth i x

theorem trim (hx : 2 ≤ x) (N : ℕ) : ∃ L, Trim x N L := by
  have hx' : 1 < x := by linarith
  let he := Info.depth_eventually hx'.le
  let q := Nat.find he
  have hq : Info.depth q x = 1 := Nat.find_spec he
  have hh : q ≠ 0 := fun h => hx'.ne (by rw [h,Info.depth] at hq; exact hq.symm)
  refine ⟨min N (q-1),hx,min_le_left _ _,?_,?_⟩
  · rcases le_total N (q-1) with h | h
    · rw [min_eq_left h]
    rw [min_eq_right h,show q-1+1=q by omega,hq]
    exact le_antisymm (Info.depth_one _ hx'.le)
      ((Info.depth_decreases hx'.le (by omega : q ≤ N+1)).trans_eq hq)
  intro i hi
  have hl : i < q := by omega
  exact lt_of_le_of_ne (Info.depth_one i hx'.le) (Ne.symm (Nat.find_min he hl))

theorem Trim.adapt (hl : Trim x N L) : Ladder x L L :=
  ⟨by linarith [hl.size],le_rfl,id,rfl,fun i h => hl.reduced i h.le⟩

def step (x : ℝ) (L i : ℕ) := Info.depth (L+1-i) x

theorem Trim.beginning (hl : Trim x N L) :
    step x L 0 = Info.depth (N+1) x := by rw [step,Nat.sub_zero,hl.first]

theorem ending (x : ℝ) (L : ℕ) : step x L L = max 1 (Real.log x) := by
  rw [step,show L+1-L=1 by omega,Info.depth,Info.depth]

theorem Trim.next (hl : Trim x N L) (hi : i < L) :
    step x L (i+1) ≤ Real.exp (step x L i) := by
  have hh := hl.adapt.next hi
  rw [rung,rung,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hh
  exact le_of_mul_le_mul_left hh (by norm_num : (0:ℝ) < 4)

theorem Trim.advance (hl : Trim x N L) (hi : i < L) (hi' : 0 < i) :
    step x L i = Real.log (step x L (i+1)) := by
  have he := hl.reduced (L+1-i) (by omega)
  rw [step,step,show L+1-(i+1)=L-i by omega]
  rw [show L+1-i=L-i+1 by omega,Info.depth] at he ⊢
  exact max_eq_right ((lt_max_iff.mp he).resolve_left (lt_irrefl _)).le

theorem Trim.linear (hl : Trim x N L) (hi : i ≤ L) :
    (i:ℝ)+1 ≤ 4 * step x L i := hl.adapt.linear hi

#print axioms trim
#print axioms Trim.advance

end Gate
end Dark
end QuantumLearning.Stationary
