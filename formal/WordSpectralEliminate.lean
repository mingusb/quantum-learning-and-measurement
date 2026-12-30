import WordSpectralDifference

/-!
# An elementary uniqueness argument valid also with repeated real frequencies
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {ι : Type} {s : Finset ι} {x : ι → ℝ} {c : ι → ℂ}

theorem eliminate (h : ∀ t, ∑ i ∈ s, c i * wave (x i) t = 0) (g : ℝ → ℂ) :
    ∑ i ∈ s, c i * g (x i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing c g with
  | empty => simp
  | @insert j s hj ih =>
    let d i := ((x i:ℂ) - x j) * c i
    let q y := (g y - g (x j)) / ((y:ℂ) - x j)
    have hz (t : ℝ) : ∑ i ∈ s, d i * wave (x i) t = 0 := by
      simpa only [d, Finset.sum_insert hj,sub_self,zero_mul,zero_add] using modulate h (x j) t
    have hq : ∑ i ∈ insert j s, d i * q (x i) = 0 := by
      rw [Finset.sum_insert hj,ih hz q]
      simp [d]
    have hs : ∑ i ∈ insert j s, c i = 0 := by simpa [wave_zero] using h 0
    calc
      _ = ∑ i ∈ insert j s, (d i * q (x i) + c i * g (x j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hx : x i = x j
        · simp [d,hx]
        have hn := sub_ne_zero.mpr (Complex.ofReal_injective.ne hx)
        unfold d q
        field_simp
        ring
      _ = 0 := by rw [Finset.sum_add_distrib,hq,← Finset.sum_mul,hs,zero_mul,zero_add]

theorem constant_sum (h : ∀ t, ∑ i ∈ s, c i * wave (x i) t = 1) (g : ℝ → ℂ) :
    ∑ i ∈ s, c i * g (x i) = g 0 := by
  classical
  let y : Option ι → ℝ := fun i => i.elim 0 x
  let d : Option ι → ℂ := fun i => i.elim (-1) c
  let I := insert none (s.image some)
  have he (t : ℝ) : ∑ i ∈ I, d i * wave (y i) t = 0 := by
    simp [I,d,y,Finset.sum_image (Option.some_injective _).injOn,wave_origin,h t]
  have hg := eliminate he g
  simp [I,d,y,Finset.sum_image (Option.some_injective _).injOn] at hg
  exact neg_add_eq_zero.mp hg |>.symm

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.eliminate
#print axioms QuantumLearning.WordSpectral.constant_sum

