import DustGradient

/-!
# A smooth positive effect of contact with a negative net change in capture
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

def variation : ℝ := 1/10^33

theorem east_threshold (hr : 0 < r) :
    64*(newly r-missed r)/(stretch-1) ∈ Ioo (7327631117/10^43) (7327631118/10^43) := by
  obtain ⟨_,_,_,_,_,hl,hu⟩ := impact_result hr
  obtain ⟨a,b⟩ := stretch_bounds
  have hp : 0 < stretch-1 := lt_trans (by norm_num) a
  rw [mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [a,b,hl,hu]

theorem quadratic_reversal (hr : 0 < r) (hc : IntegrableOn c (impact r)) :
    change r c (eastLaw r variation) ∈
      Ioo (-11199621066/10^79) (-11199621065/10^79) := by
  obtain ⟨_,_,_,_,_,hl,hu⟩ := impact_result hr
  obtain ⟨a,b⟩ := stretch_bounds
  rw [east_change hr hc,variation]
  constructor <;> linarith only [a,b,hl,hu]

theorem smooth_opposite (hr : 0 < r) :
    let z : ℂ → ℝ := fun _ => 0
    let f := eastLaw r variation
    ContDiff ℝ ⊤ f ∧ f ∈ permitted r (1-variation) 1 ∧
    0 < change r z (fun _ => 1) ∧ change r z f < 0 := by
  have hc := const_integral r 0
  have hv : 0 < variation := by norm_num [variation]
  refine ⟨east_smooth _ _,east_permitted hr hv.le,?_,?_⟩
  · rw [constant_difference hr hc,one_mul]
    exact sub_pos.mpr (counts_sign hr).2.2
  · exact (quadratic_reversal hr hc).2.trans (by norm_num)

end QuantumLearning.Receiver.Grain.Population

#print axioms QuantumLearning.Receiver.Grain.Population.east_threshold
#print axioms QuantumLearning.Receiver.Grain.Population.quadratic_reversal
#print axioms QuantumLearning.Receiver.Grain.Population.smooth_opposite

