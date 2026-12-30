import DustFieldMotion

/-!
# Derivatives of a finite projected mass quadrupole
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000


variable {ι : Type*} {x : ι → Track}

def collect (s : Finset ι) (m : ι → ℂ) (x : ι → Track)
    (component : ℂ → Track → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, component (m i) (x i) t

theorem sum_deriv (s : Finset ι) (m : ι → ℂ) (h : ∀ i ∈ s, Regular (x i))
    (t : ℝ) :
    HasDerivAt (collect s m x moment) (collect s m x first t) t ∧
    HasDerivAt (collect s m x first) (collect s m x strain t) t ∧
    HasDerivAt (collect s m x strain) (collect s m x third t) t ∧
    HasDerivAt (collect s m x third) (2*collect s m x field t) t := by
  refine ⟨?_,?_,?_,?_⟩
  · exact HasDerivAt.fun_sum (fun i hi => (single (h i hi) (m i) t).1)
  · exact HasDerivAt.fun_sum (fun i hi => (single (h i hi) (m i) t).2.1)
  · exact HasDerivAt.fun_sum (fun i hi => (single (h i hi) (m i) t).2.2.1)
  · rw [collect,Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i hi => (single (h i hi) (m i) t).2.2.2)

theorem radiates (s : Finset ι) (m : ι → ℂ) (h : ∀ i ∈ s, Regular (x i)) :
    Radiates (collect s m x moment) (collect s m x field) :=
  ⟨⟨collect s m x first,collect s m x strain,collect s m x third,sum_deriv s m h⟩⟩

theorem subtract {Q₁ Q₂ E₁ E₂ : ℝ → ℂ} (h : Radiates Q₁ E₁) (g : Radiates Q₂ E₂) :
    Radiates (fun t => Q₁ t-Q₂ t) (fun t => E₁ t-E₂ t) := by
  obtain ⟨a,b,c,h₁⟩ := h.differentiates
  obtain ⟨d,e,f,h₂⟩ := g.differentiates
  refine ⟨⟨fun t => a t-d t,fun t => b t-e t,fun t => c t-f t,fun t => ?_⟩⟩
  rw [mul_sub]
  exact ⟨(h₁ t).1.fun_sub (h₂ t).1,(h₁ t).2.1.fun_sub (h₂ t).2.1,
    (h₁ t).2.2.1.fun_sub (h₂ t).2.2.1,(h₁ t).2.2.2.fun_sub (h₂ t).2.2.2⟩

end QuantumLearning.Receiver.Grain.Field

#print axioms QuantumLearning.Receiver.Grain.Field.sum_deriv
#print axioms QuantumLearning.Receiver.Grain.Field.radiates
#print axioms QuantumLearning.Receiver.Grain.Field.subtract

