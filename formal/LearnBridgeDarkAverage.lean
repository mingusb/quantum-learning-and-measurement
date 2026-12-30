import LearnBridgeDarkIdentity

/-!
# Equal-width one-cell averaging for the two environments
-/

open Finset Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Control.Counterexample

open Spin Mesh Probe
variable {T t : ℝ} {q p n : ℕ}

def merged (flag : Bool) : Op Space := (1/2:ℝ) • early flag + (1/2:ℝ) • X

theorem mean (hT : 0 < T) (flag : Bool) :
    (model T flag).meanField T (0:Fin 1) 0 = merged flag := by
  have hi : Volterra.Generator ((model T flag).field 0) 1 :=
    ⟨(model T flag).bochner _,(model T flag).bound _⟩
  have h₀ : Set.EqOn ((model T flag).field 0) (fun _ => early flag) (Set.Ico 0 (T/2)) := by
    intro s hs
    simp [model,pulse,Set.piecewise,hs.2]
  have h₁ : Set.EqOn ((model T flag).field 0) (fun _ => (X:Op Space)) (Set.Ico (T/2) T) := by
    intro s hs
    simp [model,pulse,Set.piecewise,not_lt.mpr hs.1]
  have he : cell T (0:Fin 1) = Set.Ico 0 T := by simp [cell,step]
  have hf : T - T/2 = T/2 := by ring
  have hg : T⁻¹ * (T/2) = 1/2 := by field_simp
  rw [Bath.meanField,he,← Set.Ico_union_Ico_eq_Ico (half_pos hT).le (half_le_self hT.le),
    setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
      (Probe.Generator.local_integrable hi _ _) (Probe.Generator.local_integrable hi _ _),
    setIntegral_congr_fun measurableSet_Ico h₀,setIntegral_congr_fun measurableSet_Ico h₁,
    setIntegral_const,setIntegral_const]
  simp only [step,Nat.cast_one,div_one,Measure.real,Real.volume_Ico,sub_zero,hf,
    ENNReal.toReal_ofReal (half_pos hT).le,smul_add,smul_smul,hg]
  rfl

def single (hT : 0 < T) (flag : Bool) := (model T flag).averaged hT 1

theorem field (hT : 0 < T) (flag : Bool) (ht : t ∈ Set.Ico 0 T) :
    (single hT flag).field 0 t = merged flag := by
  refine ((model T flag).stepField_cell hT (i := (0:Fin 1)) ?_ 0).trans (mean hT flag)
  simpa [cell,step] using ht

#print axioms mean
#print axioms field

end QuantumLearning.Control.Counterexample
