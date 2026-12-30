import ReceiverSkyFiveLimit

/-!
# A sample lower bound with unknown complex stellar amplitudes and quadratic drift
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

abbrev SourceBook (n : ℕ) := (Fin n → ℂ) × (Fin 3 → ℂ)

section
variable {n : ℕ} {ι : Type}

/-- If all the stellar amplitudes can be recovered, and the available
readings detect all three polynomial coefficients, the entire parameter
vector is determined. No linearity of the recovery rule is assumed. -/
theorem recover_injective (L : SourceBook n →ₗ[ℂ] (ι → ℂ))
    (drift : Function.Injective (fun c => L (0,c)))
    (recover : ∀ a b, L a = L b → a.1 = b.1) : Function.Injective L := by
  intro a b hab
  have h := recover a b hab
  apply Prod.ext h
  apply drift
  change L (0,a.2) = L (0,b.2)
  have ha : (0,a.2) = a - (a.1,0) := by ext <;> simp
  have hb : (0,b.2) = b - (b.1,0) := by ext <;> simp
  rw [ha,hb,map_sub,map_sub,hab,h]

variable [Fintype ι]

theorem readings_lower_bound (L : SourceBook n →ₗ[ℂ] (ι → ℂ))
    (drift : Function.Injective (fun c => L (0,c)))
    (recover : ∀ a b, L a = L b → a.1 = b.1) : n+3 ≤ Fintype.card ι := by
  have h := LinearMap.finrank_le_finrank_of_injective (recover_injective L drift recover)
  simpa [SourceBook,Module.finrank_prod] using h

theorem ambiguous_if_short (L : SourceBook n →ₗ[ℂ] (ι → ℂ))
    (drift : Function.Injective (fun c => L (0,c)))
    (short : Fintype.card ι < n+3) :
    ∃ a b, L a = L b ∧ a.1 ≠ b.1 := by
  by_contra! h
  exact (not_le_of_gt short) (readings_lower_bound L drift h)
end

def gridSlot : Fin 15 → Times :=
  ![((99,2),false),
    ((86,0),false),
    ((72,0),false),
    ((58,0),false),
    ((44,0),false),
    ((30,0),false),
    ((16,0),false),
    ((2,0),false),
    ((12,0),true),
    ((26,0),true),
    ((40,0),true),
    ((54,0),true),
    ((68,0),true),
    ((82,0),true),
    ((96,0),true)]

theorem grid_time (i : Fin 15) : sampleTime (gridSlot i) = 7000*i.val := by
  fin_cases i <;> norm_num [gridSlot,sampleTime,delay]

theorem grid_weight (i : Fin 15) : mult (gridSlot i).1 = 1 := by
  fin_cases i <;> norm_num [gridSlot,mult]

theorem grid_injective : Function.Injective gridSlot := by
  intro i j h
  have e := congrArg sampleTime h
  rw [grid_time,grid_time,mul_right_inj' (by norm_num : (7000:ℝ) ≠ 0)] at e
  exact Fin.ext (by exact_mod_cast e)

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.recover_injective
#print axioms QuantumLearning.Receiver.Decision.Sky.readings_lower_bound
#print axioms QuantumLearning.Receiver.Decision.Sky.ambiguous_if_short
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_time
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_weight
#print axioms QuantumLearning.Receiver.Decision.Sky.grid_injective
