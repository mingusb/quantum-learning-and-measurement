import ReceiverSkyFourCorners

/-!
# A class closed under branching, classical randomization and fresh phase readouts
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

/-- A sum of products. The weights need not be separately normalized.
Normalizing the entire record will be enough. -/
inductive written : ℕ → (ℂ → ℝ) → Prop
  | base : written 0 (fun _ => 1)
  | take {n f} (h : written n f) (u : ℂ) (hu : ‖u‖=1) :
      written (n+1) (fun z => f z*fringeTerm u z)
  | scale {n f} (h : written n f) (c : ℝ) (hc : 0 ≤ c) :
      written n (fun z => c*f z)
  | add {n f g} (h : written n f) (t : written n g) :
      written n (fun z => f z+g z)

def weigh (P : ℂ → ℝ) := P 0+2*(P 1+P (-1))+(P Complex.I+P (-Complex.I))
def certifiedPath (P : ℂ → ℝ) := Real.sqrt 14*|folded P corner| ≤ weigh P

theorem combined_path {P Q : ℂ → ℝ} (h : certifiedPath P) (g : certifiedPath Q) :
    certifiedPath (fun z => P z + Q z) := by
  have ht : folded (fun z => P z+Q z) corner = folded P corner+folded Q corner := by
    unfold folded;ring
  unfold certifiedPath at *
  rw [ht]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg 14)).trans ?_
  rw [mul_add]
  refine (add_le_add h g).trans_eq ?_
  unfold weigh;ring

theorem scaled_path {P : ℂ → ℝ} (h : certifiedPath P) {c : ℝ} (hc : 0 ≤ c) :
    certifiedPath (fun z => c*P z) := by
  have ht : folded (fun z => c*P z) corner = c*folded P corner := by
    unfold folded;ring
  unfold certifiedPath at *
  rw [ht,abs_mul,abs_of_nonneg hc,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h hc).trans_eq ?_
  unfold weigh;ring

def validExtension (n : ℕ) (P : ℂ → ℝ) : Prop := match n with
  | 0 => ∀ u v w : ℂ, ‖u‖=1 → ‖v‖=1 → ‖w‖=1 →
      certifiedPath (fun z => P z*fringeTerm u z*fringeTerm v z*fringeTerm w z)
  | 1 => ∀ v w : ℂ, ‖v‖=1 → ‖w‖=1 →
      certifiedPath (fun z => P z*fringeTerm v z*fringeTerm w z)
  | 2 => ∀ w : ℂ, ‖w‖=1 → certifiedPath (fun z => P z*fringeTerm w z)
  | 3 => certifiedPath P
  | _ => True

theorem all_paths {n P} (h : written n P) : validExtension n P := by
  induction h with
  | base =>
    intro u v w hu hv hw
    have hm := leaf_majorant hu hv hw
    simp only [one_mul]
    change certifiedPath (likelihood u v w)
    unfold certifiedPath weigh
    rw [show likelihood u v w 0 = 1 by simp [likelihood,fringeTerm]]
    exact hm
  | @take n f _ u hu ih =>
    match n with
    | 0 => exact fun v w hv hw => ih u v w hu hv hw
    | 1 => exact fun w hw => ih u w hu hw
    | 2 => exact ih u hu
    | _+3 => exact True.intro
  | @scale n f _ c hc ih =>
    match n with
    | 0 =>
      intro u v w hu hv hw
      simpa only [mul_assoc] using scaled_path (ih u v w hu hv hw) hc
    | 1 =>
      intro v w hv hw
      simpa only [mul_assoc] using scaled_path (ih v w hv hw) hc
    | 2 =>
      intro w hw
      simpa only [mul_assoc] using scaled_path (ih w hw) hc
    | 3 => exact scaled_path ih hc
    | _+4 => exact True.intro
  | @add n f g _ _ ih ig =>
    match n with
    | 0 =>
      intro u v w hu hv hw
      simpa only [add_mul] using combined_path (ih u v w hu hv hw) (ig u v w hu hv hw)
    | 1 =>
      intro v w hv hw
      simpa only [add_mul] using combined_path (ih v w hv hw) (ig v w hv hw)
    | 2 =>
      intro w hw
      simpa only [add_mul] using combined_path (ih w hw) (ig w hw)
    | 3 => exact combined_path ih ig
    | _+4 => exact True.intro

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.combined_path
#print axioms QuantumLearning.Receiver.Decision.Sky.scaled_path
#print axioms QuantumLearning.Receiver.Decision.Sky.all_paths
