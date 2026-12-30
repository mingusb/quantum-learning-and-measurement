import OrderExtend

/-!
# The original independent product domain has exactly the same attainable laws
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open Metrology
variable {Ω k : Type} [Fintype Ω] [Fintype k] [DecidableEq k]

theorem recover_cut {E : Ω → CM} {B : Matrix k Ix ℂ} {M : Ω → Mat k}
    (h : Observable M) (e : ∀ y, Bᴴ * M y * B = E y) {D : Matrix k Triple ℂ}
    (c : D * copyBasis Ix = B) (q : NormalOnChannels (Dᴴ * D)) :
    ∃ H, FullTest H ∧ (fun i => cut (H i)) = E ∧ ∑ i, H i = Dᴴ * D := by
  let H := fun i => Dᴴ * M i * D
  have t : ∑ i, H i = Dᴴ * D := by
    simp only [H,← Matrix.sum_mul,← Matrix.mul_sum,h.2,Matrix.mul_one]
  refine ⟨H,⟨fun i => (h.1 i).conjTranspose_mul_mul_same D,t.symm ▸ q⟩,?_,t⟩
  funext i
  simp only [cut,H,← e, ← c, conjTranspose_mul, Matrix.mul_assoc]

theorem two_lifted {E : Ω → CM} (h : Circuit TwoOrders E) :
    ∃ H, FullTest H ∧ (fun i => cut (H i)) = E := by
  obtain ⟨B,M,hB,hM,e⟩ := h
  obtain ⟨D,c,n⟩ := lift_two hB
  obtain ⟨H,p,g,_⟩ := recover_cut hM e c n
  exact ⟨H,p,g⟩

def allValues (S : Mat Triple → Prop) := {p : ℝ | ∃ (m : ℕ) (H : Fin m → Mat Triple),
    FullTest H ∧ S (∑ i, H i) ∧ p = oneFisher (fun y => cut (H y)) phaseState phaseDerivative}

theorem ordinary_values : allValues (fun _ => True) = valuesOf TwoOrders := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m,H,h,_,rfl⟩
    rw [two_values]
    exact ⟨m,_,(full_domain h).1,(full_domain h).2,rfl⟩
  · rintro _ ⟨m,E,h,rfl⟩
    obtain ⟨H,p,e⟩ := two_lifted h
    exact ⟨m,H,p,trivial,by rw [e]⟩

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.recover_cut
#print axioms Phase.ThreeCalls.two_lifted
#print axioms Phase.ThreeCalls.ordinary_values

