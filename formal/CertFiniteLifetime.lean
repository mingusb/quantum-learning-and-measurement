import CertFiniteBudget

/-!
# Explicit forward tests with perfect completeness under a lifetime and a sum cap
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open Integrated.Cuts
open UnitaryMemory
open Real
open QuantumLearning.CombFactor (Ket)
variable {D : Type} [Fintype D] [DecidableEq D] {ε η S : ℝ} {k n L t : ℕ}
variable {C : Mat (D × D)}

def Achieved (D : Type) [Fintype D] [DecidableEq D] (n L k : ℕ) (S ε η : ℝ) :=
  ∃ P, Laboratory D n L k S P ∧ P (choiOp 1) = 1 ∧
    ∀ C : Mat (D × D), Channel C → ε ≤ echoHalfDiamond C (choiOp 1) → P C ≤ η

theorem lifetime_upper (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 0 ≤ S) (hb : S ≤ ((L-1:ℕ):ℝ)*k) (hl : 0 < L) (hk : k ≤ Fintype.card D)
    (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∃ n : ℕ, 0 < n ∧
       n ≤ 1752195 * (Resources.cost (dim D) S ε * log (1/η)) ∧
       Achieved D n L k S ε η := by
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hv : 1 ≤ dim D := by unfold dim; exact_mod_cast (show 1 ≤ Fintype.card D by omega)
  obtain ⟨hn,ht⟩ := spend_exponent hv he he' hs hb hη hη'
  obtain ⟨P,hp,hz,ha⟩ := (every_budget (D:=D) hn hl hs hb hk he he').lower ht
  refine ⟨_,hn,(spend_bounds hv he he' hη hη').2,P,hp,hz,fun C hc hg => ?_⟩
  have h := ha C hc hg
  rwa [one_div,log_inv,neg_neg,exp_log hη] at h

theorem unconstrained [Nonempty D] (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    Performance D n n (Fintype.card D) (((n-1:ℕ):ℝ) * dim D) ε
      (min ((n:ℝ)*ε/dim D) ((n:ℝ)^2*ε^2/dim D) / 1752193) := by
  have hd : 0 < dim D := dim_pos
  have h := every_budget (D:=D) hn hn (by positivity : 0 ≤ ((n-1:ℕ):ℝ)*dim D)
    (le_refl _) (le_refl _) he he'
  rw [Risk.trimmed,show (Fintype.card D:ℝ) = dim D from rfl,min_self,Resources.score,
    mul_div_cancel_right₀ _ hd.ne',Nat.cast_sub hn,Nat.cast_one,add_sub_cancel,
    show ((n:ℝ)*ε^2/dim D)*n = (n:ℝ)^2*ε^2/dim D by ring] at h
  rwa [Nat.cast_sub hn,Nat.cast_one]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.lifetime_upper
#print axioms Phase.Certification.Finite.unconstrained

