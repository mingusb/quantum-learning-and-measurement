import StopBridgeArrangement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

abbrev Cells (t : ℕ) := EuclideanSpace ℂ (Direction t)

theorem cell_count (t : ℕ) : finrank ℂ (Cells t) = t + 1 := by
  simp [Cells,Direction]

theorem nominal_mass (t : ℕ) (u : ℝ) :
    ‖liftKet (u • basis (none : Direction t))‖^2 = u^2 := by
  rw [liftKet_smul,norm_smul,norm_liftKet_basis,Complex.norm_real,Real.norm_eq_abs,
    mul_one,sq_abs]

variable {ks : List ℕ} {t : ℕ} {H : Type} [Fintype H]
  {u : H → ℝ} {b : H → Fin p → Direction t → ℝ}

theorem Script.star (h : Script p ks u b) :
    ∃ X : H → Params p → Cells t, Scheduled p ks X ∧
      (∀ a, X a 0 = liftKet (u a • basis none)) ∧
      ∀ a i, HasDerivAt (fun t : ℝ => X a (Pi.single i t)) (liftKet (b a i)) 0 := by
  induction h with
  | start u hn =>
    refine ⟨_,Scheduled.start (fun a => liftKet (u a • basis (none : Direction 0))) ?_,
      fun _ => rfl,?_⟩
    · simp only [nominal_mass,hn]
    intro a i
    simp only [Pi.zero_apply,liftKet_zero]
    exact hasDerivAt_const _ _
  | @add ks k t s H B _ _ u b u' b' _ Q P hs hq hc he hv hd ih =>
    obtain ⟨X,hX,hx,hy⟩ := ih
    let V := fun a => liftIso (Q a) (hq a)
    let A := fun a => liftInstrument (P a) (hc a)
    have hcell : finrank ℂ (Cells s) ≤ k + 1 := by rw [cell_count]; omega
    have hg := hX.call (B:=fun _ => B) (W:=fun _ => ℂ) V A hcell
    refine ⟨_,hg,?_,?_⟩
    · rintro ⟨a,j⟩
      simp only [query,pulse_zero,ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply,V,A,
        hx,liftIso_apply]
      rw [Matrix.mulVec_smul,he,liftInstrument_apply,hv]
    · rintro ⟨a,j⟩ i
      have hh := fixed_map_derivative ((A a).op j)
        (call_derivative (W:=ℂ) (V a) (X:=X a) (y:=fun r => liftKet (b a r)) i (hy a i))
      simp only [callTangent,hx,V,liftIso_apply] at hh
      rw [Matrix.mulVec_smul,he,kick_liftKet,Matrix.mulVec_smul,generator_vacuum,
        add_comm (liftKet _),← liftKet_add] at hh
      unfold A at hh
      rw [liftInstrument_apply,hd] at hh
      exact hh

#print axioms nominal_mass
#print axioms Script.star
end Phase.MemorySchedule
