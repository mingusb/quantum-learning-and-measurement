import ResetBridgeNoiseValue

/-!
# A repeated design for every visibility, including the two endpoints
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


theorem Visible.plan (hv : Visible v) (m : ℕ) :
    ∃ (Z : Mat Wire) (c d : ℝ), Arm v Z c d ∧ reward m c d = I m v := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨basis,v,v,basis_arm v,by simp [reward,idle]⟩
  rcases hv.1.eq_or_lt with he | h₁
  · subst v
    exact ⟨basis,0,0,basis_arm 0,by simp [reward,at_zero]⟩
  rcases hv.2.eq_or_lt with he | h₂
  · subst v
    exact ⟨basis,1,1,basis_arm 1,by simp [reward,at_one]⟩
  have h : Valid v := ⟨h₁,h₂⟩
  obtain ⟨Z,hZ⟩ := design h hm
  exact ⟨Z,_,_,hZ,(reward_eq h hm).trans (of_valid h hm).symm⟩

theorem Visible.lower (hv : Visible v) (m : ℕ) : I m v ≤ J m v := by
  obtain ⟨_,_,_,hZ,he⟩ := hv.plan m
  exact he.symm.trans_le (hZ.lower hv m)

theorem Visible.upper (hv : Visible v) {Ω : Type} [Fintype Ω] {Z : Fin m → Mat Wire}
    {E : Ω → Mat Q} (hz : ∀ i, cross channelSpace (Z i))
    (he : ∀ i, (E i).PosSemidef) (ht : ∑ i, E i = 1) :
    protectedInfo (uniform m v) (uniform m 1) Z E ≤ I m v := by
  have h := hv.protected_crude hz he ht
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [idle] using h
  rcases hv.1.eq_or_lt with h₁ | h₁
  · subst v
    simpa [at_zero] using h
  rcases hv.2.eq_or_lt with h₂ | h₂
  · subst v
    simpa [at_one] using h
  have hu : Valid v := ⟨h₁,h₂⟩
  rw [of_valid hu hm]
  exact (optimum hu hm).2 ⟨Z,Ω,inferInstance,E,hz,he,ht,rfl⟩

theorem Visible.fixed (hv : Visible v) (m : ℕ) :
    IsGreatest (protectedValues (uniform m v) (uniform m 1)) (I m v) := by
  constructor
  · obtain ⟨Z,c,d,hZ,hu⟩ := hv.plan m
    obtain ⟨E,he,ht,_,hi⟩ := hZ.sign m
    exact ⟨fun _ => Z,Bool,inferInstance,E,fun _ => hZ.valid,he,ht,hu.symm.trans hi.symm⟩
  · rintro _ ⟨Z,Ω,_,E,hz,he,ht,rfl⟩
    exact hv.upper hz he ht

theorem Visible.nonnegative (hv : Visible v) (m : ℕ) : 0 ≤ I m v := by
  obtain ⟨_,_,_,_,he⟩ := hv.plan m
  exact he ▸ (sq_nonneg _)

theorem Visible.deadline (hv : Visible v) (m : ℕ) :
    IsGreatest (protectedValues (uniform m v) (uniform m 1)) (I m v) ∧
    I m v ≤ J m v ∧ J m v ≤ ceiling m v ∧ ceiling m v ≤ Real.exp 1 * I m v := by
  refine ⟨hv.fixed m,hv.lower m,hv.bound m,?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ceiling,idle]
  rcases hv.1.eq_or_lt with h₁ | h₁
  · subst v
    simp [ceiling,at_zero]
  rcases hv.2.eq_or_lt with h₂ | h₂
  · subst v
    simp only [ceiling,one_pow,mul_one,sub_self,mul_zero,add_zero,div_one,at_one]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr zero_le_one)
  have hu : Valid v := ⟨h₁,h₂⟩
  rw [of_valid hu hm]
  exact Visibility.factor hu hm

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.fixed
#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.deadline
