import StopBridgeResolvent

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

omit [Fintype ι]

variable {W : ι → Mat n} {τ : ι → ι}

theorem Orbit.self_coefficients (hw : Orbit W τ) (i : ι) :
    hs (W i) (W i) = Fintype.card n ∧ hs ((W i)ᴴ) ((W i)ᴴ) = Fintype.card n := by
  simp [hw.dagger,hw.orthogonal]

theorem Orbit.separate (hw : Orbit W τ) {i j : ι} (he : i ≠ τ j) :
    hs (W i) ((W j)ᴴ) = 0 ∧ hs ((W i)ᴴ) (W j) = 0 := by
  have he' : τ i ≠ j := by
    intro h
    apply he
    rw [← h,hw.involution i]
  simp [hw.dagger,hw.orthogonal,he,he']

theorem Orbit.half (hw : Orbit W τ) {i j : ι} (hne : i ≠ j) (he : i ≠ τ j) (b : Bool) :
    hs (sides (W i) b) (W j) = 0 := by
  obtain ⟨_,h⟩ := hw.separate he
  cases b <;> simp [sides,hs_smul_left,hs_sub_left,hs_add_left,h,hw.orthogonal,hne]

theorem Orbit.internal (hw : Orbit W τ) {i : ι} (he : i ≠ τ i) (b c : Bool) :
    hs (sides (W i) b) (sides (W i) c) = if b=c then (Fintype.card n : ℂ) else 0 := by
  obtain ⟨h1,h2⟩ := hw.self_coefficients i
  obtain ⟨h3,h4⟩ := hw.separate he
  have hα : conj α = α := αstar
  have hβ : conj β = -β := βstar
  cases b <;> cases c <;>
    simp only [sides,hs_smul_left,hs_smul_right,hs_add_left,hs_add_right,
      hs_sub_left,hs_sub_right,h1,h2,h3,h4,hα,hβ,ite_true,reduceCtorEq,ite_false]
  · linear_combination 2 * (Fintype.card n : ℂ) * αsq
  · ring
  · ring
  linear_combination -2 * (Fintype.card n : ℂ) * βsq

theorem Orbit.mutual (hw : Orbit W τ) {i j : ι} (he : i ≠ τ j) (b c : Bool) :
    hs (sides (W i) b) (sides (W j) c) =
      if i = j ∧ b=c then (Fintype.card n : ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    simpa using hw.internal he b c
  have ht := hw.half h he b
  have hu := hw.half he (show i ≠ τ (τ j) by rw [hw.involution j]; exact h) b
  generalize sides (W i) b = Z at ht hu ⊢
  cases c <;> simp [h,sides,hs_smul_right,hs_add_right,hs_sub_right,hw.dagger j,ht,hu]

#print axioms Orbit.internal
#print axioms Orbit.mutual
end Phase.EchoMemory.Probes
