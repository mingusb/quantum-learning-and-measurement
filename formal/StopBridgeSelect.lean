import StopBridgeOrbit

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

structure Pick (τ : ι → ι) (κ η : Type) where
  first : κ ↪ ι
  single : η ↪ ι
  separated : ∀ i j, first i ≠ τ (first j)
  fixed : ∀ j, τ (single j) = single j

variable {W : ι → Mat n} {τ : ι → ι}

def Pick.family (P : Pick τ κ η) (W : ι → Mat n) : (κ × Bool) ⊕ η → Mat n :=
  Sum.elim (fun i => sides (W (P.first i.1)) i.2) (fun i => W (P.single i))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η] in
theorem Pick.disjoint (P : Pick τ κ η) (i : κ) (j : η) :
    P.first i ≠ P.single j := by
  intro he
  apply P.separated i i
  rw [he,P.fixed]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η] in
theorem Pick.hermitian (P : Pick τ κ η) (hw : Orbit W τ) (j : η) :
    (W (P.single j)).IsHermitian := (hw.dagger _).trans (congrArg W (P.fixed j))

omit [Fintype ι] [DecidableEq κ] [DecidableEq η] in
theorem Pick.energy (P : Pick τ κ η) (hw : Orbit W τ) :
    ∑ z, P.family W z * P.family W z =
      (Fintype.card ((κ × Bool) ⊕ η) : ℂ) • (1 : Mat n) := by
  have hp (j : η) : W (P.single j) * W (P.single j) = 1 := by
    simpa only [(P.hermitian hw j).eq] using hw.unitary (P.single j)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [family,Sum.elim_inl,Sum.elim_inr,fun i => sides_balanced (hw.unitary (P.first i)),
    hp,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,sum_const,card_univ]
  rw [add_smul,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η] in
theorem Pick.cross (P : Pick τ κ η) (hw : Orbit W τ) (i : κ × Bool) (j : η) :
    hs (sides (W (P.first i.1)) i.2) (W (P.single j)) = 0 :=
  hw.half (P.disjoint _ _) (by rw [P.fixed]; exact P.disjoint _ _) _

omit [Fintype ι] in
theorem Pick.valid (P : Pick τ κ η) (hw : Orbit W τ) : OffDiagonal (P.family W) := by
  refine ⟨?_,P.energy hw,?_,?_⟩
  · rintro (i|j)
    · exact sides_hermitian _ _
    exact P.hermitian hw j
  · rintro (i|j) x
    · exact sides_hollow (hw.hollow _) _ x
    exact hw.hollow _ x
  rintro (i|i) (j|j)
  · simpa [family,Prod.ext_iff] using hw.mutual (P.separated i.1 j.1) i.2 j.2
  · exact P.cross hw i j
  · rw [← hs_conj]
    simpa [family] using congrArg (starRingEnd ℂ) (P.cross hw j i)
  simp [family,hw.orthogonal]

#print axioms Pick.energy
#print axioms Pick.valid
end Phase.EchoMemory.Probes
