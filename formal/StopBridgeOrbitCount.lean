import StopBridgeSelect

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

variable {τ : ι → ι}

abbrev Lead (τ : ι → ι) := {i // Fintype.equivFin ι i < Fintype.equivFin ι (τ i)}
abbrev Self (τ : ι → ι) := {i // τ i = i}

theorem orbit_count (hτ : Function.Involutive τ) :
    2 * Fintype.card (Lead τ) + Fintype.card (Self τ) = Fintype.card ι := by
  let e := Fintype.equivFin ι
  let f := fun i => if e i < e (τ i) then 1 else 0
  let g := fun i => if τ i = i then 1 else 0
  have ht (i : ι) : f i + f (τ i) + g i = 1 := by
    simp only [f,g,hτ i]
    by_cases h : τ i = i
    · simp [h]
    have hne := e.injective.ne h
    split_ifs <;> omega
  have hs := Finset.sum_congr (s₁:=univ) rfl (fun i _ => ht i)
  have he : ∑ i, f (τ i) = ∑ i, f i := Equiv.sum_comp (hτ.toPerm τ) f
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,he,sum_const,card_univ,
    smul_eq_mul,mul_one] at hs
  rw [two_mul,Fintype.card_subtype,Fintype.card_subtype,Finset.card_filter,
    Finset.card_filter]
  exact hs

theorem pick_exists (hτ : Function.Involutive τ) (hp : p ≤ Fintype.card (Lead τ))
    (hf : s ≤ Fintype.card (Self τ)) : Nonempty (Pick τ (Fin p) (Fin s)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin p) (β:=Lead τ)
    (by rw [Fintype.card_fin]; exact hp)
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin s) (β:=Self τ)
    (by rw [Fintype.card_fin]; exact hf)
  refine ⟨⟨e.trans (Function.Embedding.subtype _),d.trans (Function.Embedding.subtype _),
    ?_,fun j => (d j).property⟩⟩
  intro i j
  change (e i).1 ≠ τ (e j).1
  intro he
  have h := (e i).2
  rw [he,hτ] at h
  exact lt_asymm h (e j).2

theorem Orbit.choose {W : ι → Mat n} (hw : Orbit W τ) (t : ℕ) :
    ∃ p s, Nonempty (Pick τ (Fin p) (Fin s)) ∧
      p*2+s = min (2*(t/2)) (Fintype.card ι) := by
  have he := orbit_count hw.involution
  let p := min (t/2) (Fintype.card (Lead τ))
  let s := min (2*(t/2)-2*p) (Fintype.card (Self τ))
  refine ⟨p,s,pick_exists hw.involution (min_le_right _ _) (min_le_right _ _),?_⟩
  dsimp only [p,s]
  omega

theorem Orbit.collect {W : ι → Mat n} (hw : Orbit W τ) (t : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (H : κ → Mat n),
      OffDiagonal H ∧ Fintype.card κ = min (2*(t/2)) (Fintype.card ι) := by
  obtain ⟨p,s,⟨P⟩,he⟩ := hw.choose t
  exact ⟨_,_,_,_,P.valid hw,by simpa using he⟩

#print axioms orbit_count
#print axioms Orbit.collect
end Phase.EchoMemory.Probes
