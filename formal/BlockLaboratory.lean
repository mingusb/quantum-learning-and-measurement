import BlockSerial

/-!
# A finite laboratory with unnamed final outputs

The laboratory can apply arbitrary parameter-independent instruments to the
entire joint state. This even grants access to the stored registers of all
pending hard specimens. Earlier turns are known isometries. Each call to
the unknown last operation costs one. Neither a tester nor a schedule nor
an extension to independent specimen arguments is supplied.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P M N : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  {Ω : Type v} {r k : ℕ}
  {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat M}

/-- E records the transcripts still possible at this node. The coefficient
ρ(X) is the unnormalized joint state before the node. k final calls have
already been made out of the block cap r. -/
inductive Laboratory (r : ℕ) (p : Mat (B × P) → Ω → ℝ) (c : Ω → ℕ) :
    {M : Type u} → [Fintype M] → [DecidableEq M] →
    ℕ → Finset Ω → (Mat (B × P) → Mat M) → Prop
  | finish {M : Type u} [Fintype M] [DecidableEq M] {k : ℕ} {E : Finset Ω}
      {ρ : Mat (B × P) → Mat M} (F : Ω → Mat M)
      (pos : ∀ y ∈ E, 0 ≤ F y) (complete : ∑ y ∈ E, F y = 1)
      (charge : ∀ y ∈ E, c y = k)
      (born : ∀ y ∈ E, ∀ X, Device X → p X y = (Matrix.trace (F y * ρ X)).re) :
      Laboratory r p c k E ρ
  | branch {M N G : Type u} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] [Fintype G]
      {k : ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat M} {n : ℕ}
      (label : Ω → Fin n) (K : Fin n → G → Matrix N M ℂ)
      (complete : ∑ b, ∑ g, (K b g)ᴴ * K b g = 1)
      (next : ∀ b, Laboratory r p c k (E.filter fun y => label y = b)
        (fun X => instrument (K b) (ρ X))) :
      Laboratory r p c k E ρ
  | final {R : Type u} [Fintype R] [DecidableEq R] {k : ℕ} {E : Finset Ω}
      {ρ : Mat (B × P) → Mat (P × R)} (room : k < r)
      (next : Laboratory r p c (k + 1) E (fun X => channel X (ρ X))) :
      Laboratory r p c k E ρ

namespace Laboratory

theorem apply_cp {n : ℕ} (label : Ω → Fin n) (φ : Fin n → Mat M →ₗ[ℂ] Mat N)
    (hp : ∀ b, CP (φ b)) (ht : ∀ Z, ∑ b, Matrix.trace (φ b Z) = Matrix.trace Z)
    (next : ∀ b, Laboratory r p c k (E.filter fun y => label y = b)
      (fun X => φ b (ρ X))) :
    Laboratory r p c k E ρ := by
  obtain ⟨K, hK, hk⟩ := cp_instrument φ hp ht
  refine .branch label K hK fun b => ?_
  simpa only [hk] using next b

theorem isometry (V : Matrix N M ℂ) (hv : Vᴴ * V = 1)
    (next : Laboratory r p c k E (fun X => V * ρ X * Vᴴ)) :
    Laboratory r p c k E ρ := by
  apply Laboratory.branch (n := 1) (G := PUnit.{u+1}) (fun _ => 0) (fun _ _ => V)
  · simp [hv]
  intro b
  have hb : b = 0 := Subsingleton.elim _ _
  simpa [hb, instrument] using next

theorem earlier {T A C R : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype R] [DecidableEq R] {σ : Mat (B × P) → Mat ((T × A) × R)}
    (pre : Earlier T)
    (next : Laboratory r p c k E (fun X => pre.deliver C (σ X))) :
    Laboratory r p c k E σ :=
  isometry (addPair (T × A) R C) (addPair_iso _ _ _) next

theorem count (h : Laboratory r p c k E ρ) (hk : k ≤ r) {y : Ω} (hy : y ∈ E) :
    k ≤ c y ∧ c y ≤ r := by
  induction h with
  | finish F pos complete charge born => rw [charge _ hy]; exact ⟨le_rfl, hk⟩
  | branch label K complete next ih => exact ih (label y) hk (mem_filter.mpr ⟨hy, rfl⟩)
  | final room next ih => exact ⟨le_trans (Nat.le_succ _) (ih room hy).1, (ih room hy).2⟩

end Laboratory
end Last

#print axioms Last.Laboratory.apply_cp
#print axioms Last.Laboratory.earlier
#print axioms Last.Laboratory.count

end QuantumLearning.Block

