import BlockKraus
import BlockPrefix
import BlockStop

/-!
# Compiling physical operations into the laboratory model

A complete instrument of completely positive maps compiles to one Kraus
node. An arbitrary isometry compiles to a deterministic node, in particular
the operation representing any earlier turn of a hard specimen.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u

namespace Last

variable {I Ω : Type*} [Fintype I] [DecidableEq I]
  {B P M N : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  {order : Ω → OrderOf I} {readout : Readout Ω I B P} {s : Finset I} {E : Finset Ω}
  {live : Ω → Finset I} {ρ : Input I B P → Mat M}

namespace Stopped

theorem apply_cp {n : ℕ} (label : Ω → Fin n) (φ : Fin n → Mat M →ₗ[ℂ] Mat N)
    (hp : ∀ b, CP (φ b)) (ht : ∀ X, ∑ b, Matrix.trace (φ b X) = Matrix.trace X)
    (next : ∀ b, Stopped order readout live s (E.filter fun y => label y = b)
      (fun x => φ b (ρ x))) :
    Stopped order readout live s E ρ := by
  obtain ⟨K, hK, hk⟩ := cp_instrument φ hp ht
  refine .branch label K hK fun b => ?_
  simpa only [hk] using next b

theorem isometry (V : Matrix N M ℂ) (hv : Vᴴ * V = 1)
    (next : Stopped order readout live s E (fun x => V * ρ x * Vᴴ)) :
    Stopped order readout live s E ρ := by
  apply Stopped.branch (n := 1) (G := PUnit.{u+1}) (fun _ => 0) (fun _ _ => V)
  · simp [hv]
  intro b
  have hb : b = 0 := Subsingleton.elim _ _
  simpa [hb, instrument] using next

/-- The stored register can be part of any larger experimental state.
There is no charge to the delivery count until the final output. -/
theorem earlier {T A C R : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype R] [DecidableEq R] {σ : Input I B P → Mat ((T × A) × R)}
    (pre : Earlier T)
    (next : Stopped order readout live s E (fun x => pre.deliver C (σ x))) :
    Stopped order readout live s E σ :=
  isometry (addPair (T × A) R C) (addPair_iso _ _ _) next

end Stopped
end Last

#print axioms Last.Stopped.apply_cp
#print axioms Last.Stopped.earlier

end QuantumLearning.Block

