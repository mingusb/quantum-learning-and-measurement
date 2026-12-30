import BlockCompile

/-!
# Relabelling the last deliveries

For a single unknown X, the previously unnamed final deliveries can be
assigned consecutive labels along each realized history. The step at
which the circuit requests the next delivery can depend on the entire
previous record. No order is required as data of the learner.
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

abbrev Slot (r : ℕ) := ULift.{v} (Fin r)

def serial (r : ℕ) : OrderOf (Slot.{v} r) where
  time i := i.down
  distinct i j h := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    exact congrArg ULift.up (Fin.ext h)

def pending (r k : ℕ) : Finset (Slot.{v} r) := univ.filter fun i => k ≤ i.down.val

theorem count_used (hk : k ≤ r) :
    (univ \ pending.{v} r k).card = k := by
  have h : (univ \ pending.{v} r k).card = (univ : Finset (Fin k)).card := by
    symm
    apply card_bij (fun i _ => ULift.up (i.castLE hk))
    · intro i _
      simp [pending]
    · intro i _ j _ hij
      exact Fin.castLE_injective hk (congrArg ULift.down hij)
    · intro j hj
      have hj' : j.down.val < k := by simpa [pending] using hj
      exact ⟨⟨j.down.val, hj'⟩, mem_univ _, rfl⟩
  rwa [card_univ, Fintype.card_fin] at h

theorem pending_zero (r : ℕ) : pending.{v} r 0 = univ := by simp [pending]

theorem pending_next (hk : k < r) :
    pending.{v} r (k + 1) = (pending r k).erase (ULift.up ⟨k, hk⟩) := by
  ext ⟨i⟩
  simp [pending, Fin.ext_iff]
  omega

theorem Stopped.congr {I : Type*} [Fintype I] [DecidableEq I] {E : Finset Ω}
    {order : Ω → OrderOf I} {s : Finset I} {ρ : Input I B P → Mat M}
    {f g : Readout Ω I B P} {a b : Ω → Finset I} (h : Stopped order f a s E ρ)
    (hfg : ∀ y ∈ E, g y = f y) (hab : ∀ y ∈ E, b y = a y) :
    Stopped order g b s E ρ := by
  induction h with
  | finish F pos complete charge born =>
    exact .finish F pos complete (fun y hy => (hab y hy).trans (charge y hy))
      fun y hy x => by rw [hfg y hy, born y hy]
  | branch label K complete next ih =>
    exact .branch label K complete fun j => ih j
      (fun y hy => hfg y (mem_filter.mp hy).1) (fun y hy => hab y (mem_filter.mp hy).1)
  | use i hi before next ih => exact .use i hi before (ih hfg hab)

end Last

#print axioms Last.count_used
#print axioms Last.Stopped.congr

end QuantumLearning.Block

