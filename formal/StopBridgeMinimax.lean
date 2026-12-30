import StopBridgeTwoTasks

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

universe u v w
variable {E : Type u} {P : E → Type v} {Z : E → Type w}

def comparison (cost : ∀ e, P e → Z e → ℝ) : ℝ :=
  ⨆ e, ⨅ p, ⨆ z, cost e p z

theorem minimax {cost : ∀ e, P e → Z e → ℝ} {a b : ℝ}
    (hz : ∀ e, Nonempty (Z e))
    (hc : ∀ e p z, 0 ≤ cost e p z ∧ cost e p z ≤ 1)
    (hi : ∃ e, ∀ p, ∃ z, a ≤ cost e p z)
    (lo : ∀ e, ∃ p, ∀ z, cost e p z ≤ b) :
    a ≤ comparison cost ∧ comparison cost ≤ b := by
  have htop (e : E) (p : P e) : BddAbove (Set.range (cost e p)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (hc e p z).2
  have hbot (e : E) : BddBelow (Set.range (fun p => ⨆ z, cost e p z)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,rfl⟩
    obtain ⟨z⟩ := hz e
    exact le_ciSup_of_le (htop e p) z (hc e p z).1
  have hu (e : E) : (⨅ p, ⨆ z, cost e p z) ≤ b := by
    have := hz e
    obtain ⟨p,hp⟩ := lo e
    exact ciInf_le_of_le (hbot e) p (ciSup_le hp)
  obtain ⟨e,he⟩ := hi
  have : Nonempty E := ⟨e⟩
  have : Nonempty (P e) := ⟨(lo e).choose⟩
  refine ⟨le_ciSup_of_le ⟨b,?_⟩ e (le_ciInf ?_),ciSup_le hu⟩
  · rintro _ ⟨x,rfl⟩
    exact hu x
  · intro p
    obtain ⟨z,hz⟩ := he p
    exact le_ciSup_of_le (htop e p) z hz

structure StateTask (m : ℕ) where
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  ι : Type
  [i : Fintype ι]
  [ei : DecidableEq ι]
  [ni : Nonempty ι]
  U : Mat D
  unitary : Uᴴ * U = 1
  K : Matrix (B × ι) (Slots m D) ℂ
  experiment : JointTester (fun _ : Unit => Kᴴ * K)

structure ChannelTask (m : ℕ) where
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  A : Type
  [a : Fintype A]
  [ea : DecidableEq A]
  [na : Nonempty A]
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  ι : Type
  [i : Fintype ι]
  [ei : DecidableEq ι]
  [ni : Nonempty ι]
  U : Mat D
  unitary : Uᴴ * U = 1
  K : Matrix (B × ι) (Slots m D × A) ℂ
  experiment : ChannelTest K

attribute [instance] StateTask.d StateTask.ed StateTask.nd StateTask.b StateTask.eb StateTask.nb
  StateTask.i StateTask.ei StateTask.ni ChannelTask.d ChannelTask.ed ChannelTask.nd
  ChannelTask.a ChannelTask.ea ChannelTask.na ChannelTask.b ChannelTask.eb ChannelTask.nb
  ChannelTask.i ChannelTask.ei ChannelTask.ni

def stateRisk (m n : ℕ) (δ : ℝ) : ℝ :=
  comparison (P:=fun e : StateTask m => Simulator e.D Unit e.B)
    (Z:=fun e => {V // Around e.U δ V}) (fun e S V => stateLoss n e.U e.K S V.val)

def channelRisk (m n : ℕ) (δ : ℝ) : ℝ :=
  comparison (P:=fun e : ChannelTask m => Simulator e.D e.A e.B)
    (Z:=fun e => {V // Around e.U δ V}) (fun e S V => channelLoss n e.U e.K S V.val)

#print axioms minimax
end Phase.Radius
