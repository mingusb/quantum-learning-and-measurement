import StopBridgeSlotDilation
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {P : ι → Matrix (B × A) (D × D) ℂ}
  {F : Operation (D × D) (B × A)}

variable {L : Matrix (D × R) A ℂ} {J : Matrix (B × ι) (D × R) ℂ}

omit [DecidableEq B] [DecidableEq ι] in
theorem Resolves.wires (h : Resolves P L J) : (fun i : ι => h.sim.wire i) = P := by
  funext i
  apply Matrix.mulVec_injective
  funext x
  exact h.response i (Matrix.of fun i j => x (i,j))

omit [DecidableEq B] [DecidableEq ι] in
theorem Resolves.transform (h : Resolves P L J) : h.sim.transform = applyK P := by
  change applyK (fun i : ι => h.sim.wire i) = _
  exact congrArg applyK h.wires

theorem machine (hf : Complete F) (hp : Preserves F) :
    ∃ S : Simulator D A B, Fintype.card S.R ≤ Fintype.card D * Fintype.card A ∧
      Minimal S.prep ∧ S.transform = F := by
  obtain ⟨P,rfl⟩ := kraus hf.positive
  obtain ⟨r,L,J,he,hm,hh⟩ := dilation hp
  refine ⟨hh.sim,?_,hm,hh.transform⟩
  exact (Fintype.card_fin r).trans_le he

omit [Fintype A] [DecidableEq B] in
theorem machine_complete (S : Simulator D A B) : Complete S.transform :=
  applyK_complete S.wire

theorem machine_preserves (S : Simulator D A B) : Preserves S.transform :=
  fun _ hc => ((valid_iff _).mp (S.physical hc)).2

theorem machine_iff (F : Operation (D × D) (B × A)) :
    (Complete F ∧ Preserves F) ↔ ∃ S : Simulator D A B, S.transform = F := by
  constructor
  · rintro ⟨hf,hp⟩
    obtain ⟨S,_,_,hS⟩ := machine hf hp
    exact ⟨S,hS⟩
  rintro ⟨S,rfl⟩
  exact ⟨machine_complete S,machine_preserves S⟩

#print axioms Resolves.transform
#print axioms machine
#print axioms machine_iff
end Phase.Radius.Slot
