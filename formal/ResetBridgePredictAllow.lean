import ResetBridgePredictSupport
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}
open Declared Dyadic
variable {U : Mat A → Mat α} {β : Type} [Fintype β] [DecidableEq β]

omit [Nonempty A] in
lemma silent [IsEmpty α] : Stopped V id Ω L U 0 := by
  let C : Empty → Operation α Unit := fun i => i.elim
  have hc : Complete (A := fun _ => Unit) C := by
    ext i
    exact isEmptyElim i
  have hh : Stopped V id Ω L U (marginal (fun _ : Empty => (0 : Ω → Mat A → ℝ))) :=
    .process hc (fun i => i.elim)
  have he : marginal (fun _ : Empty => (0 : Ω → Mat A → ℝ)) = 0 := by
    funext y X
    simp [marginal]
  rwa [he] at hh

omit [Nonempty A] in
theorem allow (h : Protocol (blocks V id) Ω L U P) : Stopped V id Ω L U P := by
  induction h with
  | measure X hl hh => exact .measure X hl hh
  | process hc _ ih => exact .process hc ih
  | @step α β _ _ _ _ L X Y P i he hn ih =>
    by_cases hl : (after L i).Nonempty
    · exact Stopped.preset he hl ih
    obtain ⟨b⟩ := block_nonempty he
    have hh := empty_protocol hn hl
    let _ : IsEmpty α := ⟨fun a => hh.1.false (a,b)⟩
    rw [hh.2]
    exact silent

omit [Nonempty A] in
theorem allow_stop (h : Downstream V L P) : Renewal.Future V L P := by
  obtain ⟨α,_,_,X,hx,ht,hp⟩ := h
  exact ⟨α,_,_,X,hx,ht,allow hp⟩

omit [Nonempty A] in
theorem distance_le_stopped (hx : proc V X) (hy : proc V Y) (L : Set (List ℕ)) :
    distance V L X Y ≤ Renewal.dstop V L X Y := by
  refine Real.sSup_le ?_ (Renewal.dstop_range hx hy _).1
  rintro _ ⟨_,_,_,_,hp,hd,rfl⟩
  exact (allow_stop hp).le_dstop hx hy hd

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.silent
#print axioms QuantumLearning.Reset.CalibrationDecisions.allow
#print axioms QuantumLearning.Reset.CalibrationDecisions.allow_stop
#print axioms QuantumLearning.Reset.CalibrationDecisions.distance_le_stopped
