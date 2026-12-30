import ResetBridgeRenewProgram
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Dyadic Reuse.Records MeasureTheory

variable {A Ω α ι J : Type} [Fintype A] [DecidableEq A] [Fintype Ω] [Fintype ι]
  [Fintype α] [DecidableEq α] [Fintype J]
  {V : Submodule ℝ (Mat A)} {m : ℕ} {L : Set (List ℕ)}
  {U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ} {P : Ω → Mat A → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {β : Y → Type} [∀ y, Fintype (β y)] [∀ y, DecidableEq (β y)]
  {depth : Y → ℕ} {C : ∀ y, Operation (Fin (depth y) → A) (β y)}

theorem Program.reduce (h : Program V Ω L U) (hs : Schedules m L)
    (f : J → Mat A) (hf : ∀ j, proc V (f j)) :
    ∃ T, Implemented V L T ∧ ∀ j ω, T ω (f j) = U ω (f j) := by
  induction h generalizing m with
  | @read α _ _ L H hL hh =>
    exact ⟨(fun i _ => pairMap (H i)),fun X => .measure X hL hh,fun _ _ => rfl⟩
  | split hc _ ih =>
    choose W hw he using fun i => ih i hs
    exact ⟨_,Implemented.process hc hw,fun j => collapse_agree _ _ (fun i => he i j)⟩
  | offer hc hl _ ih =>
    choose W hw he using fun i => ih i (permitted hs (hl i)).2.2
    exact ⟨_,Implemented.offer hc hl hw,fun j => combine_agree _ (fun i => he i j)⟩
  | record hc hw _ ih =>
    obtain ⟨k,b,w,_,ht,he⟩ := hw.select hc f hf
    choose T hT hW using fun i => ih (b i) hs
    refine ⟨_,Implemented.process ht hT,fun j ω => ?_⟩
    exact (collapse_agree _ (f j) (fun i => hW i j) ω).trans (he j ω)
  | duration hc hl hw _ ih =>
    obtain ⟨k,b,w,ht,he⟩ := hw.select hc (fun i => (permitted hs (hl i)).2.1) f hf
    choose T hT hW using fun i => ih (b i) (permitted hs (hl (b i))).2.2
    refine ⟨_,Implemented.offer ht (fun i => hl (b i)) hT,fun j ω => ?_⟩
    exact (combine_agree (f j) (fun i => hW i j) ω).trans (he j ω)

def Broad (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (P : Ω → Mat A → ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (ρ : Mat α)
      (U : Ω → Mat A → Mat α →ₗ[ℝ] ℝ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ Program V Ω L U ∧ ∀ ω X, U ω X ρ = P ω X

theorem Future.include (h : Future V L P) : Broad V L P := by
  obtain ⟨α,_,_,ρ,hρ,h1,hp⟩ := h
  obtain ⟨W,hw,he⟩ := program_of_stopped hp
  exact ⟨α,_,_,ρ,W,hρ,h1,hw,he⟩

theorem Broad.reduce (h : Broad V L P) (hs : Schedules m L)
    (f : J → Mat A) (hf : ∀ j, proc V (f j)) :
    ∃ Q, Future V L Q ∧ ∀ j ω, Q ω (f j) = P ω (f j) := by
  obtain ⟨α,_,_,ρ,U,hρ,h1,hp,hU⟩ := h
  obtain ⟨T,hT,he⟩ := hp.reduce hs f hf
  exact ⟨_,⟨α,_,_,ρ,hρ,h1,hT (fun _ => ρ)⟩,fun j ω => by rw [he,hU]⟩

theorem Broad.endpoints (h : Broad V L P) (hs : Schedules m L)
    {x y : Mat A} (hx : proc V x) (hy : proc V y) :
    ∃ Q, Future V L Q ∧ (∀ ω, Q ω x = P ω x) ∧ (∀ ω, Q ω y = P ω y) := by
  obtain ⟨Q,hQ,he⟩ := h.reduce hs (fun i : Bool => if i then x else y)
    (by intro i;split <;> assumption)
  exact ⟨Q,hQ,he true,he false⟩

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.Program.reduce
#print axioms QuantumLearning.Reset.Renewal.Future.include
#print axioms QuantumLearning.Reset.Renewal.Broad.reduce
#print axioms QuantumLearning.Reset.Renewal.Broad.endpoints
