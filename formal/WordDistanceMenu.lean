import WordDistanceBound

/-!
# The competing measurement records and a fixed word
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


open Receiver.Decision WordFamily
open scoped Matrix.Norms.L2Operator
variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
    {t r : ℝ}

variable [DecidableEq ι] {slots : Ω → Finset ι} {A : Ω → Type}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    [Fintype Ω] [∀ w, Fintype (A w)]

def Wide (slots : Ω → Finset ι) (V : Stream.Spaces n) (X Y : ∀ i, Mat (n i))
    (d : Record) : Prop :=
  ∃ (A : Ω → Type) (a : ∀ w, Fintype (A w)),
    letI := a
    ∃ H : ∀ w, A w → Mat (Row n (slots w)), Test slots V H ∧ d = both slots H X Y

theorem wide (h : Test slots V H) (X Y : ∀ i, Mat (n i)) :
    Wide slots V X Y (both slots H X Y) := ⟨A,inferInstance,H,h,rfl⟩

theorem Wide.valid {d : Record} (h : Wide slots V X Y d) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) : d.valid := by
  obtain ⟨A,a,H,ht,rfl⟩ := h
  exact ⟨normalized ht hx,normalized ht hy⟩

omit [Fintype Ω]

theorem Available.valid {d : Record} (h : Available slots V X Y d)
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) : d.valid := by
  obtain ⟨w,hw⟩ := h
  exact hw.valid (fun i => hx i) (fun i => hy i)

theorem Available.exists_record [Nonempty Ω] [∀ i, Nonempty (n i)]
    (slots : Ω → Finset ι) (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) :
    ∃ d, Available slots V X Y d := by
  obtain ⟨w⟩ := ‹Nonempty Ω›
  obtain ⟨Z,u,H,K,h⟩ := WordBinary.list_sixth
    (V := onWord (slots w) V) (X := onWord (slots w) X) (Y := onWord (slots w) Y)
    (fun i => hv i) (fun i => hx i) (fun i => hy i)
  exact ⟨_,w,Or.inr ⟨_,Z,u,H,K,h,rfl⟩⟩

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.wide
#print axioms QuantumLearning.WordDistance.Wide.valid
#print axioms QuantumLearning.WordDistance.Available.valid
#print axioms QuantumLearning.WordDistance.Available.exists_record

