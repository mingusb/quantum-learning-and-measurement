import LearnBridgeVisibleSeparation

/-!
# Restricting arbitrary accurate calibration laws to a finite set of alternatives
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick
open scoped Classical
open Wick.Readout
variable {i : ι} {z z' : Line}

namespace Visible

def Fits (i : ι) (M s G : ℝ) (d : Option BinaryDevice) (ε p : ℝ) (batches N : ℕ) :=
  ∃ W : Line → {z // admissible M s z} → ℝ,
    Policy (Physical G d) (Hit G ε i) batches N W ∧ ∀ z, p ≤ W z.val z

def Reports (i : ι) (M s G ε p : ℝ) (N : ℕ) :=
  ∃ W : Line → {z // admissible M s z} → ℝ,
    Archive.Tree G (Hit G ε i) N W ∧ ∀ z, p ≤ W z.val z

def Restricted (i : ι) (M s G : ℝ) (d : Option BinaryDevice) (ε p : ℝ) (batches N : ℕ) :=
  ∀ {J : Type} [Fintype J] (v : J → {z // admissible M s z}),
    ∃ K, Policy (Physical G d) (fun j => Hit G ε i (v j)) batches N K ∧
      ∀ j, p ≤ K (v j).val j

theorem Fits.restrict (h : Fits i M s G d ε p batches N) :
    Restricted i M s G d ε p batches N := by
  obtain ⟨W,hW,hp⟩ := h
  exact fun v => ⟨_,hW.observe v,fun j => hp (v j)⟩

theorem Reports.restrict (h : Reports i M s G ε p N) :
    Restricted i M s G none ε p N N := by
  obtain ⟨W,hW,hp⟩ := h
  intro J hJ v
  obtain ⟨K,hK,he⟩ := hW.finite (fun j => (v j).val) v
  exact ⟨K,hK,fun j => (hp (v j)).trans_eq (he j j).symm⟩

theorem Restricted.compare (h : Restricted i M s G d ε p batches N)
    (v w : I → {z // admissible M s z})
    (hs : ∀ j, 2*ε < During.distance G (spike i (v j).property) (spike i (w j).property)) :
    ∃ K, Policy (Physical G d) (fun j => Hit G ε i (v j)) batches N K ∧
      ∀ j, 2*p-1 ≤ K (v j).val j - K (w j).val j := by
  obtain ⟨K,P,hp⟩ := h (Sum.elim v w)
  refine ⟨_,P.observe (@Sum.inl I I),fun j => ?_⟩
  have ht := P.disjoint (.inl j) (.inr j) (Hit.exclusive (hs j)) (w j).val
  have hl : p ≤ K (v j).val (.inl j) := hp (.inl j)
  have hr : p ≤ K (w j).val (.inr j) := hp (.inr j)
  linarith

#print axioms Fits.restrict
#print axioms Reports.restrict
#print axioms Restricted.compare

end Visible
end Lines
end QuantumLearning.Stationary
