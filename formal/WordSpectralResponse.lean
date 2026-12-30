import WordSpectralProduct
import UnitaryTester

/-!
# Joint responses on a family of unitary assignments
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory
open Real

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {o : Ω → Type} [DecidableEq ι] [Fintype Ω] [∀ w, Fintype (o w)]

abbrev Row (n : ι → Type) (I : Finset ι) := ∀ i : I, n i × n i
abbrev Gates (n : ι → Type) := ∀ i, Mat (n i)
abbrev Blocks (n : ι → Type) (slots : Ω → Finset ι) (o : Ω → Type) :=
  ∀ w, Matrix (o w) (Row n (slots w)) ℂ
abbrev Output (o : Ω → Type) := EuclideanSpace ℂ (Σ w, o w)

def input (I : Finset ι) (U : Gates n) (j : Row n I) : ℂ :=
  ∏ i : I, choiKet (U i) (j i)

def response (A : Blocks n slots o) (U : Gates n) : Output o :=
  WithLp.toLp 2 (fun p => (A p.1 *ᵥ input (slots p.1) U) p.2)

def Valid (U : Gates n) := ∀ i, (U i)ᴴ * (U i) = 1

def Normalized (A : Blocks n slots o) :=
  ∀ U, Valid U → ‖response A U‖^2 = 1

def Covered (slots : Ω → Finset ι) (a : ι → ℝ) (b : ℝ) :=
  ∀ w, ∑ i ∈ slots w, a i ≤ b

variable {a : ι → ℝ} {b : ℝ} {A : Blocks n slots o} {U : ℝ → Gates n}

omit [∀ i, DecidableEq (n i)] in
theorem response_band (hc : Covered slots a b)
    (hu : ∀ i j k, Band (a i) (fun t => U t i j k)) :
    Band b (fun t => response A (U t)) := by
  apply ket_band
  rintro ⟨w,l⟩
  have hp (j : Row n (slots w)) : Band b (fun t => input (slots w) (U t) j) := by
    have h := prod_band (a := fun i : slots w => a i)
      (h := fun i t => choiKet (U t i) (j i))
      (fun i => hu i (j i).1 (j i).2) Finset.univ
    exact h.mono ((Finset.sum_coe_sort (slots w) a).trans_le (hc w))
  exact sum_band (g := fun j t => A w l j * input (slots w) (U t) j)
    (fun j => (hp j).const_mul _)

theorem Normalized.upper (h : Normalized A) (hc : Covered slots a b)
    (hu : ∀ i j k, Band (a i) (fun t => U t i j k)) (hv : ∀ t, Valid (U t)) :
    (b ≤ π/2 →
      cos b ≤ (⟪response A (U (-1/2)), response A (U (1/2))⟫_ℂ).re) ∧
    ‖deriv (fun t => response A (U t)) 0‖^2 ≤ b^2 := by
  have ha := response_band (A := A) hc hu
  have hn (t : ℝ) := h _ (hv t)
  exact ⟨fun hb => ha.endpoint_bound hb hn,ha.deriv_bound hn⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.response_band
#print axioms QuantumLearning.WordSpectral.Normalized.upper

