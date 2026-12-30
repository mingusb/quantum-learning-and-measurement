import WordSelectionBinaryMenu

/-!
# Summing the local objectives before selecting a direction
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordFamily WordBinary

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

lemma binary_score (I : Finset ι) (Z : ∀ i : I, Mat (n i)) (j : Fin 32) :
    (binary hv hx hy j).score I Z =
    Stream.binaryDirected (onWord I X) (onWord I Y) (root32 j) Z := by
  simp only [Menu.score, binary, Stream.binaryDirected, Stream.binaryObjective,
    Stream.binaryCharge, Stream.binaryContrast, onWord, Finset.mul_sum, Complex.re_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  set x := ∑ i : I, (root32 j * ((Y i - X i) * Z i).trace).re
  set y := ∑ i : I, (1 - rp (mid (X i) (Y i)) (Z i))
  rw [show 1 + 32/11 * y = 32/11 * (11/32 + y) by ring, mul_div_mul_left _ _ (by norm_num)]

variable (O : Scheduler slots α) (F : ∀ j, Local (binary hv hx hy j))

def contrast (s : ℕ) (j : Fin 32) : ℝ :=
  let I := slots ((F j).chosen O s)
  Stream.binaryScore (onWord I X) (onWord I Y) ((F j).setting O s)

theorem directed (hm : ∀ w, (slots w).card ≤ m) (hs : 1 + 6 * (m:ℝ) ≤ factor s)
    (w : Ω) (b : ∀ i : slots w, Mat (n i)) (hb : ∀ i : slots w, cross (S i) (b i))
    (j : Fin 32) :
    128 / 129 * (α * Stream.binaryDirected (onWord (slots w) X)
      (onWord (slots w) Y) (root32 j) b) ≤ contrast hv hx hy O F s j := by
  have h := ((F j).guarantee O hm hs w b hb).2
  rw [binary_score, binary_score] at h
  refine h.trans (Stream.binaryDirected_le_score (V := onWord (slots ((F j).chosen O s)) S) ?_ ?_ ?_ _)
  · exact fun i => hx i
  · exact fun i => hy i
  · exact (F j).valid O s

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.binary_score
#print axioms QuantumLearning.WordSelection.directed

