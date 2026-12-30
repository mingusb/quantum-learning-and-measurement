import WordSelectionCalls
import WordBinaryNetwork

/-!
# The two linear objectives for distinguishing two assignments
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

def binary (j : Fin 32) : Menu (fun i => Mat (n i)) where
  K i := {Z | cross (S i) Z}
  x i Z := (32 / 11:ℝ) * (root32 j * ((Y i - X i) * Z).trace).re
  c i Z := (32 / 11:ℝ) * (1 - rp (mid (X i) (Y i)) Z)
  bounds i Z hz := by
    change cross _ _ at hz
    have h := (hx i).mid (hy i)
    have ht := (Complex.abs_re_le_norm _).trans (hz.disk h)
    apply Set.mem_Icc.mpr
    unfold rp
    constructor <;> linarith [abs_le.mp ht]
  idle i := by
    have h := uniform_tester (hv i)
    exact ⟨_, h.cross_self, by rw [sub_mul, trace_sub, h.2 _ (hy i), h.2 _ (hx i)]; simp,
      by rw [h.rp_eq ((hx i).mid (hy i))]; ring⟩

theorem binary_local (j : Fin 32) : Nonempty (Local (binary hv hx hy j)) := by
  apply Menu.attain
  · exact fun i => cross_compact (S i)
  · intro i
    exact continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.mul (continuous_trace_mul (Y i - X i))))
  · exact fun i => continuous_const.mul (continuous_const.sub (continuous_rp _))

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.binary_local

