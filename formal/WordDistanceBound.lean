import WordDistanceControl

/-!
# A comparison with arbitrary normalized families of word measurements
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

omit [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem ends (X Y : ∀ i, Mat (n i)) :
    segment X Y 0 = X ∧ segment X Y 1 = Y := by
  constructor <;> funext i <;> simp [segment,blend]

theorem bounded [Nonempty Ω] [∀ i, Nonempty (n i)] (h : Test slots V H)
    (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hr : r ∈ Icc (0:ℝ) (1/100))
    (hh : ∀ d, Available slots V X Y d → d.h ≤ r) :
    (both slots H X Y).h ≤ 4800/49*r := by
  let p := fun (a : Σ w, A w) t => output slots H (segment X Y t) a
  have hb : PathBound p r := by
    refine ⟨hr.1,smooth slots H X Y,fun _ ht => lawful h hx hy ht,?_,?_⟩
    · intro t ht a
      exact h.null_deriv ht (process hx hy) (diff X Y t) a.1 a.2
    · intro t ht
      rw [info,Fintype.sum_sigma]
      exact upper h hv hx hy ht hr hh
  have hd := hb.distance
  unfold p at hd
  rw [(ends X Y).1,(ends X Y).2] at hd
  exact hd

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.ends
#print axioms QuantumLearning.WordDistance.bounded

