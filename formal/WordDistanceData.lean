import WordDistanceHellinger

/-!
# The two attainable types of records
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


open Receiver.Decision

structure Record where
  alphabet : Type
  finite : Fintype alphabet
  p : alphabet → ℝ
  q : alphabet → ℝ

attribute [instance] Record.finite

def Record.h (d : Record) := distSq d.p d.q

def Record.valid (d : Record) := Law d.p ∧ Law d.q

theorem Record.range {d : Record} (hd : d.valid) : d.h ∈ Icc (0:ℝ) 1 :=
  dist_range hd.1 hd.2
open Receiver.Decision

variable {ι : Type} {n : ι → Type} [Fintype ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y Z F : ∀ i, Mat (n i)}
    {t E r : ℝ}

variable [DecidableEq ι] {A : Type} [Fintype A]
  {H : A → Mat (∀ i, n i)} {G : ∀ i, n i → Mat (n i)}

def sample (X : ∀ i, Mat (n i)) (H : A → Mat (∀ i, n i)) (y : A) :=
  rp (H y) (Stream.tensor X)

def pair (X Y : ∀ i, Mat (n i)) (H : A → Mat (∀ i, n i)) : Record :=
  ⟨A,inferInstance,sample X H,sample Y H⟩

theorem sample_law (hx : ∀ i, proc (V i) (X i))
    (hp : ∀ y, (H y).PosSemidef) (ht : Stream.normalized V (∑ y, H y)) :
    Law (sample X H) := by
  refine ⟨fun y => rp_nonneg (hp y) (Stream.tensor_psd (fun i => (hx i).1)), ?_⟩
  have hh := congrArg Complex.re (ht X hx)
  simpa only [sample,rp,Matrix.sum_mul,trace_sum,Complex.re_sum,Complex.one_re] using hh

/-- Either read and store the independent records, or read a single bit
from a coherent product of local cross blocks. -/
def Fixed (V : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) (d : Record) : Prop :=
  (∃ G : ∀ i, n i → Mat (n i), (∀ i y, (G i y).PosSemidef) ∧
    (∀ i, tester (V i) (∑ y, G i y)) ∧ d = pair X Y (Stream.independent G)) ∨
  (∃ T Z u H K, WordBinary.Certificate V X Y T Z u H K ∧
    d = pair X Y (Stream.bitEffects H K))

theorem Fixed.valid {d : Record} (h : Fixed V X Y d) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) : d.valid := by
  rcases h with ⟨G,hg,ht,rfl⟩ | ⟨_,_,_,_,_,hc,rfl⟩
  · exact ⟨sample_law hx (Stream.independent_psd hg) (Stream.independent_normalized ht),
      sample_law hy (Stream.independent_psd hg) (Stream.independent_normalized ht)⟩
  · obtain ⟨hp,ht⟩ := hc.valid.bit_test
    exact ⟨sample_law hx hp ht,sample_law hy hp ht⟩

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.Record.range
#print axioms QuantumLearning.WordDistance.sample_law
#print axioms QuantumLearning.WordDistance.Fixed.valid

