import WordDistanceMenu

/-!
# One fixed experiment retains a hundredth of the optimal squared Hellinger distance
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

def best (W : Record → Prop) : ℝ := sSup (insert 0 {r | ∃ d, W d ∧ r = d.h})

theorem best_le {W : Record → Prop} (hr : 0 ≤ r) (h : ∀ d, W d → d.h ≤ r) :
    best W ≤ r := by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro _ (rfl | ⟨d,hd,rfl⟩)
  · exact hr
  · exact h d hd

theorem best_spec {W : Record → Prop} (h : ∀ d, W d → d.valid) :
    best W ∈ Icc (0:ℝ) 1 ∧ ∀ d, W d → d.h ≤ best W := by
  have hb : BddAbove (insert 0 {r | ∃ d, W d ∧ r = d.h}) := by
    refine ⟨1,?_⟩
    rintro _ (rfl | ⟨d,hd,rfl⟩)
    · exact zero_le_one
    · exact (Record.range (h d hd)).2
  exact ⟨⟨le_csSup hb (Or.inl rfl),
    best_le zero_le_one (fun d hd => (Record.range (h d hd)).2)⟩,
    fun d hd => le_csSup hb (Or.inr ⟨d,hd,rfl⟩)⟩

theorem hundred [Nonempty Ω] [∀ i, Nonempty (n i)]
    (slots : Ω → Finset ι) (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) :
    ∃ d, Available slots V X Y d ∧ best (Wide slots V X Y) ≤ 100*d.h := by
  have hs := best_spec (W := Wide slots V X Y) (fun _ hd => hd.valid hx hy)
  let b := best (Wide slots V X Y)
  rcases hs.1.1.eq_or_lt with h0 | h0
  · obtain ⟨d,hd⟩ := Available.exists_record slots hv hx hy
    exact ⟨d,hd,by linarith only [h0,(Record.range (hd.valid hx hy)).1]⟩
  by_contra! hb
  have hr : b/100 ∈ Icc (0:ℝ) (1/100) :=
    ⟨by unfold b; linarith only [h0], by unfold b; linarith only [hs.1.2]⟩
  have hh : ∀ d, Available slots V X Y d → d.h ≤ b/100 := by
    intro d hd
    unfold b
    linarith only [hb d hd]
  have hu : b ≤ 4800/49 * (b/100) := by
    refine best_le (mul_nonneg (by norm_num) hr.1) ?_
    rintro d ⟨A,a,H,h,rfl⟩
    exact bounded h hv hx hy hr hh
  change 0 < b at h0
  linarith only [hu,h0]

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.best_le
#print axioms QuantumLearning.WordDistance.best_spec
#print axioms QuantumLearning.WordDistance.hundred

