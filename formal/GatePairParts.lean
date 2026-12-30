import GatePairWeights

/-!
# Splits with many labels

All true inner products sum before taking moduli. This gives an
inequality for the moduli, from which proportional trimming recovers
a real split with all branch likelihoods unchanged.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Gram

variable {r : Type} [Fintype r] {G H : Gram} {P : r → Gram}

structure Parts (G : Gram) (P : r → Gram) : Prop where
  left : G.a = ∑ i, (P i).a
  right : G.b = ∑ i, (P i).b
  cross : G.c = ∑ i, (P i).c

structure Relaxed (G : Gram) (P : r → Gram) : Prop where
  left : G.a = ∑ i, (P i).a
  right : G.b = ∑ i, (P i).b
  cross : G.c ≤ ∑ i, (P i).c

theorem Parts.relaxed (h : G.Parts P) : G.Relaxed P := ⟨h.left,h.right,h.cross.le⟩

theorem Relaxed.pre (h : H.Relaxed P) (hc : G.Covers H) : G.Relaxed P :=
  ⟨hc.left.trans h.left,hc.right.trans h.right,hc.cross.trans h.cross⟩

theorem Relaxed.mass (h : G.Relaxed P) : (∑ i, (P i).mass) = G.mass := by
  simp only [Gram.mass,h.left,h.right,Finset.sum_add_distrib]

theorem Parts.bound (h : G.Parts P) (i : r) : (P i).mass ≤ G.mass :=
  (Finset.single_le_sum (fun k _ => (P k).mass_nonneg)
    (Finset.mem_univ i)).trans_eq h.relaxed.mass

theorem Parts.scale (h : G.Parts P) {x : ℝ} (hx : 0 ≤ x) :
    (G.scale x hx).Parts (fun i => (P i).scale x hx) := by
  constructor <;> simp only [Gram.scale,h.left,h.right,h.cross,Finset.mul_sum]

theorem Relaxed.exact_split (h : G.Relaxed P) :
    ∃ R : r → Gram, G.Parts R ∧ ∀ i, (R i).Covers (P i) := by
  let t := ∑ i, (P i).c
  have hs : G.c ≤ t := h.cross
  obtain ⟨x,hx,hu,he⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ x*t = G.c := by
    rcases (G.hc.trans hs).eq_or_lt with e|e
    · exact ⟨0,le_rfl,zero_le_one,by rw [zero_mul]; exact G.hc.antisymm (hs.trans_eq e.symm)⟩
    · exact ⟨G.c/t,div_nonneg G.hc e.le,(div_le_one e).mpr hs,div_mul_cancel₀ _ e.ne'⟩
  have lo i := mul_nonneg hx (P i).hc
  have hi i := mul_le_of_le_one_left (P i).hc hu
  refine ⟨fun i => (P i).trim (x*(P i).c) (lo i) (hi i),
    ⟨h.left,h.right,?_⟩,fun i => ⟨rfl,rfl,hi i⟩⟩
  exact he.symm.trans (Finset.mul_sum ..)

theorem Parts.single (G : Gram) (j : r) [DecidableEq r] :
    G.Parts (fun i => if i = j then G else 0) := by
  constructor <;> simp [apply_ite Gram.a,apply_ite Gram.b,apply_ite Gram.c,
    show (0 : Gram).a = 0 from rfl,show (0 : Gram).b = 0 from rfl,
    show (0 : Gram).c = 0 from rfl]

theorem Split.bool {A B : Gram} (h : G.Split A B) :
    G.Parts (fun i : Bool => if i then B else A) := by
  constructor <;> simp [h.left,h.right,h.cross,add_comm]

theorem Split.three {A B : Gram} (h : G.Split A B) : G.Parts ![A,B,0] := by
  constructor <;> simp [Fin.sum_univ_three,h.left,h.right,h.cross,
    show (0 : Gram).a = 0 from rfl,show (0 : Gram).b = 0 from rfl,
    show (0 : Gram).c = 0 from rfl]

end Gram

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gram.Parts.bound
#print axioms QuantumLearning.GatePair.Gram.Relaxed.exact_split
#print axioms QuantumLearning.GatePair.Gram.Split.three
