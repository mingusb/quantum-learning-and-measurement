import BlockHistory
import BlockLast
import BlockFisher

/-!
# Fisher information for a feedback tree

From the local weight-preservation laws we obtain both normalization and
the exact causal cut condition on the original tester. The final result
uses only the runtime realization on deterministic devices and private flags.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u

variable {D I A Ω : Type*} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace Wires

def replace (X : Mat D) (i j l : I) (M B C : Mat D) (k : I) : Mat D :=
  if k = i then M else if k = j then B else if k = l then C else X

omit [PartialOrder A] [StarOrderedRing A] in
theorem pack_replace (w : Wires I D A) (X : Mat D) {i j l : I} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (M B C : Mat D) :
    w.pack univ (replace X i j l M B C) = w.triple X i j l M B C := by
  rw [pack_erase w (mem_univ i), pack_erase w (show j ∈ univ.erase i by simp [hij.symm]),
    pack_erase w (show l ∈ (univ.erase i).erase j by simp [hil.symm, hjl.symm])]
  simp only [triple, replace, hij.symm, hil.symm, hjl.symm, ↓reduceIte, mul_assoc]
  congr 1
  congr 1
  congr 1
  apply pack_congr
  intro k hk
  simp only [mem_erase, mem_univ, and_true] at hk
  simp [replace, hk.1, hk.2.1, hk.2.2]

end Wires

namespace Tester.Flow

variable [Fintype Ω] {d κ : Type*} [Fintype d] [DecidableEq d]
  [Fintype κ] [DecidableEq κ] {m : Model D d} {t : Tester Ω I A} {w : Wires I D A}
  {valid : Mat D → Prop} {Q : Type u} {mass : Q → ℂ} {z : Q}

theorem normalized (h : t.Flow w valid mass univ univ (fun _ => z))
    (hz : mass z = 1) (hx : valid m.X) : t.Normalized m w :=
  (h.tail (x := fun _ => m.X) (.inl fun _ => hx) (fun _ _ => hx)).trans hz

theorem causal (h : t.Flow w valid mass univ univ (fun _ => z))
    (hx : valid m.X) (ha : ∀ B, Admissible B → valid (1 + m.signed B)) :
    t.Causal m w := by
  classical
  intro i j l hij hil hjl M hM hM' B C hB hC
  let x := fun G H => Wires.replace m.X i j l M G H
  have h₁ : valid 1 := by simpa using ha _ admissible_zero
  have good {G H} (hg : valid G) (hh : valid H) (k) (hk : k ≠ i) : valid (x G H k) := by
    simp only [x, Wires.replace, hk, ↓reduceIte]
    split_ifs <;> assumption
  have flag {G H} (hg : valid G) (hh : valid H) : Probe valid (x G H) :=
    .inr ⟨i, by simpa [x, Wires.replace] using hM,
      by simpa [x, Wires.replace] using hM', good hg hh⟩
  have he := h.cut hij hil (flag (ha _ hB) (ha _ hC)) (flag h₁ h₁)
    (good (ha _ hB) (ha _ hC)) (good h₁ h₁)
    (fun k hkj hkl => by simp [x, Wires.replace, hkj, hkl])
    (mem_univ _) (mem_univ _) (mem_univ _) rfl
  rw [univ_inter, Wires.pack_replace w m.X hij hil hjl,
    Wires.pack_replace w m.X hij hil hjl] at he
  exact he

theorem fisher_le (h : t.Flow w valid mass univ univ (fun _ => z))
    (hz : mass z = 1) (hx : valid m.X) (ha : ∀ B, Admissible B → valid (1 + m.signed B))
    (q : Coordinates d κ) :
    t.fisher q m w ≤ 12 * (Fintype.card I : ℝ) * Real.sqrt (Fintype.card I) :=
  Tester.fisher_le q (h.normalized hz hx) (h.causal hx ha)

end Tester.Flow

namespace Last

variable {B P : Type*} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]

/-- The prefix is completely depolarizing and the last-output completion
satisfies the comb trace equation. -/
def Device (X : Mat (B × P)) : Prop :=
  0 ≤ X ∧ traceOut X = (Fintype.card B : ℂ) • (1 : Mat P)

theorem device_one : Device (1 : Mat (B × P)) := ⟨zero_le_one, traceOut_one⟩

def family (H : Mat (Half B × P)) (ha : Admissible H) : Model (B × P) (Half B × P) :=
  (split P (halves B)).model H ha

theorem family_device (H : Mat (Half B × P)) (ha : Admissible H) :
    Device (family H ha).X := by
  rw [family, Split.model_X]
  exact valid (halves B) H ha

theorem family_variation (H : Mat (Half B × P)) (ha : Admissible H)
    (G : Mat (Half B × P)) (hg : Admissible G) :
    Device (1 + (family H ha).signed G) := valid (halves B) G hg

variable [Fintype Ω] {t : Tester Ω I A} {w : Wires I (B × P) A}
  {Q : Type u} {mass : Q → ℂ} {z : Q} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem crosscancel (h : t.Flow w Device mass univ univ (fun _ => z))
    (hz : mass z = 1) (H : Mat (Half B × P)) (ha : Admissible H) (i : I) :
    let m := family H ha
    let hn : t.Normalized m w := h.normalized hz (family_device H ha)
    (∑ y, t.p m w y * (Tester.post hn y).R (V m w (t.order y) i * V m w (t.order y) i)) ≤
      16 * ((Fintype.card I : ℝ) - 1) :=
  Tester.crosscancel (h.normalized hz (family_device H ha))
    (h.causal (family_device H ha) (family_variation H ha)) i

/-- Finite test, arbitrary feedback. The score directions are the √2-normalized
signed images of an arbitrary orthonormal Hermitian basis on the smaller space. -/
theorem limitedFI (h : t.Flow w Device mass univ univ (fun _ => z))
    (hz : mass z = 1) (H : Mat (Half B × P)) (ha : Admissible H)
    (q : Coordinates (Half B × P) κ) :
    t.fisher q (family H ha) w ≤ 12 * (Fintype.card I : ℝ) * Real.sqrt (Fintype.card I) :=
  h.fisher_le hz (family_device H ha) (family_variation H ha) q

end Last

#print axioms Tester.Flow.causal
#print axioms Last.crosscancel
#print axioms Last.limitedFI

end QuantumLearning.Block

