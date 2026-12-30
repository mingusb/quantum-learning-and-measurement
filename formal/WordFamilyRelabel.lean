import WordFamilyOrder

/-!
# Ordered tensor products give the same outcome laws

An allowed word can be supplied as an injection of positions into
slots. The basis indexed by those positions differs from the basis
indexed by the slot set only by a permutation.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily.Ordered

variable {ι α : Type} [Fintype α] {n : ι → Type}

def sites (s : α ↪ ι) : Finset ι := Finset.univ.map s

def positions (s : α ↪ ι) : α ≃ sites s :=
  Equiv.ofBijective (fun i => ⟨s i,Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact s.injective (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact ⟨j,rfl⟩)

abbrev Basis (n : ι → Type) (s : α ↪ ι) := ∀ i, n (s i)

def perm (n : ι → Type) (s : α ↪ ι) : Row n (sites s) ≃ Basis n s :=
  (Equiv.piCongrLeft (fun i : sites s => n i) (positions s)).symm

def pull (s : α ↪ ι) (G : Mat (Basis n s)) : Mat (Row n (sites s)) :=
  G.submatrix (perm n s) (perm n s)

def push (s : α ↪ ι) (H : Mat (Row n (sites s))) : Mat (Basis n s) :=
  H.submatrix (perm n s).symm (perm n s).symm

theorem pull_push (s : α ↪ ι) (H : Mat (Row n (sites s))) : pull s (push s H) = H := by
  ext i j
  simp only [pull,push, Matrix.submatrix_apply, Equiv.symm_apply_apply]

variable [∀ i, Fintype (n i)] [DecidableEq ι] [DecidableEq α]

theorem pairing (s : α ↪ ι) (G : Mat (Basis n s)) (X : ∀ i, Mat (n i)) :
    (pull s G * Stream.tensor (onWord (sites s) X)).trace =
      (G * Stream.tensor (fun i => X (s i))).trace := by
  unfold trace
  refine Fintype.sum_equiv (perm n s) _ _ fun i => ?_
  rw [diag_apply, diag_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (perm n s) _ _ fun j => ?_
  apply congrArg (G (perm n s i) (perm n s j) * ·)
  exact ((positions s).prod_comp (fun k : sites s => X k (j k) (i k))).symm

theorem law_eq {E : Type} (s : α ↪ ι) (G : E → Mat (Basis n s))
    (f : ℝ → ∀ i, Mat (n i)) (y : E) :
    Stream.outcomeLaw (fun a => pull s (G a)) (fun x => onWord (sites s) (f x)) y =
      Stream.outcomeLaw G (fun x i => f x (s i)) y := by
  funext x
  rw [Stream.outcomeLaw, Stream.outcomeLaw, rp, rp, pairing]

theorem info_eq {E : Type} [Fintype E] (s : α ↪ ι) (G : E → Mat (Basis n s))
    (f : ℝ → ∀ i, Mat (n i)) (t : ℝ) :
    Stream.lawInformation (fun a => pull s (G a)) (fun x => onWord (sites s) (f x)) t =
      Stream.lawInformation G (fun x i => f x (s i)) t := by
  simp only [Stream.lawInformation, law_eq]

variable [∀ i, DecidableEq (n i)]

omit [DecidableEq ι] [DecidableEq α] in
theorem score_eq (s : α ↪ ι) (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) :
    score S X D (sites s) = max (∑ i, jStar (S (s i)) (X (s i)) (D (s i)))
      (Stream.rSigma (fun i => S (s i)) (fun i => X (s i)) (fun i => D (s i)) ^ 2) :=
  score_reindex (positions s) S X D

end QuantumLearning.WordFamily.Ordered

#print axioms QuantumLearning.WordFamily.Ordered.pairing
#print axioms QuantumLearning.WordFamily.Ordered.law_eq
#print axioms QuantumLearning.WordFamily.Ordered.info_eq
#print axioms QuantumLearning.WordFamily.Ordered.score_eq
