import WordFamilyTen

/-!
# Enumerating the selected devices

The two design values are invariant under any enumeration of the
slots. Consequently the experiment can respect the order attached
to the label of the chosen word, even if several labels use the same set.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

section Reindex

variable {α β : Type} [Fintype α] [Fintype β] {n : β → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

theorem phase_reindex (e : α ≃ β) (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) :
    Stream.rSigma (fun i => S (e i)) (fun i => X (e i)) (fun i => D (e i)) =
      Stream.rSigma S X D := by
  let r := fun (Z : ∀ i, Mat (n i)) (i : α) => Z (e i)
  have hs : Function.Surjective r := (Equiv.piCongrLeft (fun i => Mat (n i)) e).symm.surjective
  have hl (Z : ∀ i, Mat (n i)) : Stream.listLoss (r X) (r Z) = Stream.listLoss X Z :=
    e.sum_comp (fun i => 1-rp (X i) (Z i))
  have hp (Z : ∀ i, Mat (n i)) :
      Stream.phaseScore (r X) (r D) (r Z) = Stream.phaseScore X D Z := by
    have hh : Stream.listSlope (r D) (r Z) = Stream.listSlope D Z :=
      e.sum_comp (fun i => (D i * Z i).trace.im)
    rw [Stream.phaseScore, Stream.phaseScore, hl, hh]
  have hm (Z : ∀ i, Mat (n i)) :
      r Z ∈ Stream.phaseSet (fun i => S (e i)) (r X) ↔ Z ∈ Stream.phaseSet S X := by
    unfold Stream.phaseSet
    simp only [Set.mem_ofPred_eq, hl]
    exact and_congr (e.forall_congr_right (q := fun i => cross (S i) (Z i)))
      (and_congr (e.forall_congr_right (q := fun i => (X i * Z i).trace.im = 0)) Iff.rfl)
  unfold Stream.rSigma
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨Z,hz,he⟩
    obtain ⟨Y,rfl⟩ := hs Z
    exact ⟨Y,(hm Y).mp hz,(hp Y).symm.trans he⟩
  · rintro ⟨Z,hz,he⟩
    exact ⟨r Z,(hm Z).mpr hz,(hp Z).trans he⟩

end Reindex

variable {ι Ω α : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {X D : ∀ i, Mat (n i)} {I : Finset ι}

theorem score_reindex [Fintype α] (e : α ≃ I) (S : Stream.Spaces n) (X D : ∀ i, Mat (n i)) :
    score S X D I =
      max (∑ i, jStar (S (e i)) (X (e i)) (D (e i)))
        (Stream.rSigma (fun i => S (e i)) (fun i => X (e i)) (fun i => D (e i)) ^ 2) := by
  have he : ∑ i, jStar (S (e i)) (X (e i)) (D (e i)) =
      ∑ i ∈ I, jStar (S i) (X i) (D i) :=
    (e.sum_comp (fun i : I => jStar (S i) (X i) (D i))).trans
      (Finset.sum_coe_sort I (fun i => jStar (S i) (X i) (D i)))
  rw [score, he, phase_reindex e (onWord I S) (onWord I X) (onWord I D)]

variable [∀ i, Nonempty (n i)]

theorem empty_score (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (D : ∀ i, Mat (n i)) : score S X D ∅ = 0 := by
  let I := (∅ : Finset ι)
  obtain ⟨Z,_,he⟩ := (Stream.rSigma_greatest (V := onWord I S) (X := onWord I X)
    (fun i => hv i) (fun i => hx i) (onWord I D)).1
  have hz : Stream.phaseScore (onWord I X) (onWord I D) Z = 0 := by
    simp [I, Stream.phaseScore, Stream.listSlope]
  change score S X D I = _
  rw [score, ← he, hz]
  simp [I]

theorem nonempty_winner [Fintype Ω] [Nonempty Ω] (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (D : ∀ i, Mat (n i))
    {slots : Ω → Finset ι} (hn : ∃ w, (slots w).Nonempty) :
    ∃ w, (slots w).Nonempty ∧ benchmark slots S X D = score S X D (slots w) := by
  obtain ⟨w,he⟩ := winning_word slots S X D
  by_cases h : (slots w).Nonempty
  · exact ⟨w,h,he⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp h, empty_score hv hx] at he
  obtain ⟨v,hv'⟩ := hn
  exact ⟨v,hv',le_antisymm (he.trans_le (score_nonneg _ _ _ _)) (score_le _ _ _ _ v)⟩

end QuantumLearning.WordFamily

#print axioms QuantumLearning.WordFamily.phase_reindex
#print axioms QuantumLearning.WordFamily.score_reindex
#print axioms QuantumLearning.WordFamily.empty_score
#print axioms QuantumLearning.WordFamily.nonempty_winner
