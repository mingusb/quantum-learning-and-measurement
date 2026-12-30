import ResetBridgeDelay

/-!
# Fixed product suffixes and arbitrary intermediate measurements
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Tree
variable {n : ℕ} {γ : Angle} {t : Tree} {G : Gram}


lemma product_range (γ : Angle) (l : List ℕ) : product γ l ∈ Set.Icc (0:ℝ) 1 := by
  induction l with
  | nil => simp [product]
  | cons n l ih =>
    change γ.ks n * product γ l ∈ _
    exact ⟨mul_nonneg (γ.ks_nonneg n) ih.1,(mul_le_of_le_one_left ih.1 (γ.ks_le _)).trans ih.2⟩

theorem series_overlap (γ : Angle) (l : List ℕ) (t : Tree) :
    (series γ l t).overlap = product γ l * t.overlap := by
  induction l with
  | nil => simp [product,series]
  | cons n l ih =>
    rw [series,delay_overlap,ih,← mul_assoc]
    rfl

theorem chain_score (γ : Angle) (l : List ℕ) (a d : Bool) (G : Gram) :
    (chain γ l).value a d G = G.score (product γ l) := by
  refine le_antisymm ?_ (le_trans (le_of_eq ?_) ((chain γ l).stopping a d G))
  · induction l generalizing G with
    | nil => simp [chain,series,terminal,product]
    | cons n l ih =>
      change (delay γ n (chain γ l)).value a d G ≤ G.score (γ.ks n * product γ l)
      cases n with
      | zero => rw [delay,Angle.ks_zero,one_mul]; exact ih G
      | succ n =>
        obtain ⟨P,hP,he⟩ := delay_step γ n (chain γ l) a d G
        rw [he]
        have hr : γ.ks (n+1) * product γ l ∈ Set.Icc (0:ℝ) 1 := product_range γ ((n+1)::l)
        refine le_trans ?_ (hP.relaxed.contrast hr.1 hr.2)
        exact Finset.sum_le_sum fun i _ => (ih _).trans
          ((fixed_score _ _ _ _).trans_le ((P i).to_keep a |>.score _))
  · rw [declared,chain,series_overlap,overlap,mul_one]

theorem delay_carry (γ : Angle) (n : ℕ) (t : Tree) (d : Bool) (G : Gram) :
    t.value true d (G.schur (Gram.fresh.calls γ n)) ≤ (delay γ n t).value true d G := by
  cases n with
  | zero =>
    have he : G.schur (Gram.fresh.calls γ 0) = G :=
      Gram.ext (mul_one _) (mul_one _) (mul_one _)
    rw [he,delay]
  | succ _ => exact delay_lower _ _ _ _ _ _

theorem series_carry (γ : Angle) (l : List ℕ) (t : Tree) (d : Bool) (G : Gram) :
    t.value true d (G.reduce (product_range γ l)) ≤ (series γ l t).value true d G := by
  induction l generalizing G with
  | nil =>
    have he : G.reduce (product_range γ []) = G :=
      Gram.ext rfl rfl (mul_one _)
    rw [he,series]
  | cons n l ih =>
    rw [series]
    refine le_trans ?_ ((ih _).trans (delay_carry γ n _ _ G))
    have he : G.reduce (product_range γ (n::l)) =
        (G.schur (Gram.fresh.calls γ n)).reduce (product_range γ l) := by
      apply Gram.ext
      · exact (show G.a*(Gram.fresh.calls γ n).a = G.a by
          rw [Gram.calls_left];exact mul_one _).symm
      · exact (show G.b*(Gram.fresh.calls γ n).b = G.b by
          rw [Gram.calls_right];exact mul_one _).symm
      · change G.c*(γ.ks n * product γ l) = G.c*(Gram.fresh.calls γ n).c*product γ l
        rw [Gram.calls_fresh,mul_assoc]
        rfl
    rw [he]

end Tree
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Tree.chain_score
#print axioms QuantumLearning.GatePair.Tree.series_carry
