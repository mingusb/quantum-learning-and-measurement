import LearnBridgeChains
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Order.Preorder.Finite

/-!
# Probability of a long decreasing subword

Place an arbitrary probability distribution on the alphabet and sample
positions independently. A fixed set of q positions can be in strictly
decreasing order in at most one of its q factorial permutations.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] {t : ℕ}

def iid (p : D → ℝ) (w : Fin t → D) := ∏ i, p (w i)

omit [Fintype D] in
theorem iid_nonneg {p : D → ℝ} (hp : ∀ a, 0 ≤ p a) (w : Fin t → D) : 0 ≤ iid p w :=
  prod_nonneg fun i _ => hp (w i)

theorem iid_sum {p : D → ℝ} (t : ℕ) (hp : ∑ a, p a = 1) :
    ∑ w : Fin t → D, iid p w = 1 := by
  rw [← show (∏ _i : Fin t, ∑ a, p a) = ∑ w : Fin t → D, iid p w from
    Fintype.prod_sum (fun (_ : Fin t) (a : D) => p a)]
  simp only [hp, prod_const_one]

def shuffle (s : Finset (Fin t)) (x : (Fin t → D) × Equiv.Perm s) : Fin t → D :=
  x.1 ∘ Equiv.Perm.ofSubtype (p := (· ∈ s)) x.2

theorem shuffle_unique {s : Finset (Fin t)} {v w : Fin t → D} {σ τ : Equiv.Perm s}
    (hv : StrictAntiOn (letter ∘ v) (s : Set (Fin t)))
    (hw : StrictAntiOn (letter ∘ w) (s : Set (Fin t)))
    (he : shuffle s (v, σ) = shuffle s (w, τ)) : (v, σ) = (w, τ) := by
  have he' (i : s) : v (σ i) = w (τ i) := by
    simpa only [shuffle, Function.comp_apply, Equiv.Perm.ofSubtype_apply_coe] using
      congrFun he (i : Fin t)
  have hm : StrictMono (fun i => τ (σ.symm i)) := by
    intro i j hij
    by_contra! h
    have h' := hw.antitoneOn (τ (σ.symm j)).property (τ (σ.symm i)).property h
    simp only [Function.comp_apply, ← he', Equiv.apply_symm_apply] at h'
    exact (hv i.property j.property hij).not_ge h'
  have hστ : τ = σ := by
    apply Equiv.ext
    intro i
    simpa using congrFun hm.eq_id (σ i)
  subst τ
  have hvw : v = w := by
    funext i
    obtain ⟨j, rfl⟩ := (Equiv.Perm.ofSubtype (p := (· ∈ s)) σ).surjective i
    exact congrFun he j
  rw [hvw]

open scoped Classical in
def decreasing (D : Type*) [Fintype D] (s : Finset (Fin t)) :=
  univ.filter fun v : Fin t → D => StrictAntiOn (letter ∘ v) (s : Set (Fin t))

theorem decreasing_probability (s : Finset (Fin t)) {p : D → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    (∑ v ∈ decreasing D s, iid p v) * s.card.factorial ≤ 1 := by
  classical
  let S := decreasing D s ×ˢ (univ : Finset (Equiv.Perm s))
  have hin : Set.InjOn (shuffle (D := D) s) (S : Set ((Fin t → D) × Equiv.Perm s)) := by
    rintro ⟨v, σ⟩ hv ⟨w, τ⟩ hw he
    exact shuffle_unique (mem_filter.mp (mem_product.mp hv).1).2
      (mem_filter.mp (mem_product.mp hw).1).2 he
  calc
    _ = ∑ x ∈ S, iid p (shuffle s x) := by
      rw [show S = _ from rfl, sum_product, Finset.sum_mul]
      apply sum_congr rfl
      intro v _
      have he (σ : Equiv.Perm s) : iid p (shuffle s (v, σ)) = iid p v :=
        Equiv.prod_comp (Equiv.Perm.ofSubtype (p := (· ∈ s)) σ) (fun i => p (v i))
      simp only [he, sum_const, card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul]
      rw [mul_comm]
    _ = ∑ w ∈ S.image (shuffle s), iid p w := (sum_image hin).symm
    _ ≤ ∑ w : Fin t → D, iid p w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => iid_nonneg hp w
    _ = 1 := iid_sum t hs

open scoped Classical in
def falling (D : Type*) [Fintype D] (t q : ℕ) :=
  univ.filter (fun v : Fin t → D => Bad q v)

theorem sum_biUnion_bound {ι Ω : Type*} [DecidableEq Ω] (U : Finset ι)
    (S : ι → Finset Ω) {f : Ω → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ w ∈ U.biUnion S, f w ≤ ∑ i ∈ U, ∑ w ∈ S i, f w := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | @insert i U hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have hh : ∑ w ∈ S i ∪ U.biUnion S, f w + ∑ w ∈ S i ∩ U.biUnion S, f w =
        ∑ w ∈ S i, f w + ∑ w ∈ U.biUnion S, f w := sum_union_inter
    have hpos : 0 ≤ ∑ w ∈ S i ∩ U.biUnion S, f w := sum_nonneg fun w _ => hf w
    linarith only [hh, hpos, ih]

theorem falling_probability (t q : ℕ) {p : D → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) :
    ∑ v ∈ falling D t q, iid p v ≤ (t.choose q : ℝ) / q.factorial := by
  classical
  let U := powersetCard q (univ : Finset (Fin t))
  have sub : falling D t q ⊆ U.biUnion (decreasing D) := by
    intro v hv
    obtain ⟨s, hc, ha⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hc⟩,
      mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  calc
    _ ≤ ∑ v ∈ U.biUnion (decreasing D), iid p v :=
      sum_le_sum_of_subset_of_nonneg sub fun v _ _ => iid_nonneg hp v
    _ ≤ ∑ s ∈ U, ∑ v ∈ decreasing D s, iid p v :=
      sum_biUnion_bound _ _ (iid_nonneg hp)
    _ ≤ ∑ _s ∈ U, (1 : ℝ) / q.factorial := by
      apply sum_le_sum
      intro s hs'
      rw [← (mem_powersetCard.mp hs').2, le_div_iff₀ (by positivity)]
      exact decreasing_probability s hp hs
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      simp [U, card_powersetCard]

#print axioms shuffle_unique
#print axioms decreasing_probability
#print axioms falling_probability

end QuantumLearning.Block.Learn
