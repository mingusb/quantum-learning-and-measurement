import WordBinaryCompact

/-!
# The full binary benchmark

The maximum is attained with one accept and one reject effect per word.
This covers arbitrary finite outcomes with randomized postprocessing.
Embedding a fixed-word tester leaves its entire law unchanged.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.WordBinary
open WordFamily

variable {ι Ω : Type} {n : ι → Type} [Fintype Ω] [∀ i, Fintype (n i)]
  [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
  {H : ∀ w, Bool → Mat (Row n (slots w))}

def values (slots : Ω → Finset ι) (S : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) : Set ℝ :=
  {v | ∃ H : ∀ w, Bool → Mat (Row n (slots w)), Test slots S H ∧
    |accept slots H Y - accept slots H X| = v}

def familyT (slots : Ω → Finset ι) (S : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) : ℝ :=
  sSup (values slots S X Y)

theorem single_test (slots : Ω → Finset ι) (w : Ω) {A B : Mat (Row n (slots w))}
    (hj : Stream.joint (onWord (slots w) S) A B) :
    ∃ H : ∀ v, Bool → Mat (Row n (slots v)), Test slots S H ∧
      ∀ X, accept slots H X = rp A (Stream.tensor (onWord (slots w) X)) := by
  classical
  let H : ∀ v, Bool → Mat (Row n (slots v)) := Pi.single w (Stream.bitEffects A B)
  have he : H w = Stream.bitEffects A B := Pi.single_eq_same _ _
  have hz (v : Ω) (hv : v ≠ w) : H v = 0 := Pi.single_eq_of_ne hv _
  obtain ⟨hp,hn⟩ := hj.bit_test
  refine ⟨H, ⟨?_, ?_⟩, ?_⟩
  · intro v y
    by_cases hv : v = w
    · subst v
      rw [he]
      exact hp y
    · rw [hz v hv, Pi.zero_apply]
      exact PosSemidef.zero
  · intro X hx
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _), he, ← trace_sum, ← Matrix.sum_mul]
    · exact hn _ (fun i => hx i)
    · intro v _ hv
      simp [hz v hv]
  · intro X
    rw [accept, Finset.sum_eq_single_of_mem w (Finset.mem_univ _), he]
    · rfl
    · intro v _ hv
      simp [hz v hv, rp]

omit [∀ i, DecidableEq (n i)] in
theorem accept_continuous (slots : Ω → Finset ι) (X : ∀ i, Mat (n i)) :
    Continuous fun H : ∀ w, Bool → Mat (Row n (slots w)) => accept slots H X := by
  refine continuous_finsetSum _ fun w _ => ?_
  have hc : Continuous fun H : ∀ w, Bool → Mat (Row n (slots w)) => H w true :=
    continuous_apply_apply w true
  exact Complex.continuous_re.comp (hc.matrix_mul continuous_const).matrix_trace

theorem le_familyT (h : Test slots S H) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i)) :
    |accept slots H Y - accept slots H X| ≤ familyT slots S X Y := by
  refine le_csSup ⟨1, ?_⟩ ⟨H,h,rfl⟩
  rintro _ ⟨G, hg, rfl⟩
  exact advantage_le_one hg hx hy

theorem randomized_le {R : Ω → Type} [∀ w, Fintype (R w)]
    {G : ∀ w, R w → Mat (Row n (slots w))} {p : ∀ w, R w → ℝ}
    (h : Test slots S G) (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    (hp : ∀ w y, p w y ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ w, ∑ y, p w y * rp (G w y) (Stream.tensor (onWord (slots w) Y))) -
      ∑ w, ∑ y, p w y * rp (G w y) (Stream.tensor (onWord (slots w) X))| ≤ familyT slots S X Y := by
  simpa only [reduced_accept] using le_familyT (reduce_test h hp) hx hy

variable [∀ i, Nonempty (n i)] [Nonempty Ω]

theorem familyT_greatest (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (X Y : ∀ i, Mat (n i)) : IsGreatest (values slots S X Y) (familyT slots S X Y) := by
  obtain ⟨w⟩ := ‹Nonempty Ω›
  obtain ⟨A, B, hj, _⟩ := Stream.tAll_attained (V := onWord (slots w) S)
    (fun i => hv i) (onWord (slots w) X) (onWord (slots w) Y)
  obtain ⟨G, hg, _⟩ := single_test slots w hj
  have hc := ((accept_continuous slots Y).sub (accept_continuous slots X)).abs
  obtain ⟨P, hp, hmax⟩ := (test_compact slots S (fun _ => Bool)).exists_isMaxOn
    ⟨G, hg⟩ hc.continuousOn
  have hh : IsGreatest (values slots S X Y) |accept slots P Y - accept slots P X| := by
    refine ⟨⟨P, hp, rfl⟩, ?_⟩
    rintro _ ⟨Q, hq, rfl⟩
    exact isMaxOn_iff.mp hmax Q hq
  rwa [familyT, hh.csSup_eq]

theorem familyT_attained (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (X Y : ∀ i, Mat (n i)) :
    ∃ H : ∀ w, Bool → Mat (Row n (slots w)), Test slots S H ∧
      |accept slots H Y - accept slots H X| = familyT slots S X Y :=
  (familyT_greatest slots hv X Y).1

theorem familyT_upper (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    familyT slots S X Y ≤ min 1 (21/32 * maxK slots S X Y) := by
  obtain ⟨_, h, he⟩ := familyT_attained slots hv X Y
  exact he ▸ upper h hv hx hy

#print axioms single_test
#print axioms accept_continuous
#print axioms le_familyT
#print axioms randomized_le
#print axioms familyT_greatest
#print axioms familyT_attained
#print axioms familyT_upper

end QuantumLearning.WordBinary
