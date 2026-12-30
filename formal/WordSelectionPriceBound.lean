import WordSelectionPrice

/-!
# A large additive score produces a good fixed sequence
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordFamily WordArms WordContour

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hV : ∀ i, X i = V i * (V i)ᴴ)
    (hU : ∀ i, Base (S i) (X i) (D i) (V i) (U i))
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    {M : ℝ}

def prices (S : Stream.Spaces n) (V U : ∀ i, Mat (n i)) (M : ℝ) (i : ι) :=
  Price (S i) (V i) (U i) (1/M)

include hv hx hV hU in
lemma prices_nonneg (hM : 0 < M) (i : ι) : 0 ≤ prices S V U M i := by
  obtain ⟨_,_,_,hp,_⟩ := price_attained (hv i) (hx i) (hV i) (hU i)
    (show 0 < 1/M by positivity)
  exact hp

include hv hx hV hU hr in
theorem low_price (I : Finset ι) (hM : 0 < M) (hm : WordFamily.score S X D I ≤ M^2) :
    ∑ i ∈ I, prices S V U M i ≤ 31/20 := by
  choose W d he hk hd hf hu hp using
    fun i => price_attained (hv i) (hx i) (hV i) (hU i) (show 0 < 1/M by positivity)
  have hscore := phase_of_score hv hx hM.le hm
  have h0 (i : ι) (F : Mat (n i)) (hf : tester (S i) F) : (D i * F).trace = 0 := by
    rw [trace_mul_comm, ← trace_real hf.1.isHermitian (Stream.tangent_hermitian he i),
      hr i F hf, Complex.ofReal_zero]
  apply sum_bound (d := d) hM (one_of_score hv hV he hm)
  intro l hl hl'
  choose Z y hz ho hy hy' hb hc using fun i => hp i l hl hl'
  refine ⟨y,fun i => (D i * Z i).trace.im,fun i _ => ⟨hy i,hy' i⟩,
    fun i _ => hb i,fun i _ => hc i,?_⟩
  intro a ha ha' h
  let F := fun i => ((Fintype.card (n i) : ℝ)⁻¹) • (1 : Mat (n i))
  let T := fun i => a • Z i + (1-a) • F i
  have ht (i : ι) := dilute (hx i) (uniform_tester (hv i))
    (h0 i (F i) (uniform_tester (hv i))) (hz i) (ho i) ha.le ha'
  have hb' : ∑ i ∈ I, (D i * T i).trace.im =
      a * ∑ i ∈ I, (D i * Z i).trace.im := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (ht i).2.2
  rw [Finset.mul_sum, ← hb']
  exact hscore T (fun i => a*y i) (fun i _ => ⟨(ht i).1,(ht i).2.1⟩)
    (by rwa [← Finset.mul_sum])

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.prices_nonneg
#print axioms QuantumLearning.WordSelection.low_price

