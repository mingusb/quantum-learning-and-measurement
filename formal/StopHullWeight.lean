import StopHullInsertion

/-!
# A one-slot amplitude bound with the reach probability

The local data consist of a factor V of the process and a differentiable
lift U of the tangent. A deterministic process Y majorizes U U* up to
the squared half-width. Tensoring replaces only the varied slot. The
result holds even when the probability of reaching it is zero.
-/

open Matrix Phase Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.StopHull.Tester
open WordFamily

structure Lift {d : Type} [Fintype d] [DecidableEq d] (S : Submodule ℝ (Mat d))
    (X D : Mat d) (s : ℝ) where
  V : Mat d
  U : Mat d
  Y : Mat d
  nonneg : 0 ≤ s
  physical : proc S X
  majorant : proc S Y
  factor : X = V * Vᴴ
  tangent : D = U * Vᴴ + V * Uᴴ
  bounded : ((s^2/4) • Y - U * Uᴴ).PosSemidef

variable {ι Ω : Type} {n : ι → Type} [DecidableEq ι]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {I : Finset ι} {X Y V U D : ∀ i, Mat (n i)} {s : ι → ℝ} {j : ι}

theorem inserted_bound {T : Mat (Row n I)} (ht : T.PosSemidef) (hj : j ∈ I)
    (hv : ∀ i, X i = V i * (V i)ᴴ)
    (hu : ((s j ^ 2 / 4) • Y j - U j * (U j)ᴴ).PosSemidef) :
    rp T (insertAt I V U j * (insertAt I V U j)ᴴ) ≤
      rp T (Stream.tensor (onWord I (Function.update X j (Y j)))) * (s j ^ 2 / 4) := by
  let a (i : ι) := if j = i then s j ^ 2 / 4 else 1
  let W := onWord I (Function.update V j (U j))
  let P := onWord I (Function.update X j (Y j))
  have hprod : (∏ i : I, a i) = s j ^ 2 / 4 := by
    rw [prod_coe_sort I a]
    simp [a,hj]
  have hpos (i : I) : (Stream.overlap W W i).PosSemidef :=
    posSemidef_self_mul_conjTranspose _
  have hh (i : I) : (a i • P i - Stream.overlap W W i).PosSemidef := by
    by_cases hi : j = i.val
    · subst j
      simpa only [P,W,onWord,a,ite_true,Stream.overlap,Function.update_self] using hu
    · simp only [P,W,a,ite_eq_right hi,Stream.overlap,Function.update_of_ne (Ne.symm hi),
        one_smul,hv,sub_self]
      exact PosSemidef.zero
  rw [insertAt,ite_eq_left hj,Stream.tensor_overlap,← hprod]
  exact tensor_bound (X := Stream.overlap W W) (Y := P) ht (fun i => a i) hpos hh

variable {R : Ω → Type} [Fintype Ω] [∀ w, Fintype (R w)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  {H : ∀ w, R w → Mat (Row n (slots w))}
  {B : ∀ w, Mat (Row n (slots w))}

theorem component_sq (h : Test slots S H) (hb : ∀ w, (B w)ᴴ * B w = ∑ y, H w y)
    (hx : ∀ i, proc (S i) (X i)) (hy : proc (S j) (Y j))
    (hv : ∀ i, X i = V i * (V i)ᴴ)
    (hu : ((s j ^ 2 / 4) • Y j - U j * (U j)ᴴ).PosSemidef) :
    ‖component slots B V U j‖^2 ≤ reach slots H X j * (s j ^ 2 / 4) := by
  rw [component,pack_weight hb,← reach_update h hx hy,reach,Finset.sum_mul]
  refine sum_le_sum fun w _ => ?_
  by_cases hj : j ∈ slots w
  · rw [ite_eq_left hj]
    exact inserted_bound (U := U) (s := s) (Y := Y) (h.total_psd w) hj hv hu
  · simp [insertAt,hj]

theorem component_bound (h : Test slots S H) (hb : ∀ w, (B w)ᴴ * B w = ∑ y, H w y)
    (L : ∀ i, Lift (S i) (X i) (D i) (s i)) (j : ι) :
    2 * ‖component slots B (fun i => (L i).V) (fun i => (L i).U) j‖ ≤
      s j * √(reach slots H X j) := by
  have hs := (L j).nonneg
  have hx (i) := (L i).physical
  have hh := component_sq (Y := fun i => (L i).Y) (V := fun i => (L i).V)
    (U := fun i => (L i).U) (j := j) (s := s) h hb hx (L j).majorant
    (fun i => (L i).factor) (L j).bounded
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (reach_nonneg h hx j)]
  linarith only [hh]

#print axioms inserted_bound
#print axioms component_sq
#print axioms component_bound

end QuantumLearning.StopHull.Tester
