import StreamFisherBit
import StreamFisherSDP

/-!
# Attainment and differentiated laws of the list parity experiment
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {X D F G Z : ∀ i, Mat (n i)} {H K : Mat (∀ i, n i)}

/-- Fixed compensated experiment. The running input only occurs in the acceptance law. -/
structure Parity (V : Spaces n) (X D F Z : ∀ i, Mat (n i)) (H K : Mat (∀ i, n i)) : Prop where
  reference : ∀ i, tester (V i) (F i)
  feasible : Z ∈ phaseSet V X
  blocks : ∀ i, cross (V i) (compensated F X Z i)
  test : joint V H K
  law : ∀ Y, (∀ i, proc (V i) (Y i)) →
    rp H (tensor Y) = phaseBit (-Complex.I) Y (compensated F X Z)
  left : rp H (tensor X) = 1/2
  right : rp K (tensor X) = 1/2
  slope : rp H (tangent X D) - rp K (tangent X D) = discount X Z * listSlope D Z
  information : fisher (bitEffects H K) X D = (discount X Z * listSlope D Z)^2

theorem realize_phase (hx : ∀ i, proc (V i) (X i)) (hd : ∀ i, (D i).IsHermitian)
    (hr : ∀ i T, tester (V i) T → rp T (D i) = 0) (hf : ∀ i, tester (V i) (F i))
    (hz : Z ∈ phaseSet V X) : ∃ H K, Parity V X D F Z H K := by
  obtain ⟨h,h₀,h₁⟩ := compensated_pair hx hd hr hf hz
  obtain ⟨H,K,hj,hY,hl,hr',hs,hi⟩ := imaginary_bit hx hd hr h (by rw [h₀,Complex.ofReal_im])
  rw [h₁] at hs hi
  exact ⟨H,K,hf,hz,h,hj,hY,hl,hr',hs,hi⟩

lemma Parity.score_le (h : Parity V X D F Z H K) (hx : ∀ i, proc (V i) (X i)) :
    phaseScore X D Z ^ 2 ≤ fisher (bitEffects H K) X D :=
  (discount_score hx h.feasible D).trans_eq h.information.symm

variable {f : ℝ → ∀ i, Mat (n i)} {t : ℝ}

/-- The nominal signed law, its actual derivative and the exact information. -/
theorem Parity.differentiated (h : Parity V (f t) D F Z H K)
    (hx : ∀ i, proc (V i) (f t i)) (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    outcomeLaw (bitEffects H K) f true t = 1/2 ∧
    outcomeLaw (bitEffects H K) f false t = 1/2 ∧
    HasDerivAt (fun x => outcomeLaw (bitEffects H K) f true x -
      outcomeLaw (bitEffects H K) f false x) (discount (f t) Z * listSlope D Z) t ∧
    lawInformation (bitEffects H K) f t = (discount (f t) Z * listSlope D Z)^2 := by
  refine ⟨h.left,h.right,?_,?_⟩
  · rw [← h.slope]
    exact (law_derivative hf (bitEffects H K) true).sub (law_derivative hf (bitEffects H K) false)
  rw [lawInformation_eq (fun i => (hx i).1) hf h.test.bit_test.1,h.information]

variable [∀ i, Nonempty (n i)] {U W : ∀ i, Mat (n i)}

/-- An optimal list block, its SDP coordinates and the resulting two-outcome test. -/
theorem attained_phase (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hd : ∀ i, (D i).IsHermitian) (hr : ∀ i T, tester (V i) T → rp T (D i) = 0) :
    ∃ Z t₁ t₂ F H K, phaseSDP V X D Z t₁ t₂ ∧
      (∀ Y a b, phaseSDP V X D Y a b → b ≤ t₂) ∧
      rSigma V X D = t₂^4 ∧ phaseScore X D Z = rSigma V X D ∧
      Parity V X D F Z H K ∧ rSigma V X D ^ 2 ≤ fisher (bitEffects H K) X D := by
  obtain ⟨Z,t₁,t₂,h,hopt,he,hs⟩ := rSigma_sdp_attained hv hx hd
  obtain ⟨H,K,hp⟩ := realize_phase hx hd hr (fun i => uniform_tester (hv i)) h.1
  refine ⟨Z,t₁,t₂,_,H,K,h,hopt,he,hs,hp,?_⟩
  exact (congrArg (fun a : ℝ => a^2) hs.symm).trans_le (hp.score_le hx)

theorem phase_lower (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0) :
    rSigma V X D ^ 2 ≤ jAll V X D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hp,hi⟩ := attained_phase hv hx (tangent_hermitian hD) hr
  exact hi.trans (fisher_le_jAll hv hx hX hD hr hp.test.bit_test.1 hp.test.bit_test.2)

#print axioms realize_phase
#print axioms Parity.differentiated
#print axioms attained_phase
#print axioms phase_lower

end Phase.Stream
