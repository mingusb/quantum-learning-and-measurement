import CombFactorCorrection
import CombFactorOpen

/-!
# Positive exact reconstruction from finitely many samples

Entrywise corrections are symmetrized to maintain Hermiticity. They
remain strictly positive for large sample counts. The normalization is
absorbed into the sampled matrices, so all weights are squared moduli.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {M : ℂ → Matrix I I ℂ}

def symmetricEntry (a b : ℂ) : ℂ := (1 / 2) * (a + conj b)

theorem symmetricEntry_self {a b : ℂ} (h : conj b = a) : symmetricEntry a b = a := by
  rw [symmetricEntry, h]
  ring

theorem symmetricEntry_conj (a b : ℂ) : conj (symmetricEntry a b) = symmetricEntry b a := by
  simp [symmetricEntry, add_comm, map_ofNat]

theorem symmetricEntry_sum {L : ℕ} {z : boundary} {a b : boundary → ℂ} {x y : ℂ}
    (ha : ∑ t : Fin (sampleCount L), kernel L z (sample L t) * a (sample L t) = mass L * x)
    (hb : ∑ t : Fin (sampleCount L), kernel L z (sample L t) * b (sample L t) = mass L * y)
    (h : conj y = x) :
    ∑ t : Fin (sampleCount L), kernel L z (sample L t) *
      symmetricEntry (a (sample L t)) (b (sample L t)) = mass L * x := by
  have hb' := congrArg (conj : ℂ → ℂ) hb
  simp only [map_sum, map_mul, kernel_real, mass_conj, h] at hb'
  calc
    _ = (1/2 : ℂ) * ((∑ t : Fin (sampleCount L), kernel L z (sample L t) * a (sample L t)) +
        ∑ t : Fin (sampleCount L), kernel L z (sample L t) * conj (b (sample L t))) := by
      rw [← sum_add_distrib, Finset.mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      rw [symmetricEntry, mul_left_comm, mul_add (kernel _ _ _)]
    _ = _ := by rw [ha, hb']; ring

theorem sample_positive (ht : TrigMatrix M) (hp : ∀ z ∈ boundary, (M z).PosDef) :
    ∃ (L : ℕ) (u : boundary → Matrix I I ℂ), 0 < L ∧
      (∀ z, (u z).PosDef) ∧
      ∀ (z : boundary) (i j : I), ∑ t : Fin (sampleCount L),
        kernel L z (sample L t) * u (sample L t) i j = mass L * M z i j := by
  choose g hlim he using fun i j =>
    correctable_trig (f := fun z => M z i j) (ht i j).1 (ht i j).2
  let u := fun L z => Matrix.of fun i j => symmetricEntry (g i j L z) (g j i L z)
  have hh : ∀ L z, (u L z).IsHermitian := by
    intro L z
    ext i j
    exact symmetricEntry_conj _ _
  have hm : ∀ (z : boundary) (i j : I), conj (M z j i) = M z i j :=
    fun z i j => congrArg (fun A : Matrix I I ℂ => A i j) (hp z z.property).isHermitian.eq
  have hu : ∀ᶠ L in atTop, ∀ z, (u L z).PosDef := by
    apply positive_approximants hp hh
    intro i j z
    have h := ((hlim i j z).add
      ((Complex.continuous_conj.tendsto _).comp (hlim j i z))).const_mul (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) * (M z i j + conj (M z j i)) = M z i j from
      symmetricEntry_self (hm z i j)] at h
    exact h
  obtain ⟨L, hp', hl, he'⟩ := (hu.and ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => he i j))).exists
  exact ⟨L, u L, hl, hp', fun z i j =>
    symmetricEntry_sum (he' i j z) (he' j i z) (hm z i j)⟩

theorem sample_scaled (ht : TrigMatrix M) (hp : ∀ z ∈ boundary, (M z).PosDef) :
    ∃ (L : ℕ) (B : Fin (sampleCount L) → Matrix I I ℂ),
      (∀ t, (B t).PosSemidef) ∧
      ∀ (z : boundary) (i j : I), ∑ t : Fin (sampleCount L),
        kernel L z (sample L t) * B t i j = M z i j := by
  obtain ⟨L, u, hl, hu, he⟩ := sample_positive ht hp
  let c := ((sampleCount L : ℝ) * L)⁻¹
  have hs : 0 < sampleCount L := by unfold sampleCount; omega
  have hc : 0 ≤ c := by unfold c; positivity
  have heq : (c : ℂ) = (mass L)⁻¹ := by simp [c, mass]
  have hne : mass L ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hs.ne') (Nat.cast_ne_zero.mpr hl.ne')
  refine ⟨L, fun t => c • u (sample L t), fun _ => (hu _).posSemidef.smul hc, ?_⟩
  intro z i j
  calc
    _ = (c : ℂ) * ∑ t : Fin (sampleCount L), kernel L z (sample L t) * u (sample L t) i j := by
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun t _ => ?_)
      simp only [Matrix.smul_apply, Complex.real_smul]
      rw [mul_left_comm]
    _ = _ := by rw [he, heq, inv_mul_cancel_left₀ hne]

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.sample_scaled

