import LearnBridgeAtoms

/-!
# Exact matching of every measured mode by a finite positive line spectrum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

open Spectrum

variable (ι) in
def vacuum (hM : 0 ≤ M) : Spectrum ι M where
  ν := 0
  finite := inferInstance
  mass := by simpa using hM
  vector := 0
  strong _ := stronglyMeasurable_const
  normalized := by simp

theorem vacuum_moment (ι : Type) [Fintype ι] (hM : 0 ≤ M) (s : ℝ) :
    Moment (vacuum ι hM) s := by
  constructor
  · exact integrable_zero_measure
  simpa [vacuum] using hM

theorem vacuum_discrete (ι : Type) [Fintype ι] (hM : 0 ≤ M) :
    DiscreteLaw (vacuum ι hM).ν :=
  ⟨0,0,0,fun _ => le_rfl,by simp [vacuum,atoms]⟩

theorem Moment.discretize (h : Moment P s) (S : Finset ℤ) :
    ∃ Q : Spectrum ι M, DiscreteLaw Q.ν ∧ Moment Q s ∧
      Q.ν.real Set.univ = P.ν.real Set.univ ∧
      (∫ x, profile s x ∂Q.ν) = (∫ x, profile s x ∂P.ν) ∧
      ∀ n ∈ S, ∀ i j, Q.mode i j n = P.mode i j n := by
  let F : Option (Option (↥S × ι × ι)) → ℝ → ℂ
    | none => fun _ => 1
    | some none => fun x => profile s x
    | some (some (n,i,j)) => fun x => (weight n x : ℂ) * P.entry i j x
  have hF : ∀ i, Integrable (F i) P.ν := by
    rintro (_|_|⟨n,i,j⟩)
    · exact integrable_const _
    · exact h.integrable.ofReal
    exact P.mode_int _ _ _
  obtain ⟨ν,hd,hf,hn,he⟩ := DiscreteLaw.quadrature P.normalized F hF
  have mass : ν.real Set.univ = P.ν.real Set.univ := by
    simpa [F,integral_const] using he none
  have moments : (∫ x, profile s x ∂ν) = (∫ x, profile s x ∂P.ν) := by
    simpa only [F,integral_complex_ofReal,Complex.ofReal_inj] using he (some none)
  let Q : Spectrum ι M := ⟨ν,hf,mass.le.trans P.mass,P.vector,P.strong,hn⟩
  exact ⟨Q,hd,⟨hd.integrable _,moments.le.trans h.bound⟩,mass,moments,
    fun n hn i j => he (some (some (⟨n,hn⟩,i,j)))⟩

theorem finite_kernel (h : DiscreteLaw P.ν) :
    ∃ k : ℕ, ∃ a w : Fin k → ℝ, (∀ l, 0 ≤ w l) ∧
      ∀ i j t, P.kernel i j t =
        ∑ l, w l • (wave (-(a l)) t * inner ℂ (P.vector i (a l)) (P.vector j (a l))) := by
  obtain ⟨k,a,w,hw,he⟩ := h
  refine ⟨k,a,w,hw,fun i j t => ?_⟩
  rw [kernel,he,DiscreteLaw.integral hw]
  rfl

#print axioms Moment.discretize
#print axioms finite_kernel

end Bands
end QuantumLearning.Stationary
