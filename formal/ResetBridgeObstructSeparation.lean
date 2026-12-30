import ResetBridgeObstructClassical
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]

omit [Nonempty n] in
theorem Preset.trial {p₀ p₁ : ℕ → ℝ} (hs : Preset V L X Y ε)
    (h : ∀ m ∈ l, Paired V X Y m (p₀ m) (p₁ m)) (hl : l ∈ L)
    {d : Word l.length → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1) :
    |Compete.average (Compete.trial l p₁) d - Compete.average (Compete.trial l p₀) d| ≤ ε := by
  obtain ⟨Ω,_,U,e,hU,hX,hY⟩ := paired_run h
  have hu := hs l hl hU (d ∘ e) (fun i => hd (e i))
  have ha : expect U (d ∘ e) X = Compete.average (Compete.trial l p₀) d :=
    Fintype.sum_equiv e _ _ fun i => by rw [hX,mul_comm]; rfl
  have hb : expect U (d ∘ e) Y = Compete.average (Compete.trial l p₁) d :=
    Fintype.sum_equiv e _ _ fun i => by rw [hY,mul_comm]; rfl
  rwa [ha,hb] at hu

omit [Nonempty n] in
theorem Flag.separate (h : Flag V A B) (hl : l ∈ L) (hm : 0 < l.sum)
    (hu : u ∈ Set.Icc (0:ℝ) (1/4)) (he : 2*ε < u/2) :
    ¬ Preset V L (blend A B (rate l.sum 0)) (blend A B (rate l.sum u)) (2*ε) := by
  classical
  intro hs
  have hm' : (1:ℝ) ≤ l.sum := by exact_mod_cast hm
  have hp := rate_zero hm'
  have hq := rate_mem hm' hu
  have hb := hs.trial (p₀ := fun m => (1-rate l.sum 0)^m)
    (p₁ := fun m => (1-rate l.sum u)^m)
    (fun m _ => h.paired m ⟨hp.1.le,hp.2.le⟩ ⟨hq.1.le,hq.2.le⟩) hl
    (d := fun x => if x = (fun _ => true) then 1 else 0) (fun x => by split <;> simp)
  simp only [Compete.average,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte,trial_all] at hb
  rw [abs_sub_comm] at hb
  exact he.not_ge ((rate_gap hm hu).trans ((le_abs_self _).trans hb))

omit [Nonempty n] in
theorem Rotor.separate (h : Rotor V F) (hl : l ∈ L) (ht : squares l * θ^2 ≤ 1/128)
    (he : 2*ε < √(squares l) * |θ| / 10) :
    ¬ Preset V L (F 0) (F θ) (2*ε) := by
  intro hs
  have hb : Compete.gain (signal (durations l) θ) ≤ 2*ε := by
    rw [← gain_identity]
    exact (le_abs_self _).trans (hs.trial (p₀ := fun _ => 1/2)
      (p₁ := fun m => (1+sin (m*θ))/2) (fun m _ => h.paired m θ) hl
      (detect_unit (signal (durations l) θ)))
  rw [← durations_energy] at ht he
  exact he.not_ge ((gain_sine ht).trans hb)

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.Preset.trial
#print axioms QuantumLearning.Reset.Reuse.Compete.Flag.separate
#print axioms QuantumLearning.Reset.Reuse.Compete.Rotor.separate
