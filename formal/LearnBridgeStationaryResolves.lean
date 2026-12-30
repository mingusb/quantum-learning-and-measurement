import LearnBridgeStationaryDecoder
import LearnBridgeRecordMeasure

/-!
# The two-qubit binary settings determine all bounded receiver responses uniformly
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Readout
open scoped Classical
variable {G : ℝ}

namespace Tuning
variable (T : Tuning M G) (P Q : Spectrum ι M) (n : ℤ) (a b : Channel ι) {d : ℝ}
open Calibration

variable {X : Type} {D : X → Spectrum ι M} {r : ℝ} {δ : X → X → ℝ}

abbrev Question (ι : Type) := ℤ × Station ι

def settings (D : X → Spectrum ι M) (z : Question ι) (x : X) :=
  T.event (D x) z.1 z.2

theorem contractive (D : X → Spectrum ι M) :
    Contractive (T.settings D) (fun x y => metric G (D x) (D y)) :=
  fun z x y => T.chances_diff (D x) (D y) z.1 z.2

theorem channels_close {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ P Q : Spectrum ι M, (∀ n z, |T.chances P n z - T.chances Q n z| ≤ d) →
      P.Close Q 4 ε := by
  obtain ⟨c,hc,hb⟩ := uniform_tolerance M (p := 4) (by decide) he
  have ht := T.positive
  refine ⟨c / (256/T.amp^2),by positivity,fun U V h =>
    Spectrum.Close.of_uniform (by decide) hc.le hb ?_⟩
  intro i j n
  exact (T.mode_diff U V n (h n) i j).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem resolves (D : X → Spectrum ι M) :
    Resolves (T.settings D) (fun x y => metric G (D x) (D y)) := by
  intro ε he
  have hc := Receiver.scale_nonneg M G (show 1 ≤ 4 by decide)
  have hb : 0 < ε/(Receiver.scale 4 M G+1) := by positivity
  obtain ⟨d,hd,hh⟩ := T.channels_close (ι := ι) hb
  refine ⟨d,hd,fun x y h => ?_⟩
  have h₁ := hh (D x) (D y) (fun n z => h (n,z))
  exact (metric_four G h₁ (by decide) hb.le).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le).trans_eq
      (mul_div_cancel₀ _ (by positivity)))

theorem escape_of_bounded (ha : 0 < r) (h : Covered δ)
    (hc : Contractive (T.settings D) δ) : Escape D r := by
  refine escape_of_covered ha h ?_
  intro ε he
  let e := ε/(Fintype.card ι+1 : ℝ)
  have h₁ : 0 < e := by unfold e; positivity
  obtain ⟨s,hs,hh⟩ := T.channels_close (ι := ι) h₁
  refine ⟨s,hs,fun x y hxy n => ?_⟩
  have he' := hh (D x) (D y) (fun n z => (hc (n,z) x y).trans hxy)
  refine (he'.power (by decide) h₁.le n).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h₁.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

#print axioms channels_close
#print axioms resolves
#print axioms escape_of_bounded

end Tuning
end Readout
end Wick
end QuantumLearning.Stationary
