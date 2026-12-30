import LearnBridgeVisibleCalibration

/-!
# Search, estimation and identification inequalities for the operational target
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick
open scoped Classical
open Wick.Readout
variable {i : ι} {z z' : Line}

namespace Visible
variable (T : Tuning M G)

theorem Restricted.null_compare (hf : Restricted i M s G d ε p batches N)
    (hm : 0 ≤ M) (hu : Located u) (hz : ∀ j, admissible M s (u j,a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) :
    ∃ K : Line → I → ℝ, Policy (Physical G d) (fun _ => Hit G ε i (Quiet s hm))
      batches N K ∧ ∀ j, 2*p-1 ≤ K quiet j - K (u j,a) j := by
  refine hf.compare (fun _ => Quiet s hm) (atFreq hz) fun j => ?_
  exact separation_distinct T i (admissible_quiet s hm) (hz j) (hu.2 j) le_rfl
    (hu.2 j).ne he ha

theorem Restricted.weak (hf : Restricted i M s G d ε p batches N) (hp : 1/2 ≤ p)
    (hm : 0 ≤ M) (hu : Located u) (hz : ∀ j, admissible M s (u j,a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) (hb : a ≤ 1) :
    Fintype.card I * (2*p-1)^2 ≤ 4 * movement G * a * (N * access d) := by
  obtain ⟨_,P,gap⟩ := hf.null_compare T hm hu hz he ha
  have hh := search P hu ⟨(mul_pos (multiplier_pos T) he).le.trans ha,hb⟩
    (fun _ => Hit.valid _ _ _ _) (by linarith) gap
  linarith

theorem Restricted.identify [Nonempty I] (hf : Restricted i M s G (some B) ε p (batches+1) N)
    (hp : 1/2 ≤ p) (hu : Located u) (hz : ∀ j, admissible M s (u j,a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) (hb : a ≤ 1) (hd : 0 < B.b) :
    depth (batches+1) (Fintype.card I) * Fintype.card I ≤
      137 * (Fintype.card I + N*(forwardFactor G * infoScale a B)) := by
  obtain ⟨_,P,good⟩ := hf (atFreq hz)
  refine Lines.identify P hu
    ⟨(mul_pos (multiplier_pos T) he).le.trans ha,hb⟩ hd
    (Hit.decoder (atFreq hz) fun j l hjl => ?_) (fun j => hp.trans (good j))
  exact separation_distinct T i (hz j) (hz l) (hu.2 l) (hu.2 j).le
    (fun heq => hjl (hu.1 heq)) he ha

theorem Restricted.absorb (hf : Restricted i M s G (some B) ε p batches N) (hp : 1/2 ≤ p)
    (hm : 0 ≤ M) (hu : Located u) (hz : ∀ j, admissible M s (u j,a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) (hb : a ≤ 1) (hd : 0 < B.b) :
    Fintype.card I * (2*p-1)^2 ≤ baseFactor G * N * infoScale a B := by
  obtain ⟨_,P,gap⟩ := hf.null_compare T hm hu hz he ha
  exact Lines.absorb P hu ⟨(mul_pos (multiplier_pos T) he).le.trans ha,hb⟩ hd
    (fun _ => Hit.valid _ _ _ _) (by linarith) gap

theorem Restricted.known (hf : Restricted i M s G d ε p batches N) (hp : 1/2 < p)
    (hn : 0 < n) (ha : 0 < a) (hz : admissible M s (n,a))
    (hz' : admissible M s (n,a + multiplier T * ε)) (he : 0 < ε) :
    a ≤ shiftFactor T p * (N * access d) * ε^2 := by
  obtain ⟨_,P,gap⟩ := hf.compare (fun _ : Unit => ⟨_,hz⟩) (fun _ => ⟨_,hz'⟩)
    (fun _ => separation_same T i hz hz' hn he (by linarith))
  have hδ : 0 < 2*p-1 := by linarith
  have hh := single_pair P hn ha (le_add_of_nonneg_right (mul_pos (multiplier_pos T) he).le)
    hz'.mass (fun _ => Hit.valid _ _ _ _) hδ.le (gap ())
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  refine hh.trans_eq ?_
  unfold shiftFactor
  field_simp
  ring

theorem Restricted.many (hf : Restricted i M s G d ε p batches N) (hp : 1/2 < p)
    (hr : batches ≤ 1) (hu : Located u) (w : I → ℝ) (hz : ∀ j, admissible M s (u j,w j))
    (hz' : ∀ j, admissible M s (u j,w j + multiplier T * ε)) (he : 0 < ε) :
    ∑ j, w j ≤ shiftFactor T p * (N * access d) * ε^2 := by
  obtain ⟨_,P,gap⟩ := hf.compare (fun j => ⟨_,hz j⟩) (fun j => ⟨_,hz' j⟩)
    (fun j => separation_same T i (hz j) (hz' j) (hu.2 j) he (by linarith))
  have hδ : 0 < 2*p-1 := by linarith
  have hh := multiple_pair P hr hu w (fun j => w j + multiplier T * ε)
    (fun j => (hz j).1) (fun _ => le_add_of_nonneg_right (mul_pos (multiplier_pos T) he).le)
    (fun j => (hz' j).mass) (ε := multiplier T * ε) (fun j => by linarith)
    (fun _ => Hit.valid _ _ _ _) hδ.le gap
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  refine hh.trans_eq ?_
  unfold shiftFactor
  field_simp

#print axioms Restricted.weak
#print axioms Restricted.identify
#print axioms Restricted.absorb
#print axioms Restricted.known
#print axioms Restricted.many

end Visible
end Lines
end QuantumLearning.Stationary
