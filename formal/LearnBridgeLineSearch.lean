import LearnBridgeLineSuccess

/-!
# A family of distinguishable lines forces search and identification costs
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
variable (T : Tuning M G)

abbrev Quiet (s : ℝ) (hm : 0 ≤ M) : {z // admissible M s z} := ⟨quiet,admissible_quiet s hm⟩

abbrev atFreq (hu : ∀ j, admissible M s (u j,a)) (j : I) : {z // admissible M s z} :=
  ⟨(u j,a),hu j⟩

omit [Fintype I] in
theorem Fits.null_compare (hf : Fits i M s G d ε p batches N)
    (hm : 0 ≤ M) (hu : Located u) (hz : ∀ j, admissible M s (u j,a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) :
    ∃ K : Line → I → ℝ, Policy (Physical G d) (fun _ => Hit G ε i (Quiet s hm))
      batches N K ∧ ∀ j, 2*p-1 ≤ K quiet j - K (u j,a) j := by
  refine hf.compare (fun _ => Quiet s hm) (atFreq hz) fun j => ?_
  exact separation_distinct T i (admissible_quiet s hm) (hz j) (hu.2 j) le_rfl
    (hu.2 j).ne he ha

theorem Fits.weak (hf : Fits i M s G d ε p batches N) (hp : 1/2 ≤ p)
    (hm : 0 ≤ M) (hu : Located u) (hz : ∀ j, admissible M s (u j,a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) (hb : a ≤ 1) :
    Fintype.card I * (2*p-1)^2 ≤ 4 * movement G * a * (N * access d) := by
  obtain ⟨_,P,gap⟩ := hf.null_compare T hm hu hz he ha
  have hh := search P hu ⟨(mul_pos (multiplier_pos T) he).le.trans ha,hb⟩
    (fun _ => Hit.valid _ _ _ _) (by linarith) gap
  linarith

theorem Fits.identify [Nonempty I] (hf : Fits i M s G (some B) ε p (batches+1) N)
    (hp : 1/2 ≤ p) (hu : Located u) (hz : ∀ j, admissible M s (u j,a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) (hb : a ≤ 1) (hd : 0 < B.b) :
    depth (batches+1) (Fintype.card I) * Fintype.card I ≤
      137 * (Fintype.card I + N*(forwardFactor G * infoScale a B)) := by
  obtain ⟨_,P,good⟩ := hf
  refine Lines.identify (P.observe (atFreq hz)) hu
    ⟨(mul_pos (multiplier_pos T) he).le.trans ha,hb⟩ hd
    (Hit.decoder (atFreq hz) fun j l hjl => ?_) (fun j => hp.trans (good (atFreq hz j)))
  exact separation_distinct T i (hz j) (hz l) (hu.2 l) (hu.2 j).le
    (fun heq => hjl (hu.1 heq)) he ha

theorem Fits.absorb (hf : Fits i M s G (some B) ε p batches N) (hp : 1/2 ≤ p)
    (hm : 0 ≤ M) (hu : Located u) (hz : ∀ j, admissible M s (u j,a))
    (he : 0 < ε) (ha : multiplier T * ε ≤ a) (hb : a ≤ 1) (hd : 0 < B.b) :
    Fintype.card I * (2*p-1)^2 ≤ baseFactor G * N * infoScale a B := by
  obtain ⟨_,P,gap⟩ := hf.null_compare T hm hu hz he ha
  exact Lines.absorb P hu ⟨(mul_pos (multiplier_pos T) he).le.trans ha,hb⟩ hd
    (fun _ => Hit.valid _ _ _ _) (by linarith) gap

#print axioms Fits.weak
#print axioms Fits.identify
#print axioms Fits.absorb

end Lines
end QuantumLearning.Stationary
