import ReceiverSkyCrossingMemory

/-!
# Averaging decoded probabilities over regions of the initial disk
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory

variable {r : ℝ} {S : Set ℂ} {q : ℂ → Pointer → ℝ}

def readAverage (r : ℝ) (S : Set ℂ) (q : ℂ → Pointer → ℝ) (j : Pointer) : ℝ :=
  ((∫ z in S, q z j) / volume.real (impact r)) / Grain.fraction r S

lemma average_law (hp : 0 < Grain.fraction r S) (hq : ∀ z, Law (q z))
    (hi : ∀ j, IntegrableOn (fun z => q z j) S) : Law (readAverage r S q) := by
  constructor
  · intro j
    exact div_nonneg (div_nonneg (integral_nonneg (fun z => (hq z).1 j))
      measureReal_nonneg) hp.le
  unfold readAverage
  rw [← Finset.sum_div,← Finset.sum_div,← integral_finsetSum
    (f:= fun j z => q z j) _ (fun j _ => hi j)]
  simp only [fun z => (hq z).2,setIntegral_const,smul_eq_mul,mul_one]
  exact div_self hp.ne'

lemma average_zero (hp : 0 < Grain.fraction r S) (hq : ∀ z, Law (q z))
    (j : Pointer) (hi : IntegrableOn (fun z => q z j) S)
    (hz : readAverage r S q j = 0) :
    ∀ᵐ z ∂volume.restrict S, q z j = 0 := by
  have hd : volume.real (impact r) ≠ 0 := by
    intro hc
    simp [Grain.fraction,hc] at hp
  have ht : (∫ z in S, q z j) = 0 := by
    unfold readAverage at hz
    rw [div_eq_zero_iff,div_eq_zero_iff] at hz
    exact (hz.resolve_right hp.ne').resolve_right hd
  exact (integral_eq_zero_iff_of_nonneg (fun z => (hq z).1 j) hi).mp ht

theorem average_witness (hs : MeasurableSet S) (hp : 0 < Grain.fraction r S)
    (hq : ∀ z, Law (q z)) (hi : ∀ j, IntegrableOn (fun z => q z j) S)
    {i : Pointer} (hk : readAverage r S q = pointe i) :
    ∃ z ∈ S, ∀ j : Pointer, j ≠ i → q z j = 0 := by
  have : NeBot (ae (volume.restrict S)) := by
    apply ae_neBot.mpr
    intro hn
    have he : volume S = 0 := by
      have h := congrArg (fun μ : Measure ℂ => μ Set.univ) hn
      simpa using h
    simp [Grain.fraction,Measure.real,he] at hp
  have ha : ∀ᵐ z ∂volume.restrict S, ∀ j : Pointer, j ≠ i → q z j = 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases e : j = i
    · exact Eventually.of_forall fun _ h => False.elim (h e)
    exact (average_zero hp hq j (hi j) (by rw [hk]; simp [pointe,Ne.symm e])).mono
      fun _ h _ => h
  exact ((ae_restrict_mem hs).and ha).exists

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.average_law
#print axioms QuantumLearning.Receiver.Decision.Sky.average_zero
#print axioms QuantumLearning.Receiver.Decision.Sky.average_witness
