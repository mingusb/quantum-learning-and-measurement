import PaperAuditSeveralSensor

/-!
# No general tester beats the inverse dimension in the worst coordinate
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 340000

open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ} {A : Fin p → Type} [∀ i, Fintype (A i)]
    {H : ∀ i, A i → Mat (entries i)}

abbrev bitSpace (_ : Fin p) := classicalBit
def bitsLaw (H : ∀ i, A i → Mat (entries i)) :=
  transcript sensors H source

def worth (H : ∀ i, A i → Mat (entries i)) (v : Params p) :=
  StopFilter.information (observe v (bitsLaw H))

omit [∀ i, Fintype (A i)] in
lemma sensor_law (H : ∀ i, A i → Mat (entries i)) (i : Fin p) (y : A i) :
    bitsLaw H ⟨i,y⟩ = toss i (rp (H i y) (liftBit i 1)) (rp (H i y) (liftBit i tilt)) := by
  funext v
  change rp (H i y) (Stream.tensor (onWord (sensors i) (source v))) = _
  rw [one_tensor]
  exact effect_law i (H i y) _

theorem budget (h : Test sensors bitSpace H) : ∑ j, worth H (axis j) ≤ 1 := by
  have he : ∑ i, ∑ y, bitsLaw H ⟨i,y⟩ 0 = 1 :=
    h.law_total (f := fun _ => source 0) (t := 0) (source_proc 0)
  unfold worth StopFilter.information
  rw [Finset.sum_comm,Fintype.sum_sigma,← he]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro y _
  change ∑ j, StopFilter.contribution (StopBridge.line (axis j) (bitsLaw H ⟨i,y⟩)) ≤ _
  simp only [sensor_law,toss_zero]
  exact toss_axes i (effect_sign i _ (h.positive i y)).1 (effect_sign i _ (h.positive i y)).2

theorem ceiling (hp : 0 < p) (h : Test sensors bitSpace H) :
    ∃ j, worth H (axis j) ≤ 1 / (p:ℝ) := by
  have he : ∑ j : Fin p, (1 / (p:ℝ)) = 1 := by
    simp [show (p:ℝ) ≠ 0 by positivity]
  have hh := (budget h).trans he.ge
  have hn : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hh
  exact ⟨j,hj⟩

#print axioms sensor_law
#print axioms budget
#print axioms ceiling
end QuantumLearning.Several.Fisher
