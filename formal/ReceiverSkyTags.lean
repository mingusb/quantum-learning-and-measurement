import ReceiverSkyChord

/-!
# A recorded setting preserves the optimal distance for every pair of phases
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def tagged {A : Type*} (p q : A → ℝ) (e : Bool × A) : ℝ :=
  if e.1 then fraction*p e.2 else (1-fraction)*q e.2

variable {A : Type*} [Fintype A]

theorem tag_law {p q : A → ℝ} (hp : Law p) (hq : Law q) :
    Law (tagged p q) := by
  have h := fraction_bounds
  constructor
  · rintro ⟨i,a⟩
    cases i
    · exact mul_nonneg (sub_nonneg.mpr h.2) (hq.1 a)
    exact mul_nonneg h.1 (hp.1 a)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [tagged, ite_true, Bool.false_eq_true, ite_false, ← Finset.mul_sum,hp.2,hq.2]
  ring

lemma weighted_roots (p q : A → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    roots (fun a => w*p a) (fun a => w*q a) = w*roots p q := by
  rw [roots,roots,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sqrt_mul hw,Real.sqrt_mul hw,← mul_sub,mul_pow,Real.sq_sqrt hw]

theorem tagged_roots (p q r s : A → ℝ) :
    roots (tagged p q) (tagged r s) =
      fraction*roots p r+(1-fraction)*roots q s := by
  rw [← weighted_roots p r fraction_bounds.1,
    ← weighted_roots q s (sub_nonneg.mpr fraction_bounds.2)]
  rw [roots,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

def prepared (φ ψ : ℝ) :=
  fraction*separationSq (first φ) (first ψ) + (1-fraction)*separationSq (second φ) (second ψ)

def observed (φ : ℝ) := tagged (prob balanced (first φ)) (prob balanced (second φ))

theorem observed_law (φ : ℝ) : Law (observed φ) :=
  tag_law (normalized _ _) (normalized _ _)

theorem observed_chord (φ ψ : ℝ) : roots (observed φ) (observed ψ) = prepared φ ψ := by
  rw [observed,observed,tagged_roots,isometry (axis_small φ).1 (axis_small ψ).1,
    isometry (axis_small φ).2 (axis_small ψ).2]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def measured (M N : Instrument Qubit H A) (φ : ℝ) :=
  tagged (outcome M (rotated (first φ))) (outcome N (rotated (second φ)))

theorem optimal_chord (M N : Instrument Qubit H A) (φ ψ : ℝ) :
    roots (measured M N φ) (measured M N ψ) ≤ roots (observed φ) (observed ψ) := by
  rw [measured,measured,tagged_roots,observed_chord,prepared]
  exact add_le_add (mul_le_mul_of_nonneg_left (any_reading _ _ _) fraction_bounds.1)
    (mul_le_mul_of_nonneg_left (any_reading _ _ _) (sub_nonneg.mpr fraction_bounds.2))

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.tag_law
#print axioms QuantumLearning.Receiver.Decision.Sky.weighted_roots
#print axioms QuantumLearning.Receiver.Decision.Sky.tagged_roots
#print axioms QuantumLearning.Receiver.Decision.Sky.observed_law
#print axioms QuantumLearning.Receiver.Decision.Sky.observed_chord
#print axioms QuantumLearning.Receiver.Decision.Sky.optimal_chord

