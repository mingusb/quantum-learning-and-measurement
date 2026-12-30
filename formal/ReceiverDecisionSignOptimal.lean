import ReceiverDecisionSignProjection

/-!
# Equality of the minimax and equally likely sign solutions
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def signOdds (e : E) (N : Submodule ℝ E) := (1+Real.sin (separation e N)^2)/2

def random_sign (R : Sensor E Bool) (e x : E) :=
  (average_success R e x + average_success R (-e) x)/2

def either_sign (R : Sensor E Bool) (e x : E) :=
  min (average_success R e x) (average_success R (-e) x)

omit [NormedSpace ℝ E] in
theorem random_identity (R : Sensor E Bool) (e x : E) :
    random_sign R e x = (1+signs R x e)/2 := by
  have hn := (R.normalized x).2
  rw [Fintype.sum_bool] at hn
  simp only [random_sign,average_success,signs,sub_eq_add_neg]
  linarith only [hn]

omit [NormedSpace ℝ E] in
theorem either_le (R : Sensor E Bool) (e x : E) :
    either_sign R e x ≤ random_sign R e x := by
  unfold either_sign random_sign
  generalize average_success R e x = a
  generalize average_success R (-e) x = b
  linarith only [min_le_left a b,min_le_right a b]

theorem random_upper {R : Sensor E Bool} {e : E} {N : Submodule ℝ E} {p : ℝ}
    (h : apparatus.{u} R) (hp : ∀ x ∈ N, p ≤ random_sign R e x) :
    p ≤ signOdds e N := by
  have hg (x : E) (hx : x ∈ N) : 2*p-1 ≤ signs R x e := by
    have hh := hp x hx
    rw [random_identity] at hh
    linarith
  unfold signOdds
  linarith only [sign_upper (centered_of_apparatus h) hg]

variable {ι : Type*} [Fintype ι]

theorem both_signs (e : Tape ι) (N : Submodule ℝ (Tape ι)) (p : ℝ) :
    ((∃ R, apparatus.{0} R ∧ ∀ x ∈ N, p ≤ random_sign R e x) ↔ p ≤ signOdds e N) ∧
    ((∃ R, apparatus.{0} R ∧ ∀ x ∈ N, p ≤ either_sign R e x) ↔ p ≤ signOdds e N) := by
  have h : ∀ R, (∀ x ∈ N, p ≤ either_sign R e x) → ∀ x ∈ N, p ≤ random_sign R e x :=
    fun R he x hx => (he x hx).trans (either_le R _ _)
  have he (hp : p ≤ signOdds e N) :
      ∃ R, apparatus.{0} R ∧ ∀ x ∈ N, p ≤ either_sign R e x := by
    obtain ⟨u,hu,hm⟩ := signed_schedule e N
    let R := tide_reading hu dark
    refine ⟨R,prescribed hu dark,fun x hx => hp.trans ?_⟩
    obtain ⟨h0,ha,hb⟩ := hm x hx
    have hn := (R.normalized x).2
    rw [Fintype.sum_bool] at hn
    have hf : R.law x false = 1 := by change R.law x true = 0 at h0; linarith
    unfold either_sign average_success
    rw [hf,← sub_eq_add_neg,ha,hb,min_self]
    exact le_rfl
  constructor
  · constructor
    · rintro ⟨R,hr,hp⟩
      exact random_upper hr hp
    · intro hp
      obtain ⟨R,hr,hh⟩ := he hp
      exact ⟨R,hr,h R hh⟩
  · refine ⟨?_,he⟩
    rintro ⟨R,hr,hp⟩
    exact random_upper hr (h R hp)

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.random_identity
#print axioms QuantumLearning.Receiver.Decision.either_le
#print axioms QuantumLearning.Receiver.Decision.random_upper
#print axioms QuantumLearning.Receiver.Decision.both_signs

