import LearnBridgeIntertwine

/-!
# The actual Schrödinger propagator followed by final processing
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
open Probe Volterra Joint
namespace Setting
variable (S : Setting H G) (M : Bath E a) {l b r t : ℝ}

def send (A : H →L[ℂ] G) : Joint E H →L[ℂ] Joint E G :=
  action (ContinuousLinearMap.id ℂ E) A

theorem send_atom (A : H →L[ℂ] G) (v : E) (u : H) :
    send A (atom v u) = atom v (A u) := action_atom _ _ _ _

theorem send_bound {A : H →L[ℂ] G} (hA : ‖A‖ ≤ 1) : ‖send (E := E) A‖ ≤ 1 :=
  (action_bound (ContinuousLinearMap.id ℂ E) A).trans ((mul_le_of_le_one_left
    (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hA)

theorem send_ket (K : Letters n) (x : Times n) :
    send S.accept (S.system.full.ket M K x) = S.ket M K x := by
  rw [full_ket,send_atom,map_smul]
  rfl

theorem send_word (ha : 0 ≤ a) (K : Letters n) (T : ℝ) :
    send S.accept (S.system.full.word T M K) = S.word T M K := by
  rw [word,word,← ContinuousLinearMap.integral_comp_comm _
    (S.system.full.ket_integrable ha T M K)]
  simp_rw [send_ket]

theorem send_layer (ha : 0 ≤ a) (T : ℝ) (n : ℕ) :
    send S.accept (S.system.full.vectorLayer T M n) = S.vectorLayer T M n := by
  simp only [vectorLayer,map_sum,send_word S M ha]

def propagate (l r : ℝ) (v : E) : Joint E G :=
  send S.accept (evolve (interaction S.system M) l r (atom v S.system.e))

def mass (l r : ℝ) (v : E) := ‖S.propagate M l r v‖^2

theorem accepted_propagate (ha : 0 ≤ a) (hT : 0 ≤ T) :
    S.accepted T M = S.propagate M 0 T M.e := by
  have hh := (evolve_sum_apply (interaction_generator S.system M) hT
    (atom M.e S.system.e)).mapL (send S.accept)
  simp_rw [← layer_iter S.system M ha,send_layer S M ha] at hh
  exact (S.accepted_sum ha hT M).unique hh

theorem born_mass (ha : 0 ≤ a) (hT : 0 ≤ T) :
    S.born T M = S.mass M 0 T M.e := by
  rw [born,mass,accepted_propagate S M ha hT]

theorem born_le_one (ha : 0 < a) (hT : 0 ≤ T) :
    S.born T M ≤ 1 := by
  have hh := (S.system.full.accepted_sum ha.le hT M).mapL (send S.accept)
  simp_rw [send_layer S M ha.le] at hh
  have he := (S.accepted_sum ha.le hT M).unique hh
  rw [born,he]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((send S.accept).le_of_opNorm_le
    (send_bound S.small) _) 2).trans ?_
  rw [one_mul]
  exact (full_born S.system M ha hT).le

#print axioms accepted_propagate
#print axioms born_mass
#print axioms born_le_one

end Setting
end QuantumLearning.Control
