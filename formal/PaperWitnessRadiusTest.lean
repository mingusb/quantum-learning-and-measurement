import PaperWitnessSlotsTest
import ResetBridgeOutputTripleMany

/-! Two repeated calls at a positive radius. The state simulator uses the
normalized qubit (3/5,4/5). The channel simulator keeps the input open. -/

open Matrix Phase Phase.UnitaryMemory Phase.VectorMemory Phase.MemorySchedule
open Phase.Radius Phase.Radius.Slot Phase.EchoMemory Phase.Certification
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.RadiusTest

open CombFactor hiding traceNorm
open StopBridge Register SlotsTest Block.Lower Reset.Output

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Bit := Fin 2
def prep : Matrix (Bit × Unit) Bit ℂ := Matrix.of fun i j => if i.1 = j then 1 else 0
def post (_ : Unit) := prepᴴ
def spin : Matrix (Bit × Unit) Unit ℂ := Matrix.of fun i _ => if i.1 = 0 then 3/5 else 4/5

theorem normalized_prep : prepᴴ * prep = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [prep,Bit,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem normalized_spin : spinᴴ * spin = 1 := by
  ext i j
  cases i
  cases j
  norm_num [spin,Bit,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem normalized_post : ∑ i, (post i)ᴴ * post i = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  cases u
  cases v
  fin_cases i <;> fin_cases j <;>
    norm_num [post,prep,Bit,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

def state : Simulator Bit Unit Bit where
  R := Unit
  κ := Unit
  prep := spin
  post := post
  isometry := normalized_spin
  complete := normalized_post

def channel : Simulator Bit Bit Bit where
  R := Unit
  κ := Unit
  prep := prep
  post := post
  isometry := normalized_prep
  complete := normalized_post

theorem state_gap :
    ∃ V, Around 1 (1/10) V ∧ 0 < traceNorm
      (copies 4 (source (state.install 2 1 V)) - copies 4 (echoPlusOut (echoTwo 2 V))) / 2 := by
  obtain ⟨t,_,hc,h⟩ := triple_state_many (show 2 ≤ (2:ℕ) by decide)
    (show 0 ≤ (1/10:ℝ) by norm_num) state
  refine ⟨_,hc,lt_of_lt_of_le ?_ (h 4 (by decide))⟩
  unfold stateScale
  positivity

theorem channel_gap :
    ∃ V, Around 1 (1/10) V ∧ 0 < distance
      (many 4 (channel.install 2 1 V)) (many 4 (choiOp (echoTwo 2 V))) := by
  obtain ⟨t,_,hc,h⟩ := triple_channel_many (show 2 ≤ (2:ℕ) by decide)
    (show 0 ≤ (1/10:ℝ) by norm_num) channel
  refine ⟨_,hc,lt_of_lt_of_le ?_ (h 4 (by decide))⟩
  unfold channelScale
  positivity

theorem upper :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (J : Register.Experiment H),
      JointTester J ∧ (infoMatrix (outputs J)).rank = 2 ∧
      ∃ S T : Simulator Model Unit H,
        Radius.Matches U (source ∘ S.install 2 U) (original (Slot.record J)) ∧
        Radius.Matches U (T.install 2 U) (original (experiment J)) ∧
        ∀ (n : ℕ) (δ : ℝ) (V : Mat Model), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
          traceNorm (copies n (source (S.install 2 U V)) -
            copies n (original (Slot.record J) V)) / 2 ≤ 3/2 * stateScale 2 n δ ∧
          distance (many n (T.install 2 U V)) (many n (original (experiment J) V)) ≤
            3/2 * channelScale 2 n δ := by
  classical
  obtain ⟨H,_,J,hj,hi⟩ := active
  have hn : Nonempty H := by
    by_contra he
    have : IsEmpty H := not_nonempty_iff.mp he
    have hh := hj.normalized (fun _ => choiOp U) (fun _ => unitary_channel U unitary)
    simp at hh
  have hf := tester_experiment hj
  obtain ⟨S,hs,hs'⟩ := hf.radius (by decide) unitary
  obtain ⟨T,ht,ht'⟩ := hf.experiment.radius (by decide) unitary
  exact ⟨H,_,_,J,hj,hi,S,T,hs,ht,fun n δ V hv hd =>
    ⟨hs' n δ V hv hd,(ht' n δ V hv hd).1⟩⟩

#print axioms normalized_prep
#print axioms normalized_spin
#print axioms normalized_post
#print axioms state_gap
#print axioms channel_gap
#print axioms upper

end QuantumLearning.PaperWitness.RadiusTest
