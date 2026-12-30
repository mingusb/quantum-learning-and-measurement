import ParityGateTensor

/-!
# The order selected by each branch preserves the signed ensemble
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ}

def orient (side : Bool) (k : Label) := if side then transposePort k else k
def truth (a : Assignment n) := ∏ i, sign (a i)
def gates (a : Assignment n) (d : Order n) :=
  Stream.tensor (fun i => chan (orient (d i) (a i)))

lemma orient_involutive (side : Bool) : Function.Involutive (orient side) := by
  cases side
  · exact fun _ => rfl
  exact exchange

lemma orient_sign (side : Bool) (k : Label) : sign (orient side k) = sign k := by
  cases side
  · rfl
  simp only [orient,ite_true,sign,(oppositeNames k).2]

lemma pair_price (d : Bool) : ∑ j : Label, (sign j / 8) • chan (orient d j) = contrast := by
  have h := Equiv.sum_comp (Function.Involutive.toPerm _ (orient_involutive d))
    (fun j => (sign j / 8) • chan j)
  change (∑ j, (sign (orient d j)/8) • chan (orient d j)) = _ at h
  simp only [orient_sign] at h
  rw [h,contrast,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ext u v
  simp only [Matrix.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

lemma abs_truth (a : Assignment n) : |truth a| = 1 := by
  rw [truth,Finset.abs_prod]
  exact Finset.prod_eq_one (fun i _ => abs_bit (negBit (a i)))

lemma ensemble_score (T : Mat (ListSpace n)) (d : Order n) :
    (∑ a : Assignment n, truth a * rp T (gates a d))/8^n =
      rp T (Stream.tensor (fun _ : Fin n => contrast)) := by
  have h := tensor_score (fun i j => chan (orient (d i) j)) (fun _ j => sign j/8) T
  simp only [pair_price] at h
  rw [h,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    truth,gates]
  ring

def chance (E : Panel n) (a : Assignment n) (t : Answer n) := rp (E t) (gates a t.1)

theorem input_law {E : Panel n} (h : interleaved E) (a : Assignment n) :
    (∀ t, 0 ≤ chance E a t) ∧ ∑ t, chance E a t = 1 := by
  constructor
  · intro t
    exact rp_nonneg (branch_positive h t) (Stream.tensor_psd fun _ => pure_pos _)
  have he := adaptive_mass (Z:=fun i k => chan (orient k (a i)))
    (X:=fun i k => pureChoi (wire (pair (orient k (a i))).1))
    (fun i k => labelled_trace (orient k (a i))) h
  rw [one_pow] at he
  simpa only [chance,gates,rp,Complex.re_sum,Complex.one_re]
    using! congrArg Complex.re he

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.orient_involutive
#print axioms QuantumLearning.SwitchParity.orient_sign
#print axioms QuantumLearning.SwitchParity.pair_price
#print axioms QuantumLearning.SwitchParity.abs_truth
#print axioms QuantumLearning.SwitchParity.ensemble_score
#print axioms QuantumLearning.SwitchParity.input_law
