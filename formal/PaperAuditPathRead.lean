import WordFamilyUpper

/-!
# A choice between two uninformative devices can preserve the entire signal

The first slot emits a bit. Its value determines which of two further
slots is used. Each sequence has just one terminal answer.
-/

noncomputable section
namespace QuantumLearning.PathRead

open _root_.Phase WordFamily Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

set_option maxHeartbeats 700000

def space : Submodule ℝ (Mat Bool) where
  carrier := {T | T.trace = 0}
  zero_mem' := by simp
  add_mem' := by intro A B ha hb; simp only [Set.mem_ofPred_eq, trace_add] at *; rw [ha,hb,add_zero]
  smul_mem' := by intro a A ha; simp only [Set.mem_ofPred_eq, trace_smul] at *; rw [ha,smul_zero]

abbrev ports (_ : Option Bool) := Bool
def paths (b : Bool) : Finset (Option Bool) := {none, some b}
def family : Stream.Spaces ports := fun _ => space

def effect (b : Bool) (i : Option Bool) : Mat Bool :=
  if i = none then diagonal fun a => if a = b then (1/2 : ℂ) else 0
  else (1/2 : ℝ) • 1

def reader (b : Bool) (_ : Unit) : Mat (Row ports (paths b)) :=
  Stream.tensor (n := fun _ : paths b => Bool) fun i => effect b i

lemma effect_pos (b : Bool) (i : Option Bool) : (effect b i).PosSemidef := by
  unfold effect
  split
  · apply PosSemidef.diagonal
    intro a
    simp only [Pi.zero_apply]
    split <;> norm_num [Complex.nonneg_iff]
  · exact PosSemidef.one.smul (by norm_num)

lemma full_trace {X : Mat Bool} (hp : proc space X) : X.trace = 2 := by
  have h : (X - 1).trace = 0 := hp.2
  rw [trace_sub] at h
  simpa using sub_eq_zero.mp h

lemma read_bit (X : Option Bool → Mat Bool) (b : Bool) (hp : proc space (X (some b))) :
    ((reader b ()) * Stream.tensor (onWord (paths b) X)).trace =
    X none b b / 2 := by
  unfold reader
  rw [Stream.tensor_pair]
  change (∏ i : paths b, (effect b i.val * X i.val).trace) = _
  rw [prod_coe_sort _ (fun i => (effect b i * X i).trace)]
  simp [paths, effect, trace_smul, full_trace hp, Complex.real_smul]
  simp [trace, Matrix.diag, Matrix.diagonal_mul]
  ring

theorem valid : Test paths family reader := by
  constructor
  · intro b _
    exact Stream.tensor_psd (fun i => effect_pos b i.val)
  · intro X hx
    have he (b : Bool) := read_bit X b (hx (some b))
    simp only [Fintype.sum_unique, he, Fintype.sum_bool]
    have h := full_trace (hx none)
    simp only [trace, diag_apply, Fintype.sum_bool] at h
    linear_combination h / 2

#print axioms effect_pos
#print axioms full_trace
#print axioms read_bit
#print axioms valid
end QuantumLearning.PathRead
