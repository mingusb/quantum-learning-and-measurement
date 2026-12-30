import WordSelectionInitialize

/-!
# A common query bound for the two tasks
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {Ω : Type} {m s : ℕ}

def stretch (s : ℕ) : ℝ := (513 / 512 : ℝ)^(2^s)
def steps (m : ℕ) : ℕ := Nat.clog 2 (512 * Nat.clog 2 (2+6*m))

lemma stretch_succ (s : ℕ) : stretch (s+1) = stretch s * stretch s := by
  rw [stretch,stretch,pow_succ,pow_mul,sq]

lemma stretch_one (s : ℕ) : 1 ≤ stretch s :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 513/512)

lemma stretch_steps (m : ℕ) : 2+6*(m:ℝ) ≤ stretch (steps m) := by
  let k := Nat.clog 2 (2 + 6*m)
  have h : 2 + 6 * (m:ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast Nat.le_pow_clog (b:=2) (by decide) (2 + 6*m)
  have hg : (2:ℝ) ≤ (513 / 512:ℝ)^512 := by
    have hb := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1 / 512) 512
    norm_num at hb
    exact hb
  refine h.trans ((pow_le_pow_left₀ (by norm_num) hg k).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 513 / 512)
    (Nat.le_pow_clog (by decide) _)

lemma steps_binary (m : ℕ) : 1+6*(m:ℝ) ≤ factor (steps m) :=
  (show 1+6*(m:ℝ) ≤ 2+6*(m:ℝ) by linarith).trans
    ((stretch_steps m).trans (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (513:ℝ)/512 ≤ 129/128) _))

abbrev Query (Ω : Type) := ℝ → Option Ω

def refineWord (ask : Query Ω) (s : ℕ) (v : ℝ × Ω) : ℝ × Ω :=
  let q := stretch s * v.1
  match ask q with
  | none => v
  | some w => (q,w)

def search (ask : Query Ω) : ℕ → ℝ × Ω → ℝ × Ω
  | 0, v => v
  | s+1, v => search ask s (refineWord ask s v)

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.stretch_succ
#print axioms QuantumLearning.WordSelection.stretch_one
#print axioms QuantumLearning.WordSelection.stretch_steps
#print axioms QuantumLearning.WordSelection.steps_binary

