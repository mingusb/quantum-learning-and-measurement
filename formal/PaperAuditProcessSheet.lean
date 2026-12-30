import PaperAuditProcessOptimum

/-!
# Finite lists of independently sampled process instruments
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

variable {n : ℕ} [DecidableEq L]

abbrev Sheet (D L : Type) (n : ℕ) := (Fin n → L) → Mat (Fin n → D)

/-- The joint experiment must be normalized on every product of independent
deterministic substitutions. This definition imposes no particular order. -/
def valid (V : Submodule ℝ (Mat D)) (H : Sheet D L n) :=
  (∀ g, (H g).PosSemidef) ∧
  ∀ Y : Fin n → Mat D, (∀ i, proc V (Y i)) → (∑ g, rp (H g) (Stream.tensor Y)) = 1

def copies (A : L → Mat D) (g : Fin n → L) :=
  Stream.tensor (fun i => A (g i))

def errors (g k : Fin n → L) := (Finset.univ.filter (fun i => g i ≠ k i)).card

def tilt (v : ℝ) (g k : L) : ℝ := if g = k then 1 else v

def tilted (A : L → Mat D) (v : ℝ) (g : L) := ∑ k, tilt v g k • A k

def expected (A : L → Mat D) (H : Sheet D L n) (f : ℕ → ℝ) : ℝ :=
  ∑ g, ∑ k, f (errors g k) * rp (H g) (copies A k)

omit [Fintype L] in
lemma tilted_power (g k : Fin n → L) (v : ℝ) :
    (∏ i, tilt v (g i) (k i)) = v ^ errors g k := by
  rw [errors, ← Finset.prod_const, Finset.prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : g i = k i <;> simp [tilt,h]

omit [Fintype D] [DecidableEq D] in
lemma weighted_copies (A : L → Mat D) (v : ℝ) (g : Fin n → L) :
    copies (tilted A v) g = ∑ k : Fin n → L, v ^ errors g k • copies A k := by
  have hh (k : Fin n → L) : v ^ errors g k • copies A k =
      Stream.tensor (fun i => tilt v (g i) (k i) • A (k i)) := by
    rw [Stream.tensor_smul, tilted_power]
    rfl
  simp_rw [hh]
  ext x y
  simp only [copies, tilted, Matrix.sum_apply, Stream.tensor_apply]
  exact Fintype.prod_sum (κ:=fun _ : Fin n => L)
    (fun i k => (tilt v (g i) k • A k) (x i) (y i))

omit [DecidableEq D] in
lemma expected_power (A : L → Mat D) (H : Sheet D L n) (v : ℝ) :
    expected A H (fun d => v^d) = ∑ g, rp (H g) (copies (tilted A v) g) := by
  simp only [expected, weighted_copies, pair_sum, rp_smul]

omit [Fintype D] [DecidableEq D] in
lemma split (A : L → Mat D) (v : ℝ) (g : L) :
    tilted A v g = v • (∑ k, A k) + (1-v) • A g := by
  have he (k : L) : tilt v g k • A k =
      v • A k + (if g = k then (1-v) • A k else 0) := by
    by_cases h : g = k
    · subst k; simp [tilt,← add_smul]
    · simp [tilt,h]
  simp [tilted,he,Finset.sum_add_distrib,smul_sum]

#print axioms tilted_power
#print axioms weighted_copies
#print axioms expected_power
#print axioms split
end QuantumLearning.ProcessReading
