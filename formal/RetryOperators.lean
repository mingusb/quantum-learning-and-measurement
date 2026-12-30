import RetryPrior

/-! # The square Kraus operators for announcing a label or continuing -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1040000

open scoped Kronecker

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor

lemma select_slot {I K : Type} [Fintype K] [DecidableEq K]
    (M : Matrix I K ℂ) (k : K) (i : I) (u : Unit) :
    (M * slot k) i u = M i k := by simp [slot,Matrix.mul_apply,Matrix.single_apply]

lemma tick_apply (g : Label) (v : Ket) (i j : D) (u : Unit) :
    (tick g * v) (i,j) u = ∑ t : D, gate g i t * v (t,j) u := by
  simp [tick,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

lemma first_vector (g : Label) (j : Port) (u : Unit) :
    (tick g * seed) j u = (f:ℂ) * choiKet (gate g) j := by
  rcases j with ⟨j,k⟩
  rw [tick_apply]
  simp [seed,bell,choiKet,Matrix.one_apply,mul_comm]

theorem second_vector (g : Label) :
    tick g * (step * (tick g * seed)) = post * slot g := by
  ext ⟨i,j⟩ u
  rw [select_slot,tick_apply]
  change _ = ((chain wire) *ᵥ product (gate g) (gate g)) (i,j)
  rw [chain_product,wire_eq,smul_mulVec]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_apply]
  simp only [first_vector,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma third_vector (g : Label) (X : Bundle) : tick g * (X * slot g) = call X * slot g := by
  ext i u
  rw [← Matrix.mul_assoc,select_slot,select_slot]
  rfl

def rowRead (M : Matrix Label Port ℂ) (j : Label) : Op := seed * (slot j)ᴴ * M

lemma rows_complete (M : Matrix Label Port ℂ) :
    ∑ j, (rowRead M j)ᴴ * rowRead M j = Mᴴ * M := by
  have h (j : Label) : (rowRead M j)ᴴ * rowRead M j = Mᴴ * (slot j * (slot j)ᴴ) * M := by
    have hh : (seed * (slot j)ᴴ)ᴴ * (seed * (slot j)ᴴ) = slot j * (slot j)ᴴ := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
        Matrix.mul_assoc (slot j),seed_pure,Matrix.mul_one]
    rw [rowRead,conjTranspose_mul,← hh]
    simp only [Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,sum_slot,Matrix.mul_one]

lemma row_prob (M : Matrix Label Port ℂ) (j : Label) (v : Ket) :
    weight (rowRead M j * v) = Complex.normSq ((M * v) j ()) := by
  have he : rowRead M j * v = (M * v) j () • seed := by
    rw [rowRead,Matrix.mul_assoc]
    generalize M * v = a
    ext i u
    rw [Matrix.mul_assoc]
    simp [slot,Matrix.mul_apply,Matrix.single_apply,mul_comm]
  rw [he,weight_scale,seed_one,mul_one]

def endRead : Option Label → Op
  | none => complement
  | some j => rowRead frameᴴ j

def splitRead (k : ℝ) : Option (Option Label) → Op
  | none => again k
  | some none => rest
  | some (some j) => rowRead (guess k) j

lemma end_complete : valid endRead := by
  rw [valid,Fintype.sum_option]
  change complementᴴ * complement + ∑ j, (rowRead frameᴴ j)ᴴ * rowRead frameᴴ j = 1
  rw [rows_complete,add_comm,readout_complete]

lemma split_complete {k : ℝ} (hk : w k < x) : valid (splitRead k) := by
  rw [valid,Fintype.sum_option,Fintype.sum_option]
  change (again k)ᴴ * again k + (restᴴ * rest +
    ∑ j, (rowRead (guess k) j)ᴴ * rowRead (guess k) j) = 1
  rw [rows_complete,← complete hk]
  abel

end QuantumLearning.GateTetra.Retry

#print axioms QuantumLearning.GateTetra.Retry.second_vector
#print axioms QuantumLearning.GateTetra.Retry.third_vector
#print axioms QuantumLearning.GateTetra.Retry.row_prob
#print axioms QuantumLearning.GateTetra.Retry.end_complete
#print axioms QuantumLearning.GateTetra.Retry.split_complete
