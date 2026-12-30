import EchoObstructCircuit

/-!
# A fixed-order qubit witness using two groups of calls

The axes have coordinates (1,-1,0)/√2 and (1,1,0)/√2. Their two basis
changes surround equal groups of floor(m/2) calls to the same oracle.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.UnitaryMemory

def echoTwoAxis (sign : ℝ) : ℂ := ⟨Real.sqrt 2 / 2, sign * (Real.sqrt 2 / 2)⟩

def echoTwo (m : ℕ) (V : Mat (Fin 2)) : Mat (Fin 2) :=
  echoGroup (m/2) (echoTwoAxis (-1)) V * echoGroup (m/2) (echoTwoAxis 1) V

def echoTwoMatrix (u : ℝ) : Mat (Fin 2) :=
  let y := Real.sin u ^ 2
  let h := Real.sqrt 2 * Real.sin u * Real.cos u
  !![⟨Real.cos u ^ 2, -y⟩, ⟨0,h⟩; ⟨0,h⟩, ⟨Real.cos u ^ 2, y⟩]

theorem echoTwoAxis_norm {sign : ℝ} (hs : sign = -1 ∨ sign = 1) :
    ‖echoTwoAxis sign‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  rcases hs with rfl|rfl <;> dsimp [echoTwoAxis] <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem echoTwo_unitary (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) :
    (echoTwo m V)ᴴ * echoTwo m V = 1 :=
  mem_unitaryGroup_iff'.mp (mul_mem
    (mem_unitaryGroup_iff'.mpr (echoGroup_unitary (echoTwoAxis_norm (Or.inl rfl)) _ hv))
    (mem_unitaryGroup_iff'.mpr (echoGroup_unitary (echoTwoAxis_norm (Or.inr rfl)) _ hv)))

theorem echoTwo_group {a : ℂ} (ha : ‖a‖ = 1) (k : ℕ) (t : ℝ) :
    let c : ℂ := ↑(Real.cos ((k : ℝ)*t))
    let s : ℂ := ↑(Real.sin ((k : ℝ)*t))
    echoGroup k a (echoZ t) = !![c, s * Complex.I * conj a; s * Complex.I * a, c] := by
  have he : a * conj a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    norm_num
  dsimp only
  rw [echoGroup, echoZ_pow, echoBasis, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [echoZ]
  · ring
  · ring
  · ring
  · linear_combination Complex.cos ((k : ℂ)*↑t) * he

theorem echoTwo_eq (m : ℕ) (t : ℝ) :
    echoTwo m (echoZ t) = echoTwoMatrix (((m/2 : ℕ) : ℝ)*t) := by
  rw [echoTwo, echoTwo_group (echoTwoAxis_norm (Or.inl rfl)),
    echoTwo_group (echoTwoAxis_norm (Or.inr rfl))]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  let u := ((m/2 : ℕ) : ℝ)*t
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, echoTwoAxis, echoTwoMatrix]
  all_goals first | ring1 | linear_combination -(Real.sin u ^ 2 / 2)*h |
    linear_combination (Real.sin u ^ 2 / 2)*h

theorem echoTwo_budget (m : ℕ) : 2*(m/2) + m%2 = m := by omega

theorem echoTwo_pureGate_id {m : ℕ} (hm : 2 ≤ m) (V : Mat (Fin 2)) :
    pureGate m 1 V = V ^ m := by
  rw [pureGate, Matrix.conjTranspose_one, Matrix.mul_one, ← pow_succ,
    Nat.sub_add_cancel (show 1 ≤ m by omega)]

#print axioms echoTwoAxis_norm
#print axioms echoTwo_unitary
#print axioms echoTwo_group
#print axioms echoTwo_eq
#print axioms echoTwo_budget
#print axioms echoTwo_pureGate_id

end Phase.UnitaryMemory
