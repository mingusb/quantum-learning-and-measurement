import LearnBridgeOutcomeTree

/-!
# Fair classical choices and the terminal report coin
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
variable {imag : Bool} {z : ℂ} {D D' : Op E} {H : Op (Q E)}
  {h k : E → ℝ} {g' : Q E → ℝ}

omit [CompleteSpace E] in
theorem Encodes.fair (hh : Encodes imag z D h) (hk : Encodes imag z D' k) :
    Encodes imag z ((2:ℂ)⁻¹ • (D+D')) (fun v => (h v + k v)/2) := by
  intro v
  rw [map_smul, smul_eq_mul, map_add, ← mul_assoc, mul_right_comm z, mul_add z,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, report_mul_real, map_add, ← hh, ← hk]
  ring

omit [CompleteSpace E] in
theorem Encodes.weight {c : ℂ} (hh : Encodes imag (z*c) D h) :
    Encodes imag z (c • D) h := by
  intro v
  rw [map_smul, smul_eq_mul, ← mul_assoc, hh]

omit [CompleteSpace E] in
theorem Encodes.neg (hh : Encodes imag (-z) D h) : Encodes imag z (-D) h := by
  intro v
  rw [map_neg, mul_neg, ← neg_mul, hh]

omit [CompleteSpace E] in
theorem coin_encoded (imag : Bool) (z : ℂ) :
    Encodes imag z (1 : Op E) (fun v => coin imag z * ‖v‖^2) := by
  intro v
  rw [expect_one, report_mul_real, coin]
  ring

variable {functions : ℂ → E → ℝ}

def zRun (P : Path l r) (M : Bath E a) (functions : ℂ → E → ℝ) (z : ℂ) (v : E) :=
  P.sample M (fun w => functions z w.fst + functions z w.snd) (prepZ v)

def yRun (P : Path l r) (M : Bath E a) (functions : ℂ → E → ℝ) (z : ℂ) (v : E) :=
  P.sample M (fun w => functions z (y true w) + functions (-z) (y false w)) (prepX v)

def joint (P : Path l r) (M : Bath E a) (s : Bool) (functions : ℂ → E → ℝ) (z : ℂ) (v : E) :=
  (zRun P M functions (z * weightZ s) v + yRun P M functions z v)/2

theorem z_encoded (P : Path l r) (M : Bath E a) (h : ∀ z, Encodes imag z D (functions z)) (z : ℂ) :
    Encodes imag z (discard (P.read M) D) (zRun P M functions z) :=
  (P.encode M (h z).discard).input prepZ_normal

theorem y_encoded (P : Path l r) (M : Bath E a) (h : ∀ z, Encodes imag z D (functions z)) (z : ℂ) :
    Encodes imag z (measureY (P.read M) D) (yRun P M functions z) :=
  (P.encode M ((h z).project (h (-z)))).input prepX_normal

theorem joint_encoded (P : Path l r) (M : Bath E a) (s : Bool)
    (h : ∀ z, Encodes imag z D (functions z)) (z : ℂ) :
    Encodes imag z (read s (P.read M) D) (joint P M s functions z) :=
  (z_encoded P M h (z * weightZ s)).weight.fair (y_encoded P M h z)

#print axioms coin_encoded
#print axioms joint_encoded

end QuantumLearning.Control.Spin
