import WordDistanceAmplify

/-!
# Recovering an equal-prior error from a bound on the affinity
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


theorem seventh {a p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/3))
    (ha : a^2 ≤ 4*p*(1-p)) : a^7 ≤ 2*p := by
  have h0 := hp.1
  have h1 : 0 ≤ 1-p := by linarith only [hp.2]
  have h2 : p*(1-p) ≤ 2/9 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2)
      (show 0 ≤ 2/3-p by linarith only [hp.2])]
  have h3 : p*(1-p)^2 ≤ 4/27 := by
    linarith only [mul_nonneg (sq_nonneg (p-1/3))
      (show 0 ≤ 4/3-p by linarith only [hp.2])]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) ha 7).trans ?_
  calc
    _ = (2*p)^2 * (4096 * ((p*(1-p)^2)^2*(p*(1-p))^3)) := by ring
    _ ≤ (2*p)^2 * (4096 * ((4/27)^2*(2/9)^3)) := by
      gcongr
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (by norm_num)

theorem Record.seventh {d : Record} (hd : d.valid) (he : d.err ≤ 1/3) :
    (1-d.h)^7 ≤ 2*d.err :=
  WordDistance.seventh ⟨(Record.err_range hd).1,he⟩ (Record.err_lower hd)

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.seventh
#print axioms QuantumLearning.WordDistance.Record.seventh

