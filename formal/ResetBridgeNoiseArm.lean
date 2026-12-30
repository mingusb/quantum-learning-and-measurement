import ResetBridgeNoiseUniform

/-!
# A single arm pair repeated with one final sign measurement
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {Z : Mat Wire} {c d : ℝ}


structure Arm (v : ℝ) (Z : Mat Wire) (c d : ℝ) : Prop where
  valid : cross channelSpace Z
  real : (channel v * Z).trace = (c:ℂ)
  imaginary : (phaseDerivative v * Z).trace = Complex.I * d

def basis := arms (√(1/2)) 0 0 1

theorem basis_arm (v : ℝ) : Arm v basis v v := by
  have h : (√(1/2))^2 = (1/2:ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨arms_cross (by rw [h];norm_num) (by norm_num),?_,?_⟩
  · rw [basis,nominal_trace,h]
    norm_num
    ring
  · rw [basis,derivative_trace,h]
    norm_num
    ring

def reward (m : ℕ) (c d : ℝ) := ((m:ℝ) * c^(m-1) * d)^2

theorem Arm.nominal (h : Arm v Z c d) (m : ℕ) :
    coherence (uniform m v) (fun _ => Z) = ((c^m:ℝ) : ℂ) := by
  rw [uniform_coherence,h.real,Complex.ofReal_pow]

theorem Arm.value (h : Arm v Z c d) (m : ℕ) :
    (slope (uniform m v) (uniform m 1) (fun _ => Z)).im = (m:ℝ) * c^(m-1) * d := by
  rw [uniform_slope,h.real,h.imaginary,← Complex.ofReal_pow,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul]
  rw [mul_comm Complex.I,← mul_assoc,← Complex.ofReal_mul,Complex.mul_I_im,Complex.ofReal_re]

theorem Arm.lower (h : Arm v Z c d) (hv : Visible v) (m : ℕ) :
    reward m c d ≤ J m v := by
  have he : ((channel v * Z).trace ^ m).im = 0 := by
    rw [← uniform_coherence,h.nominal,Complex.ofReal_im]
  obtain ⟨H,K,hj,hi⟩ := hv.joint_bit m h.valid he
  have hs : Stream.joint (phaseSpaces (Fin m)) H K := hj
  obtain ⟨hp,ht⟩ := hs.bit_test
  rw [← uniform_slope,h.value] at hi
  exact hi.symm.trans_le (hv.allowed hp ht)

theorem Arm.sign (h : Arm v Z c d) (m : ℕ) :
    ∃ E : Bool → Mat Q, (∀ b, (E b).PosSemidef) ∧ ∑ b, E b = 1 ∧
      (∀ b, rp (E b) (state (coherence (uniform m v) (fun _ => Z))) = 1/2) ∧
      protectedInfo (uniform m v) (uniform m 1) (fun _ => Z) E = reward m c d := by
  obtain ⟨E,he,h₁,h₂,h₃⟩ :=
    imaginary_measurement (coherence (uniform m v) (fun _ => Z))
      (by rw [h.nominal,Complex.ofReal_im]) (slope (uniform m v) (uniform m 1) (fun _ => Z))
  rw [h.value] at h₃
  exact ⟨E,he,h₁,h₂,h₃⟩

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.basis_arm
#print axioms QuantumLearning.GuardedPhase.Visibility.Arm.lower
#print axioms QuantumLearning.GuardedPhase.Visibility.Arm.sign
