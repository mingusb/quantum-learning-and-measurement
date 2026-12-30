import ResetBridgePortTaps
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

structure CanonRotor (V : Submodule ℝ (Mat n)) (F : ℝ → Mat n) : Prop extends Harmonic V F where
  phase : ∃ E G Z, Canon V E ∧ Canon V G ∧ (fromBlocks E Z Zᴴ G).PosSemidef ∧
    ∀ t, (F t * Z).trace = turn t

omit [Nonempty n] in
theorem CanonRotor.rotor (h : CanonRotor V F) : Rotor V F := by
  obtain ⟨E,G,Z,he,hg,hz,hr⟩ := h.phase
  exact ⟨h.toHarmonic,⟨Z,⟨E,G,he.test,hg.test,hz⟩,hr⟩⟩

omit [Nonempty n] in
theorem send_read (h : Tracks A B U) (d : i ≠ j) (hr : (r • B).trace = 1) (t : ℝ) :
    (send i j B U t * ((r/Fintype.card O) • chord i j U)).trace = turn t := by
  have hO : (Fintype.card O:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [send,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_div_cancel₀ _ hO,
    trace_smul,h.pulse_read d,Complex.real_smul,mul_left_comm]
  rw [trace_smul,Complex.real_smul] at hr
  rw [hr,mul_one]

omit [Nonempty n] in
theorem Taps.signal (h : Taps V I) (ho : 1 < Fintype.card O) :
    ∃ F, CanonRotor (stepSpace V O I) F := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp ho
  obtain ⟨A,B,U,r,h,hr,ha,hb⟩ := h
  have hO : Fintype.card O ≠ 0 := by omega
  have he := canon_step (h.left.smul hr) ha hO
  have hg := canon_step (h.right.smul hr) hb hO
  rw [dilute_scale] at he hg
  refine ⟨send i j B U,⟨⟨send_valid h hij,send_coeff i j B U⟩,⟨_,_,_,he,hg,
    h.scaled_block i j (by positivity : 0 ≤ r/Fintype.card O),?_⟩⟩⟩
  exact send_read h hij (by rw [← foldTrace,hb.total])

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.CanonRotor.rotor
#print axioms QuantumLearning.Reset.Reuse.Compete.send_read
#print axioms QuantumLearning.Reset.Reuse.Compete.Taps.signal
