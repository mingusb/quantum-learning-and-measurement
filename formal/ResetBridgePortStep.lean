import ResetBridgePortCanon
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

omit [Nonempty n] in
theorem canon_step {H : Mat (I × n)} (hh : H.PosSemidef)
    (hc : Canon V (traceOut H)) (ho : Fintype.card O ≠ 0) :
    Canon (stepSpace V O I) (dilute O H) := by
  refine ⟨dilute_psd O hh,?_,?_⟩
  · rw [← foldTrace,fold_dilute ho,← foldTrace,hc.total]
  · rintro D ⟨Z,hz,hf⟩
    rw [trace_mul_comm,dilute,Matrix.smul_mul,trace_smul,trace_carry_mul,hf,
      trace_mul_comm,trace_carry_mul,hc.kill Z hz,smul_zero]

omit [Nonempty n] in
theorem Canon.dilute_step (hh : Canon V H)
    (hi : Fintype.card I ≠ 0) (ho : Fintype.card O ≠ 0) :
    Canon (stepSpace V O I) (dilute O (dilute I H)) := by
  exact canon_step (dilute_psd I hh.positive) (by rw [fold_dilute hi];exact hh) ho

omit [Nonempty n] [Fintype n] [Fintype I] in
theorem full_fold {X : Mat (O × I × n)} (hp : X.PosSemidef)
    (hf : traceOut X = (Fintype.card O:ℂ) • (1:Mat (I × n))) :
    proc (stepSpace V O I) X := by
  refine ⟨hp,0,V.zero_mem,?_⟩
  rw [foldSub,hf,traceOut_one,sub_self,carry_zero]

omit [Nonempty n] in
theorem carry_step (hx : proc V X) (I O : Type) [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] :
    proc (stepSpace V O I) (carry O (carry I X)) := by
  refine ⟨liftPSD (liftPSD hx.1), (Fintype.card O : ℝ) • (X-1), V.smul_mem _ hx.2, ?_⟩
  rw [foldSub,foldCarry,traceOut_one,← Complex.coe_smul,Complex.ofReal_natCast,carry_smul,
    ← smul_sub]
  congr 1
  rw [← carry_one I n]
  ext ⟨a,i⟩ ⟨b,j⟩
  exact (mul_sub ((1 : Mat I) a b) (X i j) ((1 : Mat n) i j)).symm

omit [Nonempty n] in
theorem send_valid {A B U : Mat (I × n)} (h : Tracks A B U) (d : i ≠ j) (t : ℝ) :
    proc (stepSpace V O I) (send i j B U t) :=
  full_fold ((h.pulse_psd i j (turn_unit _)).smul (by positivity)) (send_fold d B U t)

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.canon_step
#print axioms QuantumLearning.Reset.Reuse.Compete.Canon.dilute_step
#print axioms QuantumLearning.Reset.Reuse.Compete.carry_step
#print axioms QuantumLearning.Reset.Reuse.Compete.send_valid
