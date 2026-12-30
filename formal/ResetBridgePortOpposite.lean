import ResetBridgeObstructClassicalCost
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

omit [Nonempty n] [DecidableEq n] in
lemma trace_by_rp (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (X*Y).trace = (rp X Y : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,hx.isHermitian.eq,
    hy.isHermitian.eq,trace_mul_comm]

omit [Nonempty n] in
lemma quadratic_pair (hh : tester V H) (hk : tester V K)
    (hb : (fromBlocks H Z Zᴴ K).PosSemidef) :
    tester V (quadrature H Z K 1 + quadrature H Z K (-1)) := by
  refine ⟨(quadrature_psd hb (by simp)).add (quadrature_psd hb (by simp)),fun X hx => ?_⟩
  rw [quadrature_sum,Matrix.mul_smul,Matrix.mul_add,trace_smul,trace_add,hh.2 X hx,hk.2 X hx,
    Complex.real_smul]
  norm_num

omit [Nonempty n] in
theorem Rotor.flag (h : Rotor V F) : Flag V (F 0) (F Real.pi) := by
  obtain ⟨Z,⟨H,K,hh,hk,hz⟩,he⟩ := h.witness
  have hp := quadratic_pair hh hk hz
  have h1 := quadrature_psd hz (show (1:ℂ) * conj 1 = 1 by simp)
  refine ⟨h.physical _,h.physical _,⟨_,_,h1,hp,
    le_add_of_nonneg_right (quadrature_psd hz (by simp)).nonneg,?_,?_⟩⟩
  · have hx := h.physical 0
    rw [trace_by_rp h1 hx.1,quadrature_rp
      (show rp (F 0) H = 1 by rw [rp,hh.2 _ hx,Complex.one_re])
      (show rp (F 0) K = 1 by rw [rp,hk.2 _ hx,Complex.one_re]) hx.1.isHermitian,he]
    norm_num
  · have hx := h.physical Real.pi
    rw [trace_by_rp h1 hx.1,quadrature_rp
      (show rp (F Real.pi) H = 1 by rw [rp,hh.2 _ hx,Complex.one_re])
      (show rp (F Real.pi) K = 1 by rw [rp,hk.2 _ hx,Complex.one_re]) hx.1.isHermitian,he,
        Complex.exp_pi_mul_I]
    norm_num

end Compete
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Compete.quadratic_pair
#print axioms QuantumLearning.Reset.Reuse.Compete.Rotor.flag
