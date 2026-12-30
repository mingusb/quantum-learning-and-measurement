import GatePairHybrid

/-!
# A qubit realization of every nonnegative two-state Gram matrix

The first hypothesis is represented by a multiple of the first basis
vector. The second hypothesis has parallel component t and orthogonal
component u. This convention works without a lower bound on the norms.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

def qubit (a b : ℂ) : Ket Bool := WithLp.toLp 2 (fun i => if i then b else a)

theorem qubit_inner (a b c d : ℂ) :
    ⟪qubit a b,qubit c d⟫_ℂ = conj a*c + conj b*d := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, qubit, dotProduct]
  ring

namespace Gram

def t (G : Gram) := G.c / Real.sqrt G.a
def u (G : Gram) := Real.sqrt (G.b - G.t^2)

theorem ht (G : Gram) : 0 ≤ G.t := div_nonneg G.hc (Real.sqrt_nonneg _)
theorem hu (G : Gram) : 0 ≤ G.u := Real.sqrt_nonneg _

theorem parallel (G : Gram) : Real.sqrt G.a * G.t = G.c := by
  rcases G.ha.eq_or_lt with h|h
  · have he := G.bound
    rw [← h,zero_mul] at he
    have hc := sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))
    rw [t,hc,zero_div,mul_zero]
  · exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne'

theorem t_sq (G : Gram) : G.t^2 ≤ G.b := by
  rcases G.ha.eq_or_lt with h|h
  · simpa only [t,← h,Real.sqrt_zero,div_zero,zero_pow (by decide : 2 ≠ 0)] using G.hb
  · rw [t,div_pow,Real.sq_sqrt G.ha,div_le_iff₀ h,mul_comm G.b]
    exact G.bound

theorem components (G : Gram) : G.t^2 + G.u^2 = G.b := by
  rw [u, Real.sq_sqrt (sub_nonneg.mpr G.t_sq), add_sub_cancel]

theorem normal (G : Gram) :
    Real.sqrt G.a * G.u = Real.sqrt (G.a*G.b-G.c^2) := by
  have he : G.a * G.t^2 = G.c^2 := by
    rw [← G.parallel, mul_pow, Real.sq_sqrt G.ha]
  rw [u, ← Real.sqrt_mul G.ha, mul_sub, he]

def entry (G : Gram) (i j : Bool) : ℂ :=
  if i then (if j then G.b else G.c) else (if j then G.c else G.a)

def Realizes {n : Type} [Fintype n] (G : Gram) (v : Bool → Ket n) :=
  ∀ i j, ⟪v i,v j⟫_ℂ = G.entry i j

def state (G : Gram) (s : Bool) : Ket Bool :=
  if s then qubit G.t G.u else qubit (Real.sqrt G.a) 0

variable {G : Gram} {n q : Type} [Fintype n] [Fintype q] {v : Bool → Ket n} {w : Bool → Ket q}

theorem realizes_of_inner (ha : ⟪v false,v false⟫_ℂ = G.a)
    (hb : ⟪v true,v true⟫_ℂ = G.b) (hc : ⟪v false,v true⟫_ℂ = G.c) :
    G.Realizes v := by
  rintro (_|_) (_|_)
  · exact ha
  · exact hc
  · rw [← inner_conj_symm,hc,Complex.conj_ofReal]; rfl
  · exact hb

theorem code (G : Gram) : G.Realizes G.state := by
  apply realizes_of_inner
  · simp only [state, Bool.false_eq_true, ite_false, qubit_inner, Complex.conj_ofReal,
      map_zero,mul_zero,add_zero,← Complex.ofReal_mul,Real.mul_self_sqrt G.ha]
  · simp only [state,ite_true,qubit_inner,Complex.conj_ofReal,← sq,
      ← Complex.ofReal_pow,← Complex.ofReal_add,G.components]
  · simp only [state,Bool.false_eq_true,ite_false,ite_true,qubit_inner,Complex.conj_ofReal,
      map_zero,zero_mul,add_zero,← Complex.ofReal_mul,G.parallel]

theorem Realizes.pair_eq (h : G.Realizes v) : pair (v false) (v true) = G := by
  refine Gram.ext ?_ ?_ ?_
  · exact Complex.ofReal_injective ((self _).symm.trans (h false false))
  · exact Complex.ofReal_injective ((self _).symm.trans (h true true))
  · change ‖⟪v false,v true⟫_ℂ‖ = G.c
    rw [h false true,show G.entry false true = ↑G.c from rfl, Complex.norm_real,
      Real.norm_of_nonneg G.hc]

theorem positive (G : Gram) : (Matrix.of G.entry).PosSemidef := by
  have h : Matrix.of G.entry = (pureColumns G.state)ᴴ * pureColumns G.state := by
    ext i j
    rw [Matrix.of_apply, pureColumns_gram, G.code i j]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

theorem Realizes.encode [DecidableEq n] [DecidableEq q] (hv : G.Realizes v)
    (hw : G.Realizes w) (e : n ↪ q) :
    ∃ R : Matrix q n ℂ, Rᴴ * R = 1 ∧ ∀ i, act R (v i) = w i :=
  pure_align v w e fun i j => (hv i j).trans (hw i j).symm

end Gram

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gram.code
#print axioms QuantumLearning.GatePair.Gram.Realizes.pair_eq
#print axioms QuantumLearning.GatePair.Gram.positive
#print axioms QuantumLearning.GatePair.Gram.Realizes.encode
