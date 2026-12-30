import ResetBridgePriorTraceModel
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {q : Coordinates (Half B × P) κ} {p : Source B P → Set W → ℝ}
  {u : W → I} {h M : ℝ} {t : W → κ → ℝ}
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts
variable {p' : List Port} {S : Mat (B × P) → Sq p' ℂ}
variable {H : Mat (Half B × P)} {x : κ → ℝ}


def traceScore (S : Mat (B × P) → Sq p' ℂ) (q : Coordinates (Half B × P) κ) (h : ℝ)
    (E : Mat (Fin n → history p')) (x : κ → ℝ) (i : κ) :=
  let G := jointDensity (split P (halves B)) q h (traceLikelihood S q E)
  G x * part (fun z => Real.log (G z)) x i

theorem trace_identity (hh : 0 < h) (hr : 2 * radius (Fintype.card (B × P)) h ≤ 1/2)
    (g : Packing n S) (hu : S 1 = 1)
    (hc : DifferentiableAt ℝ (cut (split P (halves B)) q h) x)
    {E : Mat (Fin n → history p')} (hp : E.PosSemidef) (i : κ) :
    traceScore S q h E x i = _root_.Phase.rp (traceTangent n S q h x i) E := by
  let s := split P (halves B)
  let G := jointDensity s q h (traceLikelihood S q E)
  by_cases he : E = 0
  · subst E
    simp [traceScore,jointDensity,traceLikelihood,_root_.Phase.rp]
  have hf : DifferentiableAt ℝ (traceLikelihood S q E) x :=
    (_root_.Phase.pairMap E).toContinuousLinearMap.differentiableAt.comp x
      ((trace_smooth g q).differentiable one_ne_zero x)
  rw [← trace_part g hc]
  by_cases hz : amp s q h x = 0
  · rw [joint_deriv hc hf]
    change _ = scoreMass s q h _ _ _ / _
    simp [traceScore,jointDensity,density,scoreMass,hz,show amp (split P (halves B)) q h x = 0 from hz]
  have ha := support (doubles P (halves B)) hh hr hz
  have hg : G x ≠ 0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero _ hz)
      (Z_pos (doubles P _) q hh).ne') (trace_pos g hu ha hp he).ne'
  have hd : DifferentiableAt ℝ (amp s q h) x := (root_smooth h x).mul hc
  have hg' : DifferentiableAt ℝ G x := by
    unfold G jointDensity density
    simp only [div_eq_mul_inv]
    exact ((hd.pow 2).mul_const _).mul hf
  exact log_deriv hg' hg i

def traceMoment (S : Mat (B × P) → Sq p' ℂ) (q : Coordinates (Half B × P) κ) (h : ℝ)
    (a : κ → ℝ) (E : Mat (Fin n → history p')) (x : κ → ℝ) :=
  ∑ i, (a i - x i) * traceScore S q h E x i

theorem trace_linear (hh : 0 < h) (hr : 2 * radius (Fintype.card (B × P)) h ≤ 1/2)
    (g : Packing n S) (hu : S 1 = 1)
    (hc : DifferentiableAt ℝ (cut (split P (halves B)) q h) x)
    {E : Mat (Fin n → history p')} (hp : E.PosSemidef) (a : κ → ℝ) :
    traceMoment S q h a E x =
      ∑ i, _root_.Phase.rp (traceTangent n S q h x i) (a i • E - x i • E) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_identity hh hr g hu hc hp,← sub_smul,_root_.Phase.rp_smul]

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.trace_identity
#print axioms QuantumLearning.Reset.CosinePrior.trace_linear
