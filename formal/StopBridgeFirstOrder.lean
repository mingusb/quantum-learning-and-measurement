import StopBridgeDominated

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}
open Filter Asymptotics Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {U : Mat D} {f : E → Mat D} {F G : Mat D → Mat B}

def Matches (U : Mat D) (F G : Mat D → Mat B) : Prop :=
  F U = G U ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (f : E → Mat D), f x = U →
      (∀ᶠ y in 𝓝 x, (f y)ᴴ * f y = 1) → DifferentiableAt ℝ f x →
        ∃ L : E →L[ℝ] Mat B, HasFDerivAt (F ∘ f) L x ∧ HasFDerivAt (G ∘ f) L x

theorem SecondOrder.nominal (h : SecondOrder U F G) (hu : Uᴴ * U = 1) : F U = G U := by
  obtain ⟨c,hc⟩ := h
  have hz := hc U hu
  simpa [sub_eq_zero] using hz

theorem SecondOrder.tangent (h : SecondOrder U F G) (hx : f x = U)
    (hv : ∀ᶠ y in 𝓝 x, (f y)ᴴ * f y = 1) (hf : DifferentiableAt ℝ f x) :
    (fun y => F (f y) - G (f y)) =o[𝓝 x] (fun y => y - x) := by
  subst U
  obtain ⟨c,hc⟩ := h
  have hb : (fun y => F (f y) - G (f y)) =O[𝓝 x] (fun y => ‖f y - f x‖^2) := by
    apply IsBigO.of_bound c
    filter_upwards [hv] with y hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖f y - f x‖)] using hc (f y) hy
  have ho : (fun y => ‖f y - f x‖) =o[𝓝 x] (fun _ => (1:ℝ)) := by
    apply (isLittleO_one_iff ℝ).mpr
    simpa using (hf.continuousAt.tendsto.sub (tendsto_const_nhds (x:=f x))).norm
  have hm := ho.mul_isBigO hf.isBigO_sub.norm_left.norm_right
  apply hb.trans_isLittleO
  simpa only [one_mul,← sq,isLittleO_norm_right] using hm

theorem SecondOrder.matches (h : SecondOrder U F G) (hu : Uᴴ * U = 1)
    (hd : DifferentiableAt ℝ F U) : Matches U F G := by
  refine ⟨h.nominal hu,?_⟩
  intro E _ _ x f hx hv hf
  have hc := (show DifferentiableAt ℝ F (f x) by rwa [hx]).comp x hf
  refine ⟨_,hc.hasFDerivAt,hasFDerivAt_iff_isLittleO.mpr ?_⟩
  refine ((hasFDerivAt_iff_isLittleO.mp hc.hasFDerivAt).sub (h.tangent hx hv hf)).congr
    (fun y => ?_) fun _ => rfl
  simp only [Function.comp_apply,hx, h.nominal hu]
  abel

#print axioms SecondOrder.tangent
#print axioms SecondOrder.matches
end Phase.Radius
