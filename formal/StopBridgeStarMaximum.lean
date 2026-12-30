import StopBridgeStarPlay
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

variable {ks : List ℕ} {H : Type} [Fintype H] {u : H → ℝ} {b : H → Profile p}

theorem Script.isotropic {q : ℝ} (h : Script p (ks ++ [0]) u
    (fun a i => b a i • basis (none : Direction 0))) (hc : Columns q u b) :
    ∃ P : H → Params p → ℝ, Observed ks P ∧ (∀ a, P a 0 = u a ^ 2) ∧
      (∀ a i, partialAtZero (P a) i = 2*u a*b a i) ∧
      infoMatrix P = ((4*q) : ℝ) • 1 := by
  obtain ⟨X,hX,hx,hy⟩ := h.star
  let P := fun a θ => ‖X a θ‖^2
  have hn (a) : P a 0 = u a ^ 2 := by
    change ‖X a 0‖^2 = _
    rw [hx,nominal_mass]
  have hd (a : H) (i : Fin p) : partialAtZero (P a) i = 2*u a*b a i := by
    rw [show P a = (fun θ => ‖X a θ‖^2) from rfl,partialAtZero_norm (X:=X a) (hy a i),
      hx,slope_liftKet]
    simp [basis,mul_assoc,show (default : Direction 0) = none from rfl]
  refine ⟨P,hX.direct,hn,hd,?_⟩
  ext i j
  rw [infoMatrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  calc
    _ = 4*(∑ a, b a i * b a j) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      have hu := hc.nz a
      rw [hd,hd,hn]
      field_simp
      ring
    _ = _ := by rw [hc.gram]; split <;> simp

theorem star_design (hp : 0 < p) (ks : List ℕ) :
    ∃ (H : Type) (_ : Fintype H) (P : H → Params p → ℝ) (T : H → Params p),
      Observed ks P ∧ (∀ a, 0 < P a 0) ∧
      infoMatrix P = (4*precision p ks / p : ℝ) • 1 ∧
      traceFI P = 4*precision p ks ∧ LocallyUnbiased P T ∧
      ∀ v, v ⬝ᵥ v = 1 → varianceAtZero P T v = p / (4*precision p ks) := by
  obtain ⟨H,hH,u,b,hc,hs⟩ := arrangement hp ks
  obtain ⟨P,ho,hn,_,hi⟩ := hs.isotropic hc
  rw [← mul_div_assoc] at hi
  have ht : traceFI P = 4*precision p ks := by
    rw [traceFI,hi,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,
      div_mul_cancel₀ _ (by positivity)]
  obtain ⟨T,hu,hv⟩ := precision_score hp (mul_pos (by norm_num) (precision_pos hp ks))
    ho.bound.1 hi
  refine ⟨H,hH,P,T,ho,?_,hi,ht,hu,hv⟩
  intro a
  rw [hn]
  exact sq_pos_of_ne_zero (hc.nz _)

theorem star_maximum (hp : 0 < p) (ks : List ℕ) :
    IsGreatest {f : ℝ | ∃ (H : Type) (_ : Fintype H) (P : H → Params p → ℝ),
      Observed ks P ∧ traceFI P = f} (4*precision p ks) := by
  constructor
  · obtain ⟨H,hH,P,_,ho,_,_,ht,_⟩ := star_design hp ks
    exact ⟨H,hH,P,ho,ht⟩
  rintro _ ⟨_,_,_,ho,rfl⟩
  exact ho.bound.2

#print axioms Script.isotropic
#print axioms star_design
#print axioms star_maximum
end Phase.MemorySchedule
