import StopBridgeStarLaw
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor
namespace Star
variable {m : ℕ}

variable {H : Type} [Fintype H] {Y : H → Params p → Direction 0 → ℂ}
  {u : H → ℝ} {b : H → Profile p}

theorem survival_info {q : ℝ} (hc : Columns q u b)
    (hy : ∀ a, RealResponse (1 : Matrix (Fin p) (Fin p) ℝ) (Y a)
      (u a • basis none) (fun i => b a i • basis none))
    (h0 : survivalLaw Y 0 none = 0) :
    infoMatrix (fun a θ => survivalLaw Y θ a) = (4*q) • 1 := by
  have hn (a) : survivalLaw Y 0 (some a) = u a ^ 2 := by
    simp [survivalLaw,(hy a).nominal,Complex.norm_real,Real.norm_eq_abs,basis]
  have hd (a : H) (i : Fin p) :
      partialAtZero (fun θ => survivalLaw Y θ (some a)) i = 2*u a*b a i := by
    change deriv (fun x : ℝ => ‖Y a (Pi.single i x) none‖^2) 0 = _
    rw [((hy a).outcome i none).deriv]
    simp [basis,Matrix.one_apply]
  ext i j
  rw [infoMatrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Fintype.sum_option,h0,div_zero,zero_add]
  calc
    _ = 4*(∑ a, b a i * b a j) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      have hu := hc.nz a
      rw [hd,hd,hn]
      field_simp
      ring
    _ = _ := by rw [hc.gram]; split <;> simp

theorem record (hp : 0 < p) (ks : List ℕ) :
    ∃ (H : Type) (_ : Fintype H) (J : H → Mat (Slots (ks.length+1) (Direction p)))
      (T : Fin p → H → ℝ),
      JointTester J ∧ Observed ks (fun a θ => outputLaw J (U p) θ a) ∧
      Estimates (outputLaw J (U p)) T 1 ((1/(4*(precision p ks / p)) : ℝ) • 1) ∧
      infoMatrix (fun a θ => outputLaw J (U p) θ a) =
        (4*(precision p ks / p) : ℝ) • 1 := by
  obtain ⟨H,hH,u,b,hc,hs⟩ := arrangement hp ks
  obtain ⟨Y,hy,hr⟩ := hs.realize (adapted p)
  obtain ⟨J,hj,hp'⟩ := tester hy
  obtain ⟨h0,he⟩ := survival_estimates hc (div_pos (precision_pos hp _) (by positivity)) hr
  refine ⟨_,_,J,settle (scaledCol (precision p ks / p) u b),hj,?_⟩
  rw [hp']
  exact ⟨observe hy,he,survival_info hc hr h0⟩

#print axioms survival_info
#print axioms record
end Star
end Phase.MemorySchedule
