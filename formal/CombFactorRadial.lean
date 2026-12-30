import CombFactorProcess

/-!
# Half-plane regularity after serial contraction

Entrywise half-plane bounds and radial limits pass through the full
process and its overlap with any fixed reference tester state.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

structure Radial (f : ℂ → ℂ) (r : ℂ) : Prop where
  regular : Regular f
  limit : Tendsto (fun y : ℝ => f y) atTop (𝓝 r)

theorem Radial.const (a : ℂ) : Radial (fun _ => a) a :=
  ⟨Regular.const a, tendsto_const_nhds⟩

theorem Radial.mul {f g : ℂ → ℂ} {r s : ℂ} (h : Radial f r) (k : Radial g s) :
    Radial (fun z => f z * g z) (r * s) :=
  ⟨h.regular.mul k.regular, h.limit.mul k.limit⟩

theorem Radial.sum {I : Type} (s : Finset I) {f : I → ℂ → ℂ} {r : I → ℂ}
    (h : ∀ i, Radial (f i) (r i)) :
    Radial (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, r i) :=
  ⟨Regular.sum s f (fun i => (h i).regular),
    tendsto_finsetSum _ (fun i _ => (h i).limit)⟩

variable {d : Process P R}

theorem Process.Valid.radial (h : d.Valid) (i : history P) (r : R) :
    Radial (fun z => d.active z i r) (d.rest i r) := by
  induction d with
  | start => exact Radial.const _
  | add p D pre u ih =>
    rcases i with ⟨b,a,k⟩
    rw [Process.Valid] at h
    simp only [active, rest, assemble_apply]
    exact Radial.sum univ (f := fun j z => pre.active z k j * u.active z (b,r) (a,j))
      (fun j => (ih h.1 k j).mul ⟨h.2.regular _ _, h.2.radial _ _⟩)

def Tester.observation (t : Tester P G) (d : Process P R) (z : ℂ) : ℂ :=
  trace (t.F * d.active z * d.restᴴ)

theorem Tester.observation_eq (t : Tester P G) (d : Process P R) (z : ℂ) :
    t.observation d z = overlap (t.standby d) (t.signal d z) :=
  (overlap_test t.wires d.rest (d.active z)).symm

theorem Tester.observation_radial (t : Tester P G) (h : d.Valid) :
    Radial (t.observation d) 1 := by
  have he : trace (t.F * d.rest * d.restᴴ) = 1 :=
    (overlap_test t.wires d.rest d.rest).symm.trans (t.rest_normalized h)
  rw [← he]
  unfold observation
  simp only [trace, diag_apply, Matrix.mul_apply]
  refine Radial.sum univ (f := fun i z => ∑ r, (∑ j, t.F i j * d.active z j r) * d.restᴴ r i) ?_
  intro i
  refine Radial.sum univ (f := fun r z => (∑ j, t.F i j * d.active z j r) * d.restᴴ r i) ?_
  intro r
  exact (Radial.sum univ (f := fun j z => t.F i j * d.active z j r)
    (fun j => (Radial.const _).mul (h.radial j r))).mul (Radial.const _)

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.Tester.observation_radial

