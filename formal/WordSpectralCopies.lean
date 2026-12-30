import WordSpectralUniversal

/-!
# Homogeneous amplitudes normalized on identical unitary inputs
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}

def homogeneous (A : Matrix q (Slots m n) ℂ) (U : Mat n) : Ket q :=
  WithLp.toLp 2 (A *ᵥ productKet m U)

def OnUnits (A : Matrix q (Slots m n) ℂ) :=
  ∀ X : Mat n, Xᴴ*X = 1 → ‖homogeneous A X‖ = 1

omit [DecidableEq n] [Fintype q] in
lemma homo_phase (z : ℂ) :
    homogeneous A (z • V) = z^m • homogeneous A V := by
  have ht : productKet m (z • V) = z^m • productKet m V := by
    funext s
    simp [productKet,choiKet,Finset.prod_mul_distrib]
  ext i
  simp only [homogeneous,WithLp.ofLp_toLp,ht,Matrix.mulVec_smul,Pi.smul_apply,
    PiLp.smul_apply]

omit [DecidableEq n] in
theorem homo_band {f : ℝ → Mat n} {b : ℝ} (h : ∀ j k, Band b (fun t => f t j k)) :
    Band (m*b) (fun t => homogeneous A (f t)) := by
  apply ket_band
  intro j
  have ht (s : Slots m n) : Band (m*b) (fun t => productKet m (f t) s) := by
    have hk := prod_band (a:=fun _ : Fin m => b) (h:=fun i t => choiKet (f t) (s i))
      (fun i => h (s i).1 (s i).2) Finset.univ
    simpa only [productKet,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hk
  exact sum_band (g:=fun s t => A j s * productKet m (f t) s)
    (fun s => (ht s).const_mul _)

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.homo_phase
#print axioms QuantumLearning.WordSpectral.homo_band

