import StopBridgeWeighted
import StopBridgeStinespring

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

theorem sum_positive {X : Mat ι} {Y : Mat κ} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (Matrix.fromBlocks X 0 0 Y).PosSemidef := by
  obtain ⟨U,hu⟩ := Phase.Operations.thin_gram hx
  obtain ⟨V,hv⟩ := Phase.Operations.thin_gram hy
  have hp := Matrix.posSemidef_conjTranspose_mul_self (Matrix.fromBlocks U 0 0 V)
  simpa [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,hu,hv] using hp

omit [Fintype ι] in
theorem one_window : Window (1 : Mat ι) := by
  constructor
  · have he : (1 : Mat ι) - (1/2 : ℂ) • 1 = (1-(1/2 : ℂ)) • (1 : Mat ι) := by
      rw [sub_smul,one_smul]
    rw [he]
    exact Matrix.PosSemidef.one.smul (by rw [Complex.nonneg_iff]; norm_num)
  rw [two_smul,add_sub_cancel_right]
  exact Matrix.PosSemidef.one

theorem Window.sum {X : Mat ι} {Y : Mat κ} (hx : Window X) (hy : Window Y) :
    Window (Matrix.fromBlocks X 0 0 Y) := by
  constructor
  · rw [← Matrix.fromBlocks_one (l:=ι) (m:=κ),Matrix.fromBlocks_smul,
      sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add]
    simpa only [smul_zero,neg_zero,zero_add,← sub_eq_add_neg] using
      sum_positive hx.lower hy.lower
  rw [← Matrix.fromBlocks_one (l:=ι) (m:=κ),Matrix.fromBlocks_smul,
    sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add]
  simpa only [smul_zero,neg_zero,zero_add,← sub_eq_add_neg] using
    sum_positive hx.upper hy.upper

omit [Fintype ι] [Fintype κ] in
theorem Window.reorder {X : Mat ι} (hx : Window X) (e : κ ↪ ι) :
    Window (X.submatrix e e) := by
  have hl := hx.lower.submatrix e
  have hu := hx.upper.submatrix e
  simp only [Matrix.submatrix_sub,Pi.sub_apply,Matrix.submatrix_smul,Pi.smul_apply,
    Matrix.submatrix_one e e.injective] at hl hu
  exact ⟨hl,hu⟩

structure Suitable (C : Mat n) (H : ι → Mat n) : Prop where
  state : (C*Cᴴ).trace = 1
  full : (C*Cᴴ).PosDef
  hermitian : ∀ i, (H i).IsHermitian
  balanced : ∑ i, H i * H i = (Fintype.card ι : ℂ) • (1 : Mat n)
  centered : ∀ i, (C*Cᴴ*H i).trace = 0
  stable : Window (gram (C*Cᴴ) H)

theorem Suitable.relabel {C : Mat n} {H : ι → Mat n} (hs : Suitable C H) (e : κ ≃ ι) :
    Suitable C (H ∘ e) := by
  refine ⟨hs.state,hs.full,fun i => hs.hermitian _,?_,fun i => hs.centered _,
    hs.stable.reorder e.toEmbedding⟩
  change ∑ i, H (e i) * H (e i) = _
  rw [Equiv.sum_comp e (fun i => H i * H i),hs.balanced,Fintype.card_congr e]

#print axioms Window.sum
#print axioms Window.reorder
#print axioms Suitable.relabel
end Phase.EchoMemory.Probes
