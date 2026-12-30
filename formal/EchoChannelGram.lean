import EchoChannelBase

/-!
# The operator-valued Gram of a free slot

The scalar one-slot identity determines a block for each external
input. Complex polarization identifies the whole matrix of that block,
including its off-diagonal entries. Every slot Gram factors as the
output identity tensored with a positive matrix on sensor input times
external input.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n a h : Type} [Fintype a] [DecidableEq a]

lemma channel_quadratic_ext {S T : Mat a} (he : ∀ x : Ket a, ‖x‖ = 1 →
    star x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ (T *ᵥ x.ofLp)) : S = T := by
  have h (x : Ket a) (hx : ‖x‖ = 1) :
      ⟪S.toEuclideanLin x,x⟫_ℂ = ⟪T.toEuclideanLin x,x⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conj_symm (T.toEuclideanLin x) x]
    apply congrArg (starRingEnd ℂ)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm, dotProduct_comm _ (star x.ofLp)]
    exact he x hx
  apply Matrix.toEuclideanLin.injective
  apply (ext_inner_map _ _).mp
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hv := h _ (norm_smul_inv_norm (𝕜 := ℂ) hx)
  rw [map_smul, map_smul, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right] at hv
  have hn : (RCLike.ofReal ‖x‖ : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  have hc := (map_ne_zero (starRingEnd ℂ)).mpr hn
  exact mul_left_cancel₀ hn (mul_left_cancel₀ hc hv)

def channelFiber (i : n × n) (u : a) := (i.1,i.2,u)

variable [Fintype h]

omit [DecidableEq a] in
lemma channelPin_gram (M : Matrix h (n × n × a) ℂ) (x : Ket a) (i j : n × n) :
    ((channelPin M x)ᴴ * channelPin M x) i j =
      star x.ofLp ⬝ᵥ ((Mᴴ * M).submatrix (channelFiber i) (channelFiber j) *ᵥ x.ofLp) := by
  let N := fun u => M.submatrix id (channelFiber u)
  have hg : (Mᴴ * M).submatrix (channelFiber i) (channelFiber j) = (N i)ᴴ * N j := rfl
  rw [hg, ← act_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

variable [DecidableEq n]

theorem channel_gram_factor (M : Matrix h (n × n × a) ℂ)
    (hh : ∀ x : Ket a, ‖x‖ = 1 → ∃ R : Mat n, (channelPin M x)ᴴ * channelPin M x = carry n R) :
    ∃ R : Mat (n × a), R.PosSemidef ∧ Mᴴ * M = carry n R := by
  by_cases hn : Nonempty n
  · let o := Classical.choice hn
    let w := fun j : n × a => (o,j)
    let R := (Mᴴ * M).submatrix w w
    have hb (i j : n × n) :
        (Mᴴ * M).submatrix (channelFiber i) (channelFiber j) =
          if i.1 = j.1 then
            (Mᴴ * M).submatrix (channelFiber (o,i.2)) (channelFiber (o,j.2))
          else 0 := by
      apply channel_quadratic_ext
      intro x hx
      obtain ⟨S,hs⟩ := hh x hx
      rw [← channelPin_gram, hs]
      split
      · rename_i h
        rw [← channelPin_gram, hs]
        simp [carry, Matrix.one_apply, h]
      · rename_i h
        simp [carry, h]
    refine ⟨R,(posSemidef_conjTranspose_mul_self M).submatrix w,?_⟩
    ext ⟨i,j,u⟩ ⟨k,l,v⟩
    have he := congrArg (fun D : Mat a => D u v) (hb (i,j) (k,l))
    by_cases hik : i = k <;> simpa [carry, Matrix.one_apply, R, w, channelFiber, hik] using he
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨0,Matrix.PosSemidef.zero,?_⟩
    ext i j
    exact isEmptyElim i.1

variable [Fintype n] {m : ℕ} {U : Mat n} {K : Matrix h (Slots m n × a) ℂ}

theorem ChannelTest.branch_gram (ht : ChannelTest K) (hu : Uᴴ * U = 1) (b : Fin m) :
    ∃ R : Mat (n × a), R.PosSemidef ∧
      (channelBranch K U b)ᴴ * channelBranch K U b = carry n R := by
  apply channel_gram_factor
  intro x hx
  have := (ht x hx).nonempty_input (Nat.zero_lt_of_lt b.isLt)
  obtain ⟨ρ,_,_,he⟩ := conditional_density (ht x hx) b hu
  refine ⟨ρᵀ,?_⟩
  rw [channelPin_branch, conjTranspose_mul, ← he]
  simp only [Fintype.sum_unique, Matrix.mul_assoc]

#print axioms channel_quadratic_ext
#print axioms channel_gram_factor
#print axioms ChannelTest.branch_gram

end Phase.UnitaryMemory
