import CombFactorError

/-!
# Extending an equal-Gram correspondence to a unitary

No rank condition is needed. The correspondence is defined on the
range of the first matrix and extended on its orthogonal complement.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem equal_gram_extension (X Y : Matrix B A ℂ) (h : Xᴴ * X = Yᴴ * Y) :
    ∃ U : Matrix B B ℂ, Isometric U ∧ U * X = Y := by
  let L := X.toEuclideanLin
  let M := Y.toEuclideanLin
  have hn (v : Ket A) : ‖M v‖ = ‖L v‖ := by
    change ‖act Y v‖ = ‖act X v‖
    have he : ‖act Y v‖^2 = ‖act X v‖^2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        act_inner, act_inner, h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  have hs : LinearMap.range L.rangeRestrict = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨N,hN⟩ := L.rangeRestrict.exists_rightInverse_of_surjective hs
  have hn' (v : LinearMap.range L) : L (N v) = v := by
    exact congrArg Subtype.val (DFunLike.congr_fun hN v)
  let V : LinearMap.range L →ₗᵢ[ℂ] Ket B :=
    { toLinearMap := M.comp N
      norm_map' := fun v => by
        change ‖M (N v)‖ = ‖v‖
        rw [hn, hn']
        rfl }
  have he (x : Ket A) : V.extend (L x) = M x := by
    rw [show L x = (L.rangeRestrict x : LinearMap.range L).val from rfl, V.extend_apply]
    change M (N (L.rangeRestrict x)) = M x
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, hn, map_sub, hn']
    change ‖L x - L x‖ = 0
    simp
  let U : Matrix B B ℂ := Matrix.toEuclideanLin.symm V.extend.toLinearMap
  have hu (y : Ket B) : act U y = V.extend y := by
    change U.toEuclideanLin y = _
    rw [show U.toEuclideanLin = V.extend.toLinearMap from LinearEquiv.apply_symm_apply _ _]
    rfl
  refine ⟨U,isometric_of_norm _ (fun v => (congrArg norm (hu v)).trans (V.extend.norm_map v)),?_⟩
  ext i j
  rw [← act_basisKet (U*X) j i, ← act_basisKet Y j i, act_mul, hu]
  exact congrArg (fun z : Ket B => z i) (he (basisKet j))

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.equal_gram_extension
