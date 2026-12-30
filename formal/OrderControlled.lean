import OrderSubinput

/-!
# A pure two-way control with a common first slot
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open QuantumLearning.CombFactor
abbrev ControlLab := Lab ⊕ Lab

def twoRows (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) : Matrix ControlLab Ix ℂ :=
  Matrix.fromRows (lastRows v U) (cols (cols (lastRows w V)))

def TwoOrders (B : Matrix ControlLab Ix ℂ) := ∃ (v w : PairIx → ℂ)
    (U V : Matrix Lab PairIx ℂ), Prepared (Sum.elim v w) ∧ Isometric U ∧ Isometric V ∧
    B = twoRows v w U V

theorem two_gram (v w : PairIx → ℂ) (U V : Matrix Lab PairIx ℂ) :
    (twoRows v w U V)ᴴ * twoRows v w U V =
      (lastRows v U)ᴴ * lastRows v U + rotate (rotate ((lastRows w V)ᴴ * lastRows w V)) := by
  rw [twoRows,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
    cols_gram,cols_gram]

theorem trace_total {F : CM} (n : Normal F) : F.trace = 1 := by
  have h := (normal_iff F).1 n 0 0 0 (by simp) (by simp) (by simp)
  have g : state3 0 0 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [state3,high,mid,low,qubit]
  rwa [eval3, g, Matrix.mul_one] at h

theorem make_two {F : CM} (p : F.PosSemidef) (q : Normal F) (r : Reflects F) :
    ∃ B, TwoOrders B ∧ Bᴴ * B = F := by
  obtain ⟨A,B,hA,hB,tA,tB,e⟩ := two_parts p q r
  obtain ⟨v,U,hU,hv,g⟩ := branch_input hA tA
  obtain ⟨w,V,hV,hw,k⟩ := branch_input (hB.submatrix turn) tB
  have h : (B.submatrix turn turn).trace = B.trace := cycleIx.sum_comp (fun i => B i i)
  refine ⟨_,⟨v,w,U,V,?_,hU,hV,rfl⟩,?_⟩
  · rw [Prepared,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,hv,hw,h,← Matrix.trace_add,e,trace_total q]
  · change (lastRows w V)ᴴ * lastRows w V = rotate B at k
    have rb : rotate (rotate (rotate B)) = B := by
      ext i j
      simp [rotate,turn3]
    rw [two_gram,g,k,rb,e]

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.two_gram
#print axioms Phase.ThreeCalls.trace_total
#print axioms Phase.ThreeCalls.make_two

