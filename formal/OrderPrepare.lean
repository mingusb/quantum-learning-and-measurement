import OrderRouting

/-!
# Constructing the isometry before the final call without dividing by a population
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

open QuantumLearning.CombFactor
variable {F : CM}

def HasLast (B : Matrix Lab Ix ℂ) := ∃ (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ),
  Prepared v ∧ Isometric U ∧ B = lastRows v U

def Parallel (B : CM) := ∃ v : Ix → ℂ, Prepared v ∧ B = diagonal v

theorem make_last (hf : F ∈ fixSet) :
    ∃ B, HasLast B ∧ Bᴴ*B = F := by
  obtain ⟨v,hv,hd⟩ := choose_first hf
  obtain ⟨a,b,c,t,q,he⟩ := hf
  have p : F.PosSemidef := he.symm ▸ slice_complex q
  have l : Last F := he.symm ▸ last_form a b c t
  choose W hw using fun z => square_factor (p.submatrix (place z))
  obtain ⟨R,hr⟩ := QuantumLearning.Reset.Ports.pad (D:=Bit) (n:=PairIx)
  have hg : (diagonal v)ᴴ * diagonal v = (listMatrix W)ᴴ * listMatrix W := by
    rw [hd,layers,list_gram]
    exact Finset.sum_congr rfl fun z _ => (hw z).symm
  obtain ⟨U,hu,he⟩ := gramIsoEmbedding _ _ R hr hg
  refine ⟨routed W,⟨v,U,hv,hu,?_⟩,?_⟩
  · rw [lastRows,he]
    rfl
  · ext i j
    rw [routed_gram]
    by_cases e : low i = low j
    · rw [ite_eq_left e, hw, Matrix.submatrix_apply, pack,e,pack]
    · rw [ite_eq_right e,l _ _ e]

theorem par_diagonal (a b : ℝ) :
    shape true a b b 0 = diagonal ![(a:ℂ),b,b,b,b,b,b,a] := by
  rw [← plate_full]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plate]

theorem make_parallel (hf : F ∈ parSet) : ∃ B, Parallel B ∧ Bᴴ * B = F := by
  obtain ⟨a,b,hq,rfl⟩ := hf
  rw [par_diagonal]
  have p : (diagonal ![(a:ℂ),b,b,b,b,b,b,a]).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ _
    fin_cases i <;> simp [Complex.nonneg_iff,hq.left,hq.middle]
  obtain ⟨v,hv,hd⟩ := matrix_normal _ p (by
    rw [trace_diagonal,Fin.sum_univ_eight]
    simp only [Matrix.cons_val]
    have h := congrArg (fun x : ℝ => (x:ℂ)) hq.trace
    push_cast at h
    linear_combination 2*h) (fun _ _ e => diagonal_apply_ne _ e)
  exact ⟨_,⟨v,hv,rfl⟩,hd⟩

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.make_last
#print axioms Phase.ThreeCalls.par_diagonal
#print axioms Phase.ThreeCalls.make_parallel

