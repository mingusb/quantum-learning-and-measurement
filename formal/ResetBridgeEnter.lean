import ResetBridgeIndependent

/-!
# Embedding every preset product record into the archive laboratory
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {α ζ : Type} [Fintype α] [DecidableEq α] [Fintype ζ]

omit [Nonempty n] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Run.extend (h : Run (tests V f) l P) (hf : ∀ x, proc V (f x)) (hl : l ∈ L)
    (X : E → Mat α) (K : ζ → Ω → Mat α) (hk : ∀ y, POVM (fun z => K z y)) :
    Declared.Protocol (blocks V f) ζ L X (fun z x => ∑ y, rp (K z y) (X x) * P y x) := by
  classical
  induction h generalizing α L with
  | empty =>
    simp only [Fintype.sum_unique,mul_one]
    exact .measure X hl (hk _)
  | @cons m l ι Ω _ _ Q P hq _ ih =>
    obtain ⟨H,hh,ht,rfl⟩ := hq
    obtain ⟨Y,hy,he⟩ := readout_map hh ht f
    have hp (x : E) : (Y x).PosSemidef := by
      obtain ⟨C,_,rfl⟩ := hy
      exact C.push_psd (copies_psd _ (hf x).1)
    refine Declared.Protocol.step m hy ?_
    have ht' : l ∈ Declared.after L m := hl
    have hh' := ih ht' (fun x => X x ⊗ₖ Y x) (Output.combine K Output.pin)
      (Output.combined hk Output.pins)
    convert hh' using 1
    funext z x
    rw [Output.combined_read Output.pins (hp x) (X x) z K (fun y => P y x)]
    simp only [he,StopBridge.independent,StopBridge.chain]

omit [Nonempty n] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Run.laboratory (h : Run (tests V f) l P) (hf : ∀ x, proc V (f x)) (hl : l ∈ L) :
    Laboratory V f L P := by
  classical
  have hw (y : Ω) : POVM (fun z : Ω => if z = y then (1:Mat Unit) else 0) := by
    refine ⟨fun z => ?_,by simp⟩
    split
    · exact .one
    · exact .zero
  have he := h.extend hf hl (fun _ => (1:Mat Unit)) (fun z y => if z = y then 1 else 0) hw
  refine ⟨Unit,inferInstance,inferInstance,1,.one,by simp,?_⟩
  convert he using 1
  funext z x
  simp [rp,apply_ite,ite_mul]

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.Run.laboratory
