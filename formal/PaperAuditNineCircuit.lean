import PaperAuditNineSearch
import WordSelectionFisher
import WordFamilyReceiver

/-!
# An explicit sequential and parallel circuit for the one-ninth guarantee
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordFamily CombFactor CombFactor.Network
variable {ι Ω : Type} {P : ι → List Port} {c : ℝ → ∀ i, Circuit (P i)}
    {z : ℝ → ι → ℂ} {D : ∀ i, Sq (P i) ℂ} {l t u : ℝ}
variable {α : ℝ} {b : ℕ}

theorem estimated_ninth [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (ht : t ∈ Set.Ioo l u) (hc : ∀ x ∈ Set.Ioo l u, ∀ i, (c x i).ValidAt (z x i))
    (hf : ∀ i, HasDerivAt (fun x => (c x i).scaled (z x i)) (D i) t) {slots : Ω → Finset ι}
    (O : Scheduler slots α) (hm : ∀ w, (slots w).card ≤ b) :
    let S := fun i => portSpace (P i)
    let f := fun x i => (c x i).scaled (z x i)
    let J := α^2 * optimum slots S f t / 9
    ∃ V U, (∀ i, f t i = V i * (V i)ᴴ) ∧
      (∀ i, Base (S i) (f t i) (D i) (V i) (U i)) ∧
      let w := Nine.scheduleNine O S (f t) D V U b
      J ≤ WordFamily.score S (f t) D (slots w) ∧
      ((slots w) = ∅ → J ≤ 0) ∧
      ∀ {m : ℕ} (e : Fin m ≃ slots w) (hn : 1 ≤ m),
        Readout hn (fun x i => c x (e i)) (fun x i => z x (e i)) (fun i => D (e i)) t J := by
  let _ : ∀ i, Nonempty (history (P i)) := fun i => history_nonempty _ (ha i) (ho i)
  let S := fun i => portSpace (P i)
  let f := fun x i => (c x i).scaled (z x i)
  have hv : ∀ i, traceless (S i) := fun i => portSpace_traceless _
  have hp (x : ℝ) (hx : x ∈ Set.Ioo l u) (i : ι) : proc (S i) (f x i) :=
    (c x i).physical _ (hc x hx i)
  obtain ⟨V,B,hv',hd,hr⟩ := Stream.curve_data ht hp hf
  choose U hU using fun i => base_exists (hv i) (hv' i) (hd i)
  have hh := Nine.score_nine hv ht hp hf hv' hU hr O hm
  refine ⟨V,U,hv',hU,hh,?_,?_⟩
  · intro he
    rw [he] at hh
    exact hh.trans_eq (empty_score hv (hp t ht) D)
  · intro m e hn
    exact ordered_readout e hn ha ho ht hc hf hh

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.estimated_ninth

