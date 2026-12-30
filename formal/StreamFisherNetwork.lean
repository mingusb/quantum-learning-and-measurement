import StreamFisherThirty
import StreamSweep
import FisherReceiver

/-!
# Circuit reads for the two list designs

All local testers and controlled arms are frozen. The circuits realizing
the devices may vary without a differentiable choice of purification.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open QuantumLearning.CombFactor QuantumLearning.CombFactor.Network Filter Topology
open Metrology (jStar regular_receiver observed)

variable {m : ℕ} {P : Fin m → List Port}
  {c : ℝ → ∀ i, Circuit (P i)} {z : ℝ → Fin m → ℂ} {l t u : ℝ}
  {H K : Mat (∀ i, history (P i))} {X D F Z : ∀ i, Sq (P i) ℂ}

def listSpace (P : Fin m → List Port) : Spaces (fun i => history (P i)) :=
  fun i => portSpace (P i)

def readings (c : ℝ → ∀ i, Circuit (P i)) (z : ℝ → Fin m → ℂ) (x : ℝ) :
    ∀ i, Mat (history (P i)) :=
  fun i => (c x i).scaled (z x i)

/-- Probability of a complete record, computed from local tester output states. -/
def recordLaw (T : ∀ i, Tester (P i) (history (P i))) (E : ∀ i, history (P i) → Sq (P i) ℂ)
    (c : ℝ → ∀ i, Circuit (P i)) (z : ℝ → Fin m → ℂ) (y : ∀ i, history (P i)) (x : ℝ) : ℝ :=
  ∏ i, observed (T i) (E i (y i)) (c x i) (z x i)

def recordInformation (T : ∀ i, Tester (P i) (history (P i))) (E : ∀ i, history (P i) → Sq (P i) ℂ)
    (c : ℝ → ∀ i, Circuit (P i)) (z : ℝ → Fin m → ℂ) (t : ℝ) : ℝ :=
  ∑ y : ∀ i, history (P i), if 0 < recordLaw T E c z y t then
    deriv (recordLaw T E c z y) t ^ 2 / recordLaw T E c z y t else 0

theorem record_eq (T : ∀ i, Tester (P i) (history (P i))) (E : ∀ i, history (P i) → Sq (P i) ℂ)
    (G : ∀ i, history (P i) → Sq (P i) ℂ) (hg : ∀ i y, (G i y).PosSemidef)
    (he : ∀ i y C w, observed (T i) (E i y) C w = rp (G i y) (C.scaled w))
    (ht : t ∈ Set.Ioo l u) (hc : ∀ x ∈ Set.Ioo l u, ∀ i, (c x i).ValidAt (z x i)) :
    recordInformation T E c z t = lawInformation (independent G) (readings c z) t := by
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : recordLaw T E c z y =ᶠ[𝓝 t] outcomeLaw (independent G) (readings c z) y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hp : ∀ i, (readings c z x i).PosSemidef :=
      fun i => ((c x i).physical _ (hc x hx i)).1
    rw [independent_law hp hg y]
    simp only [recordLaw,he,readings]
  rw [h.eq_of_nhds,h.deriv_eq]

lemma bitInformation_eq {p : ℝ → ℝ}
    (hp : p =ᶠ[𝓝 t] fun x => rp H (tensor (readings c z x)))
    (hq : (fun x => 1-p x) =ᶠ[𝓝 t] fun x => rp K (tensor (readings c z x))) :
    bitInformation p t = lawInformation (bitEffects H K) (readings c z) t := by
  have h₁ : p =ᶠ[𝓝 t] outcomeLaw (bitEffects H K) (readings c z) true := hp
  have h₀ : (fun x => 1-p x) =ᶠ[𝓝 t] outcomeLaw (bitEffects H K) (readings c z) false := hq
  have hq' : 1-p t = outcomeLaw (bitEffects H K) (readings c z) false t := h₀.eq_of_nhds
  rw [bitInformation,lawInformation,Fintype.sum_bool,h₀.deriv_eq,h₁.deriv_eq,hq',h₁.eq_of_nhds]

/-- The same arms and the axis −i give the two readout laws for every circuit representative. -/
theorem Parity.network (h : Parity (listSpace P) X D F Z H K)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0) (hm : 1 ≤ m) :
    ∃ a b : ∀ i, Arm (P i),
      (∀ i, (a i).wiresᴴ * (b i).wires = (outputDim (P i) : ℂ) • compensated F X Z i) ∧
      ∀ (C : ∀ i, Circuit (P i)) (w : Fin m → ℂ), (∀ i, (C i).ValidAt (w i)) →
        let Y : ∀ i, Mat (history (P i)) := fun i => (C i).scaled (w i)
        serial (siteArms a b C w) (-Complex.I) = rp H (tensor Y) ∧
        simultaneous (siteArms a b C w) (-Complex.I) hm = rp H (tensor Y) ∧
        1 - rp H (tensor Y) = rp K (tensor Y) := by
  choose a b he using fun i => arms_realized (ha i) (ho i) (h.blocks i)
  refine ⟨a,b,he,fun C w hc => ?_⟩
  have hu : ∀ i, UnitArms (siteArms a b C w i) := fun i => branchUnit _ _ (hc i)
  let Y : ∀ i, Mat (history (P i)) := fun i => (C i).scaled (w i)
  have hp : ∀ i, proc (listSpace P i) (Y i) := fun i => (C i).physical _ (hc i)
  have hr : serial (siteArms a b C w) (-Complex.I) = rp H (tensor Y) :=
    (serial_eq he hc _).trans (h.law Y hp).symm
  exact ⟨hr,(equal_readouts hu _ hm).trans hr,by linarith only [h.test.rp_sum hp]⟩

#print axioms record_eq
#print axioms bitInformation_eq
#print axioms Parity.network

end Phase.Stream
