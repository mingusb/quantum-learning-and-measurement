import LearnBridgeNetChooser

/-!
# Equivalence between finite nets and calibration by a fixed list of binary tests
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration
open ProductTest

variable {n m : ℕ} {γ ε : ℝ} {X S : Type*}
variable {d : X → X → ℝ} {p : S → X → Set.Icc (0:ℝ) 1}

def Achievable (p : S → X → Set.Icc (0:ℝ) 1) (d : X → X → ℝ) (ε : ℝ) :=
  ∃ m n : ℕ, ∃ tests : Fin m → S, ∃ output : Data m n → X,
    ∀ x, 2/3 ≤ success (vector p tests x) (fun w => d x (output w)) ε

def Calibrates (p : S → X → Set.Icc (0:ℝ) 1) (d : X → X → ℝ) :=
  ∀ ε > 0, Achievable p d ε

theorem covered_of_calibrates (h : Calibrates p d) : Covered d := by
  classical
  intro ε hε
  obtain ⟨m,n,tests,output,hs⟩ := h ε hε
  refine ⟨univ.image output, ?_⟩
  intro x
  by_contra! hn
  have hbad (w : Data m n) : ¬d x (output w) ≤ ε :=
    (hn (output w) (mem_image_of_mem _ (mem_univ w))).not_ge
  have hh := hs x
  simp only [success, hbad, ite_false, Law.const] at hh
  norm_num at hh

theorem calibrates_of_covered [Nonempty X] [Nonempty S] (hp : Contractive p d)
    (hr : Resolves p d) (h : Covered d) : Calibrates p d := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hr ε hε
  have hγ : 0 < δ/5 := by positivity
  obtain ⟨A,ha⟩ := h (δ/5) hγ
  obtain ⟨m,tests,hh⟩ := finite_settings p (δ/5) A
  obtain ⟨n,hn,hb⟩ := large_enough m hγ
  obtain ⟨output,ho⟩ := recovery hp ha tests hh n
  refine ⟨m,n,tests,output,?_⟩
  intro x
  apply confidence _ _ hγ hn hb
  intro w hw
  exact hd x _ (fun t => (ho x w hw t).trans_eq (by ring))

theorem calibration_iff [Nonempty X] [Nonempty S] (hp : Contractive p d) (hr : Resolves p d) :
    Calibrates p d ↔ Covered d :=
  ⟨covered_of_calibrates, calibrates_of_covered hp hr⟩

#print axioms calibration_iff

end QuantumLearning.Calibration
