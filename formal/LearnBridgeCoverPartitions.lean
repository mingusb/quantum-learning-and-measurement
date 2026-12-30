import LearnBridgeBinaryCalibration

/-!
# Finite partitions by sets of bounded pseudometric diameter
-/

open Finset
noncomputable section
namespace QuantumLearning.Calibration
open ProductTest

variable {n m : ℕ} {γ ε : ℝ} {X S : Type*}
variable {d d' : X → X → ℝ}

def Partitioned (d : X → X → ℝ) :=
  ∀ ε > 0, ∃ n : ℕ, ∃ c : X → Fin n, ∀ x y, c x = c y → d x y ≤ ε

theorem Partitioned.covered (h : Partitioned d) : Covered d := by
  classical
  intro ε he
  obtain ⟨n,c,hc⟩ := h ε he
  have h' (i : Set.range c) : ∃ x, c x = i.val := i.property
  choose pick hp using h'
  refine ⟨univ.image pick, ?_⟩
  intro x
  let i : Set.range c := ⟨c x, x, rfl⟩
  exact ⟨pick i, mem_image_of_mem _ (mem_univ _), hc x _ (hp i).symm⟩

theorem Covered.partitioned (h : Covered d)
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) : Partitioned d := by
  intro ε he
  obtain ⟨A,hA⟩ := h (ε/2) (half_pos he)
  choose z hz hh using hA
  let f (x) : ↥A := ⟨z x,hz x⟩
  let e := Fintype.equivFin (↥A)
  refine ⟨_, e ∘ f, ?_⟩
  intro x y hxy
  have ha : z x = z y := congrArg Subtype.val (e.injective hxy)
  refine (ht x (z x) y).trans ?_
  rw [hs (z x) y]
  exact (add_le_add (hh x) (ha.symm ▸ hh y)).trans_eq (add_halves ε)

theorem Partitioned.add (h : Partitioned d) (h' : Partitioned d') :
    Partitioned (fun x y => d x y + d' x y) := by
  intro ε he
  obtain ⟨m,f,hf⟩ := h _ (half_pos he)
  obtain ⟨n,g,hg⟩ := h' _ (half_pos he)
  let e := Fintype.equivFin (Fin m × Fin n)
  refine ⟨_,fun x => e (f x,g x),?_⟩
  intro x y hxy
  have h' := e.injective hxy
  exact (add_le_add (hf x y (congrArg Prod.fst h')) (hg x y (congrArg Prod.snd h'))).trans_eq
    (add_halves ε)

theorem partitioned_sum {ι : Type*} (S : Finset ι) (f : ι → X → X → ℝ)
    (hf : ∀ i, Partitioned (f i)) : Partitioned (fun x y => ∑ i ∈ S, f i x y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨1,fun _ => 0,fun _ _ _ => by simpa using he.le⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i).add ih

theorem Partitioned.limit {d : X → X → ℝ}
    (h : ∀ ε > 0, ∃ D : X → X → ℝ, Partitioned D ∧ ∀ x y, d x y ≤ D x y + ε) :
    Partitioned d := by
  intro ε he
  obtain ⟨D,hD,hb⟩ := h _ (half_pos he)
  obtain ⟨n,c,hc⟩ := hD _ (half_pos he)
  exact ⟨n,c,fun x y hxy => (hb x y).trans ((add_le_add_left
    (hc x y hxy) _).trans_eq (add_halves ε))⟩

#print axioms Partitioned.covered
#print axioms Covered.partitioned
#print axioms partitioned_sum

end QuantumLearning.Calibration
