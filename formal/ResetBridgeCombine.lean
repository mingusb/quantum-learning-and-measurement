import ResetBridgeBody

/-!
# Combining independent centered reports without increasing variance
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


variable {B C : Procedures E} {F H : E → ℝ}
variable {K T : Set (E →L[ℝ] ℝ)} {g : E →L[ℝ] ℝ} {Y : Ω → ℝ}


def disk : Set (ℝ × ℝ) := {p | p.1^2+p.2^2 ≤ 1}

lemma compact_disk : IsCompact disk := by
  apply ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset
  · exact isClosed_le (by fun_prop) continuous_const
  rintro ⟨x,y⟩ (h : x^2+y^2 ≤ 1)
  exact ⟨⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg y]⟩,
    ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_nonneg x]⟩⟩

lemma choose_pair {x y a b : ℝ} (hx : √a ≤ x) (hy : √b ≤ y) :
    ∃ p ∈ disk, √(a+b) ≤ p.1*x+p.2*y := by
  have hn : 0 ≤ x^2+y^2 := by positivity
  refine ⟨(x / √(x^2+y^2), y / √(x^2+y^2)),?_,?_⟩
  · unfold disk
    simp only [Set.mem_ofPred_eq,div_pow,← add_div,Real.sq_sqrt hn]
    rcases hn.eq_or_lt with hz|hp
    · simp [← hz]
    · exact (div_self hp.ne').le
  · simp only [div_mul_eq_mul_div,← add_div,← sq,Real.div_sqrt]
    exact Real.sqrt_le_sqrt (add_le_add (Real.sqrt_le_iff.mp hx).2 (Real.sqrt_le_iff.mp hy).2)

def combine (K T : Set (E →L[ℝ] ℝ)) : Set (E →L[ℝ] ℝ) :=
  (fun p : (ℝ × ℝ) × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) =>
    p.1.1 • p.2.1 + p.1.2 • p.2.2) '' (disk ×ˢ K ×ˢ T)

def fixedList (D : ℕ → Procedures E) (l : List ℕ) : Procedures E :=
  fun _ _ P => Run D l P

variable {D₀ : ℕ → Procedures E}

theorem Body.cons (hq : Body (D₀ M) F K) (hp : Body (fixedList D₀ l) H T) :
    Body (fixedList D₀ (M::l)) (fun v => F v + H v) (combine K T) where
  compact := (compact_disk.prod (hq.compact.prod hp.compact)).image (by fun_prop)
  available := by
    rintro _ ⟨⟨⟨r,c⟩,z,w⟩,⟨hc,hz,hw⟩,rfl⟩
    obtain ⟨ι,_,Q,Y,hQ,hL,hY⟩ := hq.available z hz
    obtain ⟨Ω,_,P,Z,hP,hR,hZ⟩ := hp.available w hw
    exact ⟨_,_,_,_,Run.cons hQ hP,hL.independent hR,
      Moments.independent hL hR hY hZ (r := r) (c := c) hc⟩
  response := by
    intro v
    obtain ⟨z,hz,ha⟩ := hq.response v
    obtain ⟨w,hw,hb⟩ := hp.response v
    obtain ⟨p,hc,he⟩ := choose_pair ha hb
    exact ⟨_,⟨(p,z,w),⟨hc,hz,hw⟩,rfl⟩,he⟩

lemma zero_moments (P : Ω → E → ℝ) : Moments P (fun _ => 0) 0 := by
  constructor <;> simp [StopBridge.second]

lemma Body.empty (D : ℕ → Procedures E) :
    Body (fixedList D []) (fun _ => 0) {0} where
  compact := isCompact_singleton
  available := by
    rintro _ rfl
    exact ⟨_,_,_,_,Run.empty,empty_law,zero_moments _⟩
  response := fun v => ⟨0,rfl,by simp⟩

theorem Surface.fixed_body (h : Surface V f A) (l : List ℕ)
    (hl : ∀ i ∈ l, 0 < i) :
    ∃ K, Body (fixedList (Meter V f) l) (fun v => Declared.cost (two V f A v) l) K := by
  induction l with
  | nil => exact ⟨_,Body.empty _⟩
  | cons i l ih =>
    obtain ⟨_,h₁⟩ := h.compact_body (hl i List.mem_cons_self)
    obtain ⟨_,h₂⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    exact ⟨_,h₁.cons h₂⟩

theorem Surface.preset_body (h : Surface V f A) (hl : Schedules M L) :
    ∃ K, Body (preset (Meter V f) L) (fun v => best L (two V f A v)) K := by
  let _ : Finite L := hl.finite
  choose K hk using fun s : L => h.fixed_body s.val (hl.positive s.val s.property)
  refine ⟨⋃ s : L, K s, isCompact_iUnion (fun s => (hk s).compact),?_,?_⟩
  · intro z hz
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hz
    obtain ⟨Ω,_,P,Y,hp,hy,hm⟩ := (hk s).available z hs
    exact ⟨Ω,_,P,Y,⟨s.val,s.property,hp⟩,hy,hm⟩
  intro v
  obtain ⟨s,hs,he⟩ := (greatest hl (two V f A v)).1
  obtain ⟨z,hz,hu⟩ := (hk ⟨s,hs⟩).response v
  exact ⟨z,Set.mem_iUnion.mpr ⟨_,hz⟩,by rw [← he];exact hu⟩

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.Body.cons
#print axioms QuantumLearning.Reset.Precision.Surface.fixed_body
#print axioms QuantumLearning.Reset.Precision.Surface.preset_body
