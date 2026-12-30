import ReceiverVectors

/-!
# Enclosing the ideal known-background slope of the same 401 samples
-/

noncomputable section
namespace QuantumLearning.Receiver

def Point.amplitude (z : Point) := Real.sqrt z.power
def Panel.magnitude (p : Panel) := p.a.amplitude + 4*p.b.amplitude + p.c.amplitude
def idealSlope (ps : List Panel) := (ps.map Panel.magnitude).sum

def Point.bracket (z : Point) (l : ℕ) : Bool :=
  decide (l^2 ≤ z.power) && decide (z.power ≤ (l+1)^2)

def slopeChecks : List Panel → List Radii → Bool
  | [],[] => true
  | p::ps,r::rs => p.a.bracket r.a && p.b.bracket r.b && p.c.bracket r.c && slopeChecks ps rs
  | _,_ => false

def baseSlope (rs : List Radii) := (rs.map Radii.total).sum
def topSlope (rs : List Radii) := (rs.map (fun r => r.total + 6)).sum

theorem Point.bracket_le {z : Point} {l : ℕ} (hb : z.bracket l = true) :
    (l:ℝ) ≤ z.amplitude ∧ z.amplitude ≤ (l:ℝ) + 1 := by
  simp only [bracket,Bool.and_eq_true,decide_eq_true_eq] at hb
  refine ⟨(Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr ?_,
    (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)⟩
  · exact_mod_cast hb.1
  · exact_mod_cast hb.2

theorem magnitude_bounds {ps : List Panel} {rs : List Radii} (h : slopeChecks ps rs = true) :
    (baseSlope rs:ℝ) ≤ idealSlope ps ∧ idealSlope ps ≤ topSlope rs := by
  induction ps generalizing rs with
  | nil =>
    cases rs with
    | nil => simp [baseSlope,idealSlope,topSlope]
    | cons => contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [slopeChecks,Bool.and_eq_true] at h
      have ha := Point.bracket_le h.1.1.1
      have hb := Point.bracket_le h.1.1.2
      have hc := Point.bracket_le h.1.2
      have hi := ih h.2
      simp only [baseSlope,idealSlope,topSlope,List.map_cons,List.sum_cons,
        Panel.magnitude,Radii.total] at hi ⊢
      push_cast at hi ⊢
      constructor <;> linarith

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.Point.bracket_le
#print axioms QuantumLearning.Receiver.magnitude_bounds

