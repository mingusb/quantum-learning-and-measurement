import ReceiverDecisionFitBounds

/-!
# An action coordinate for each occurrence of a Simpson sample
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


abbrev Slots (ps : List Panel) := Fin ps.length × Fin 3

def coord (p : Point) : ℂ := ⟨p.x,p.y⟩
def value (p : Panel) : Fin 3 → ℂ := ![coord p.a,coord p.b,coord p.c]
def coeff : Fin 3 → ℝ := ![1,4,1]

def input (ps : List Panel) (k : ℝ) : Tape (Slots ps) :=
  WithLp.toLp 1 fun i => (k*coeff i.2) • value (ps.get i.1) i.2

def background (ps : List Panel) (k : ℝ) : ℂ →ₗ[ℝ] Tape (Slots ps) where
  toFun z := WithLp.toLp 1 fun i => (k*coeff i.2) • z
  map_add' z w := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply,smul_add]
  map_smul' r z := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

def constants (ps : List Panel) (k : ℝ) := LinearMap.range (background ps k)

theorem point_length (p : Point) (z : ℂ) :
    ‖coord p-z‖ = p.length (z.re,z.im) := by
  simp only [Complex.norm_def,Complex.normSq_apply,coord,Complex.sub_re,Complex.sub_im,
    Point.length,Point.dx,Point.dy,pow_two]

theorem panel_norm (p : Panel) (k : ℝ) (hk : 0 ≤ k) (z : ℂ) :
    (∑ i, ‖(k*coeff i) • value p i - (k*coeff i) • z‖) =
      k * panelSpeed (z.re,z.im) p := by
  rw [Fin.sum_univ_three]
  simp only [← smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk]
  change k * |(1:ℝ)| * ‖coord p.a-z‖ + k * |(4:ℝ)| * ‖coord p.b-z‖ +
    k * |(1:ℝ)| * ‖coord p.c-z‖ = _
  simp only [point_length,panelSpeed,abs_one,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  ring

theorem sum_panels (ps : List Panel) (f : Panel → ℝ) :
    (∑ i : Fin ps.length, f (ps.get i)) = (ps.map f).sum := by
  rw [← List.sum_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.point_length
#print axioms QuantumLearning.Receiver.Decision.panel_norm
#print axioms QuantumLearning.Receiver.Decision.sum_panels

