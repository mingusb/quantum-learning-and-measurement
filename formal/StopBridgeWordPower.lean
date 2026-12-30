import StopBridgeGeometric
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

namespace Short

variable {S : Type} [Fintype S]

def response (c : S → ℂ) (e : S → ℕ) (z : ℂ) := ∑ s, c s * z ^ e s

def quotient (c : S → ℂ) (e : S → ℕ) (z : ℂ) := ∑ s, c s * geo (e s) z

def energy (c : S → ℂ) (e : S → ℕ) (z : ℂ) :=
  ∑ s, (conj (∑ i, c i) * c s).re * ‖geo (e s) z‖^2

theorem length (c : S → ℂ) (e : S → ℕ) (he : ∀ s, e s ≤ n) : Length n (quotient c e) :=
  sum_length (U:=fun s z => c s * geo (e s) z) (fun s => (geo_length (he s)).scale _)

theorem factor (c : S → ℂ) (e : S → ℕ) (z : ℂ) :
    response c e z - ∑ i, c i = quotient c e z * (z-1) := by
  rw [response,quotient,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,geo,geom_sum_mul,mul_sub,mul_one]

theorem geo_scale (m : ℕ) (z : ℂ) :
    ‖geo m z‖^2 * ‖z-1‖^2 = ‖z^m-1‖^2 := by
  rw [← mul_pow,← norm_mul,geo,geom_sum_mul]

theorem separation (a b : ℂ) :
    ‖b-a‖^2 = ‖b‖^2 - ‖a‖^2 + 2 * (conj a * (a-b)).re := by
  rw [← Complex.normSq_eq_norm_sq (b-a),Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,mul_sub,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.sub_re,Complex.ofReal_re,mul_comm (conj a)]
  ring

theorem pair_monomial (d : ℂ) (m : ℕ) (hz : ‖z‖ = 1) :
    (d * (1-z^m)).re + (d * (1-(conj z)^m)).re = d.re * ‖z^m-1‖^2 := by
  rw [← map_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    norm_pow,hz,one_pow,one_pow,Complex.normSq_one,map_one,mul_one]
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im]
  ring

theorem difference (c : S → ℂ) (e : S → ℕ) (z : ℂ) :
    (conj (∑ i, c i) * (∑ i, c i - response c e z)).re =
      ∑ s, (conj (∑ i, c i) * c s * (1-z^e s)).re := by
  rw [response,← sum_sub_distrib,Finset.mul_sum,Complex.re_sum]
  exact sum_congr rfl fun i _ => by congr 1;ring

theorem pair_energy (c : S → ℂ) (e : S → ℕ) (hz : ‖z‖ = 1) :
    (conj (∑ i, c i) * (∑ i, c i - response c e z)).re +
    (conj (∑ i, c i) * (∑ i, c i - response c e (conj z))).re =
    energy c e z * ‖z-1‖^2 := by
  rw [difference,difference,← sum_add_distrib,energy,Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [pair_monomial _ _ hz,mul_assoc,geo_scale]

theorem pair_row (c : S → ℂ) (e : S → ℕ) (hz : ‖z‖ = 1) :
    (‖quotient c e z‖^2 + ‖quotient c e (conj z)‖^2) * ‖z-1‖^2 =
      ‖response c e z‖^2 + ‖response c e (conj z)‖^2 - 2 * ‖∑ i, c i‖^2 +
      2 * energy c e z * ‖z-1‖^2 := by
  have h (w : ℂ) := separation (∑ i, c i) (response c e w)
  have h1 := h z
  have h2 := h (conj z)
  rw [factor,norm_mul,mul_pow] at h1 h2
  rw [show ‖conj z - 1‖ = ‖z-1‖ by rw [← Complex.norm_conj (z-1),map_sub,map_one]] at h2
  linarith only [h1,h2,pair_energy c e hz]

#print axioms pair_row
#print axioms factor
#print axioms pair_monomial
#print axioms difference
end Short
end Phase.Certification.Integrated
