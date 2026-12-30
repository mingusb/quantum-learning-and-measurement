import Mathlib.Order.Bounds.Basic
import Mathlib.Data.List.Basic

/-!
# Routing earlier output qubits to later inputs

A turn is a pair (input qubits, output qubits). Sending an output back
consumes one available qubit and a unit of the total budget. The last
input can use *only* earlier outputs. Theorems lower and reaches give
the exact number of qubits still held after the last turn. No bound on
the length of the process or the individual port sizes is used.
-/

namespace QuantumLearning.ReturnPath
abbrev Ports := List (ℕ × ℕ)

def total : Ports → ℕ
  | [] => 0
  | (_,b) :: p => b + total p

def width : Ports → ℕ → ℕ
  | [], n => n
  | (a,b) :: p, n => width p (n-a+b)

/-- A feasible routing starting with n unspent outputs, c available returns,
and ending with z unspent outputs. -/
def feasible : Ports → ℕ → ℕ → ℕ → Prop
  | [], n, _, z => n = z
  | (a,b)::p, n, c, z =>
    ∃ s, s ≤ a ∧ s ≤ n ∧ s ≤ c ∧ feasible p (n-s+b) (c-s) z

theorem mono (p : Ports) (x y : ℕ) (h : x ≤ y) : width p x ≤ width p y := by
  induction p generalizing x y with
  | nil => exact h
  | cons v p ih =>
    rcases v with ⟨a,b⟩
    simp only [width]
    apply ih
    omega

theorem upper (p : Ports) (n : ℕ) : width p n ≤ n + total p := by
  induction p generalizing n with
  | nil => simp [width, total]
  | cons v p ih =>
    rcases v with ⟨a,b⟩
    simp only [width, total]
    have hi := ih (n-a+b)
    omega

def optimum (p : Ports) (n c : ℕ) := max (width p n) (n + total p - c)

theorem lower (p : Ports) (n c z : ℕ) (h : feasible p n c z) :
    optimum p n c ≤ z := by
  unfold optimum
  induction p generalizing n c with
  | nil =>
    simp only [feasible] at h
    simp only [width, total]
    omega
  | cons v p ih =>
    rcases v with ⟨a,b⟩
    simp only [feasible] at h
    obtain ⟨s,ha,hn,hc,hf⟩ := h
    have hw := mono p (n-a+b) (n-s+b) (by omega)
    have hi := ih _ _ hf
    simp only [width, total]
    omega

theorem reaches (p : Ports) (n c : ℕ) :
    feasible p n c (optimum p n c) := by
  induction p generalizing n c with
  | nil =>
    simp only [feasible, optimum, width, total]
    omega
  | cons v p ih =>
    rcases v with ⟨a,b⟩
    let s := min a (min n c)
    have hs : optimum ((a,b)::p) n c = optimum p (n-s+b) (c-s) := by
      have hu := upper p (n-s+b)
      simp only [optimum, width, total]
      by_cases eq : n-s+b = n-a+b
      · rw [eq] at hu
        rw [eq]
        dsimp [s] at *
        omega
      · have hm := mono p (n-a+b) (n-s+b) (by dsimp [s]; omega)
        dsimp [s] at *
        omega
    rw [hs]
    simp only [feasible]
    exact ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, by dsimp [s]; omega, ih _ _⟩

theorem sharp (p : Ports) (c : ℕ) :
    IsLeast {z | feasible p 0 c z} (max (width p 0) (total p - c)) := by
  have h : max (width p 0) (total p - c) = optimum p 0 c := by simp [optimum]
  rw [h]
  exact ⟨reaches p 0 c, fun z hz => lower p 0 c z hz⟩

#print axioms sharp
end QuantumLearning.ReturnPath
