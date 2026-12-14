import Mathlib

def wishpool_target_prop : Prop := (
let admissible : ℕ → ℕ → Prop := fun n t =>
  0 < t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (Squarefree a ↔ Squarefree (a + t))
∃ c : ℝ, 0 < c ∧
  ∃ N : ℕ, 1 ≤ N ∧
    ∀ n : ℕ, N ≤ n →
      ∃ t : ℕ, admissible n t ∧
        (∀ s : ℕ, admissible n s → t ≤ s) ∧
        Real.exp (Real.rpow (n : ℝ) c) < (t : ℝ)
)
