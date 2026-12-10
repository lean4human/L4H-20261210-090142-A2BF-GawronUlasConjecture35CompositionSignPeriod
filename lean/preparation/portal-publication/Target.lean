import Mathlib

/-- The sign interpretation of Gawron–Ulas Conjecture 3.5. -/
def wishpool_target_prop : Prop :=
  ∀ (m k : ℕ), 0 < m → Even m →
    let p := m + 1
    let compositionCount (i n : ℕ) : ℕ :=
      Nat.card {parts : Fin i → Fin m //
        (Finset.univ.sum fun j : Fin i => (parts j).val + 1) = n}
    let weightedSum (n : ℕ) : ℤ :=
      (Finset.range (n + 1)).sum fun i : ℕ =>
        (-1 : ℤ) ^ i * (i : ℤ) ^ k * (compositionCount i n : ℤ)
    let signAt (n : ℕ) : ℤ := Int.sign ((-1 : ℤ) ^ n * weightedSum n)
    let eventualPeriod (d : ℕ) : Prop :=
      0 < d ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → signAt (n + d) = signAt n
    eventualPeriod (2 * p) ∧
      (∀ d : ℕ, eventualPeriod d → 2 * p ≤ d) ∧
      (2 * p ≤ k → ∃ start : ℕ, ∀ j : ℕ,
        signAt (start + j) = if j % (2 * p) < p then (1 : ℤ) else -1)
