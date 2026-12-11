import Mathlib

def wishpool_target_prop : Prop :=
  let Point (n : ℕ) : Type := {p : ℕ × ℕ // p.1 + p.2 < n}
  let squaredDistance (p q : ℕ × ℕ) : ℤ :=
    let dx : ℤ := (p.1 : ℤ) - (q.1 : ℤ)
    let dy : ℤ := (p.2 : ℤ) - (q.2 : ℤ)
    dx ^ 2 + dx * dy + dy ^ 2
  let paletteSizes (n : ℕ) : Set ℕ :=
    {k | ∃ color : Point n → Fin k,
      ∀ p q r : Point n, p ≠ q → p ≠ r → q ≠ r →
        squaredDistance p.val q.val = squaredDistance p.val r.val →
        squaredDistance p.val q.val = squaredDistance q.val r.val →
        ¬ (color p = color q ∧ color p = color r)}
  ∃ f : ℕ → ℕ,
    (∀ n : ℕ, 0 < n → IsLeast (paletteSizes n) (f n)) ∧
      Filter.Tendsto
        (fun n : ℕ => (f (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (0 : ℝ))
