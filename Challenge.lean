module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

/-! Erdős 607. For n ≥ 1, the number of distinct sets of line sizes attainable by n points in the real plane is strictly less than exp(2√(An)), where A = π²/12 + (log 2)²/2. A line size counts points on a line containing at least two points. Each size is counted once, regardless of how many lines have that size. -/

open Finset Real

namespace Profile607

noncomputable section
open scoped Classical

/-- Count the distinct sets of line sizes on n real points. The two alternatives
are the vertical lines and graphs of affine functions. -/
theorem erdos_607_strict (n : ℕ) (hn : 0 < n) :
    let sizes := fun P : Finset (ℝ × ℝ) =>
      (Ico 1 (P.card+1)).filter fun k => 2 ≤ k ∧
        ((∃ a : ℝ, (P.filter fun p => p.1 = a).card = k) ∨
         (∃ a b : ℝ, (P.filter fun p => p.2 = a*p.1 + b).card = k))
    let sets := (Ico 1 (n+1)).powerset.filter fun s =>
      ∃ P : Finset (ℝ × ℝ), P.card = n ∧ sizes P = s
    (sets.card : ℝ) < exp (2*√((π^2/12 + (log 2)^2/2)*(n:ℝ))) := by
  sorry

end
end Profile607
