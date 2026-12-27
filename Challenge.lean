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

/-- Constant in the exponential upper bound. -/
noncomputable def A : ℝ := π^2/12+(log 2)^2/2

/-- A vertical line x = a or a nonvertical line y = a*x + b. -/
inductive Line where
  | vert (a : ℝ)
  | graph (a b : ℝ)

/-- A point in the real affine plane. -/
abbrev Point := ℝ × ℝ
/-- Incidence with a vertical line or the graph of an affine function. -/
def onLine (p : Point) : Line → Prop
  | .vert a => p.1 = a
  | .graph a b => p.2 = a*p.1 + b

noncomputable section
open scoped Classical
/-- Points of P on the line L. -/
def trace (P : Finset Point) (L : Line) := P.filter (fun p => onLine p L)

/-- All distinct sizes of lines through at least two points of P. -/
def spectrum (P : Finset Point) : Finset ℕ :=
  (Ico 1 (P.card+1)).filter fun k => 2 ≤ k ∧ ∃ L, (trace P L).card = k

/-- The family of all realizable multiplicity sets on n points. -/
def profiles (n : ℕ) : Finset (Finset ℕ) :=
  (Ico 1 (n+1)).powerset.filter (fun s => ∃ P : Finset Point, P.card = n ∧ spectrum P = s)

theorem erdos_607_strict (n : ℕ) (hn : 0 < n) :
    ((profiles n).card : ℝ) < exp (2*√(A*(n:ℝ))) := by
  sorry

end
end Profile607
