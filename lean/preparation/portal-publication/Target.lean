import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.PowerSeries.PiTopology

open Finset PowerSeries
open scoped BigOperators Topology PowerSeries.WithPiTopology

noncomputable def L4HSchmidtSignSmoothing.factor (i : ℕ) : PowerSeries ℤ :=
  1 + X ^ (i + 1)

noncomputable def L4HSchmidtSignSmoothing.inverseFactor (i : ℕ) : PowerSeries ℤ :=
  ∑' k : ℕ, (-(X : PowerSeries ℤ) ^ (i + 1)) ^ k

/-- The two integer Euler-product kernels of Definition 1.96. -/
noncomputable def L4HSchmidtSignSmoothing.p1 (n : ℕ) : ℤ :=
  coeff n (∏' i : ℕ, L4HSchmidtSignSmoothing.factor i)

noncomputable def L4HSchmidtSignSmoothing.p2 (n : ℕ) : ℤ :=
  coeff n (∏' i : ℕ, L4HSchmidtSignSmoothing.inverseFactor i)

/-- The two transforms of Definition 1.97, with the exterior parity factor on the second. -/
noncomputable def L4HSchmidtSignSmoothing.s1 (g : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, g j * (L4HSchmidtSignSmoothing.p1 (n - j) : ℝ)

noncomputable def L4HSchmidtSignSmoothing.s2 (g : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ∑ j ∈ Finset.Icc 1 n, g j * (L4HSchmidtSignSmoothing.p2 (n - j) : ℝ)

noncomputable def L4HSchmidtSignSmoothing.sign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- The positive cutoffs at which the property in Definition 1.98 fails. -/
def L4HSchmidtSignSmoothing.badCutoffs (S : ℕ → ℝ) : Set ℕ :=
  {N | 1 ≤ N ∧ ¬ ∃ c : ℤ, ∀ n ≥ N, L4HSchmidtSignSmoothing.sign (S n) = c}

/-- A clause of Conjecture 1.99. The printed value at M applies when the failed-cutoff
set has a maximum. The eventual-sign assertion also applies when that set is empty. -/
def L4HSchmidtSignSmoothing.Clause (f : ArithmeticFunction ℝ) (S : ℕ → ℝ)
    (k : ℤ) : Prop :=
  BddAbove (L4HSchmidtSignSmoothing.badCutoffs S) ∧
    (∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, L4HSchmidtSignSmoothing.sign (S n) = k) ∧
    (∀ M : ℕ, IsGreatest (L4HSchmidtSignSmoothing.badCutoffs S) M →
      L4HSchmidtSignSmoothing.sign (f M) = k)

def L4HSchmidtSignSmoothing.Nonconstant (f : ArithmeticFunction ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ f n ≠ f 1

def L4HSchmidtSignSmoothing.ConstantSign (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → L4HSchmidtSignSmoothing.sign (f n) = L4HSchmidtSignSmoothing.sign (f 1)

def L4HSchmidtSignSmoothing.MixedSign (f : ArithmeticFunction ℝ) : Prop :=
  (∃ n : ℕ, 1 ≤ n ∧ 0 < f n) ∧ (∃ n : ℕ, 1 ≤ n ∧ f n < 0)

/-- Conjecture 1.99, clauses (C.1) and (C.2). Multiplication here is Dirichlet convolution. -/
def L4HSchmidtSignSmoothing.ConstantSignClaims : Prop :=
  ∀ f g : ArithmeticFunction ℝ,
    L4HSchmidtSignSmoothing.Nonconstant f → f * g = 1 → g * f = 1 →
    L4HSchmidtSignSmoothing.ConstantSign f →
    L4HSchmidtSignSmoothing.Clause f (L4HSchmidtSignSmoothing.s1 g)
      (-L4HSchmidtSignSmoothing.sign (f 1)) ∧
    L4HSchmidtSignSmoothing.Clause f (L4HSchmidtSignSmoothing.s2 g)
      (L4HSchmidtSignSmoothing.sign (f 1))

/-- Conjecture 1.99, clauses (C.3) and (C.4). -/
def L4HSchmidtSignSmoothing.MixedSignClaims : Prop :=
  ∀ f g : ArithmeticFunction ℝ,
    L4HSchmidtSignSmoothing.Nonconstant f → f * g = 1 → g * f = 1 →
    L4HSchmidtSignSmoothing.MixedSign f →
    L4HSchmidtSignSmoothing.Clause f (L4HSchmidtSignSmoothing.s1 g)
      (L4HSchmidtSignSmoothing.sign (f 1)) ∧
    L4HSchmidtSignSmoothing.Clause f (L4HSchmidtSignSmoothing.s2 g)
      (-L4HSchmidtSignSmoothing.sign (f 1))

/-- Schmidt, arXiv:2209.12287v1, Appendix A.1, Conjecture 1.99. -/
def wishpool_target_prop : Prop :=
  L4HSchmidtSignSmoothing.ConstantSignClaims ∧ L4HSchmidtSignSmoothing.MixedSignClaims
