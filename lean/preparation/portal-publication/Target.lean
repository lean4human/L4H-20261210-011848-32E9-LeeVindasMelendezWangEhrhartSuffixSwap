import Mathlib

open Finset Polynomial

/-- The letters following the initial epsilon in a generalized snake word. -/
inductive EhrhartSuffixSwap.Letter
  | L | R
  deriving DecidableEq

def EhrhartSuffixSwap.Letter.flip : EhrhartSuffixSwap.Letter → EhrhartSuffixSwap.Letter
  | .L => .R
  | .R => .L

/-- Position 1 is occupied by epsilon. The first L or R has position 2. -/
def EhrhartSuffixSwap.swap (w : List EhrhartSuffixSwap.Letter) (i : ℕ) :
    List EhrhartSuffixSwap.Letter :=
  w.take (i - 2) ++ (w.drop (i - 2)).map EhrhartSuffixSwap.Letter.flip

/-- At each step the new covers are recorded with the smaller element first. -/
def EhrhartSuffixSwap.addedCovers :
    ℕ → Option EhrhartSuffixSwap.Letter → List EhrhartSuffixSwap.Letter → List (ℕ × ℕ)
  | _, _, [] => []
  | n, previous, a :: rest =>
    let upper := if previous = none then
        if a = .L then 2 * n - 1 else 2 * n
      else if previous = some a then 2 * n else 2 * n - 1
    [(2 * n + 3, 2 * n + 1), (2 * n + 3, 2 * n + 2), (2 * n + 2, upper)] ++
      EhrhartSuffixSwap.addedCovers (n + 1) (some a) rest

def EhrhartSuffixSwap.coverLabels (w : List EhrhartSuffixSwap.Letter) : List (ℕ × ℕ) :=
  [(1, 0), (2, 0), (3, 1), (3, 2)] ++ EhrhartSuffixSwap.addedCovers 1 none w

/-- A lattice point using exactly j coordinate values is an order-preserving
surjection to j ranks together with a choice of j values from 0 through t.
This gives the Ehrhart polynomial in the binomial basis. -/
noncomputable def EhrhartSuffixSwap.polynomialFromCovers (n : ℕ) (labels : List (ℕ × ℕ)) :
    ℚ[X] :=
  let d := 2 * n + 3 + 1
  let edges : List (Fin d × Fin d) :=
    labels.map fun (a, b) => (Fin.ofNat _ a, Fin.ofNat _ b)
  ∑ j : Fin (d + 1),
    C ((Nat.card {f : Fin d → Fin j //
        (∀ e ∈ edges, f e.1 ≤ f e.2) ∧ Function.Surjective f} : ℚ) /
        (j.val.factorial : ℚ)) *
      (descPochhammer ℚ j).comp (X + C 1)

noncomputable def EhrhartSuffixSwap.polynomial (w : List EhrhartSuffixSwap.Letter) : ℚ[X] :=
  EhrhartSuffixSwap.polynomialFromCovers w.length (EhrhartSuffixSwap.coverLabels w)

/-- Lee, Vindas-Meléndez and Wang, Conjecture 5.3, with all word positions allowed. -/
def wishpool_target_prop : Prop :=
  ∀ (w : List EhrhartSuffixSwap.Letter) (i k : ℕ), 1 ≤ i → i ≤ w.length + 1 → 0 < k →
    (EhrhartSuffixSwap.polynomial (EhrhartSuffixSwap.swap w i)).coeff k ≤
      (EhrhartSuffixSwap.polynomial w).coeff k
