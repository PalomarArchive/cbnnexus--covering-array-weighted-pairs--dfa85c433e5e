module
/-!
# Lower bounds for strength-two covering arrays with v + 2 columns

A strength-two covering array is a table in which every two distinct columns show every ordered pair
of symbols. One pair of columns already needs `v²` rows for `v` symbols, so the number of rows is
`N = v² + E` with an excess `E ≥ 0`. The statements below bound `E` from below. They hold for every
covering array: rows may be repeated, and symbols may occur unequally often.

* `weighted_pairs` is an inequality between `N`, `k` and `v` for any number `k ≥ 2` of columns. It needs
  the condition `Δ ≥ 2` explained there.
* `cubic_bound` and `two_thirds_bound` give explicit bounds for `k = v + 2` columns.
* `liminf_bound` gives the resulting bound on the growth of `E`, again for `k = v + 2`.

Everything is stated in natural numbers. Where a subtraction occurs, the statement also provides the
inequality that makes it an ordinary subtraction.
-/
@[expose] public section
namespace CoveringArrayLowerBound

/-- `IsCoveringArray N k v A` says that the table `A`, with `N` rows, `k` columns and entries among
`v` symbols, is a covering array of strength two: for any two distinct columns `i` and `j` and any two
symbols `x` and `y` (equal or not), some row has `x` in column `i` and `y` in column `j`. Nothing else
is required; rows may be repeated and symbols may occur unequally often. The least `N` for which such
a table exists is usually written `CAN(2, k, v)`. -/
def IsCoveringArray (N k v : Nat) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ (i j : Fin k), i ≠ j → ∀ (x y : Fin v), ∃ (r : Fin N), A r i = x ∧ A r j = y

/-- **The general inequality.** Take a covering array with `N = v² + E` rows, `k ≥ 2` columns and
`v ≥ 1` symbols, and put `Δ = k(v - 1) - (N - 1)` and `X = kE(v + E)`. If `Δ ≥ 2`, then

`N (2ΔN + 2X)² ≤ k(k - 1)E (2ΔN² + XN + X²)`.

Every row agrees with the other `N - 1` rows in at least `k(v - 1)` places altogether, and `Δ` is the
amount by which `k(v - 1)` exceeds `N - 1`. It is given here by an equation, and `N`, `v` and `k` are
positive, so no subtraction is cut off at zero. -/
theorem weighted_pairs {N k v : Nat} (A : Fin N → Fin k → Fin v)
    (hCA : IsCoveringArray N k v A) (hk : 2 ≤ k) (hv : 1 ≤ v)
    {E Δ : Nat} (hN : N = v*v+E)
    (hΔ : Δ+(N-1)=k*(v-1)) (hpos : 2 ≤ Δ) :
    N*(2*Δ*N+2*(k*E*(v+E)))*(2*Δ*N+2*(k*E*(v+E))) ≤
    k*(k-1)*E*(2*Δ*N*N+k*E*(v+E)*N+k*E*(v+E)*(k*E*(v+E))) := by sorry

/-- **The cubic bound for `v + 2` columns.** For every `v ≥ 4`, the excess `E = N - v²` of a covering
array with `v + 2` columns satisfies `E³ + 10vE ≥ 4v²`. The first part, `v² ≤ N`, makes the
subtraction an ordinary one. -/
theorem cubic_bound {N v : Nat} {A : Fin N → Fin (v+2) → Fin v}
    (hCA : IsCoveringArray N (v+2) v A) (hv : 4 ≤ v) :
    v*v ≤ N ∧ 4*v^2 ≤ (N-v*v)^3 + 10*v*(N-v*v) := by sorry

/-- **The simplest explicit bound.** For every `v ≥ 5`, the excess of a covering array with `v + 2`
columns satisfies `E³ ≥ v²`. As `E` is a whole number, this says `N ≥ v² + ⌈v^(2/3)⌉`, that is
`CAN(2, v + 2, v) ≥ v² + ⌈v^(2/3)⌉`. -/
theorem two_thirds_bound {N v : Nat} {A : Fin N → Fin (v+2) → Fin v}
    (hCA : IsCoveringArray N (v+2) v A) (hv : 5 ≤ v) :
    v*v ≤ N ∧ v*v ≤ (N-v*v)^3 := by sorry

/-- **The limiting coefficient.** Let `a` and `b` be natural numbers with `b > 0` and `a³ < 4b³`, that
is `(a/b)³ < 4`. For all sufficiently large `v`, every covering array with `v + 2` columns satisfies
`E ≥ (a/b) v^(2/3)`, written here as `a³v² ≤ b³E³`. Since every nonnegative rational number below
`4^(1/3)` is allowed, this says that the limit inferior of `(CAN(2, v + 2, v) - v²) / v^(2/3)` is at
least `4^(1/3)`. -/
theorem liminf_bound (a b : Nat) (hb : 0 < b) (hab : a^3 < 4*b^3) :
    ∃ v0 : Nat, ∀ v N : Nat, v0 ≤ v → ∀ A : Fin N → Fin (v+2) → Fin v,
      IsCoveringArray N (v+2) v A → v*v ≤ N ∧ a^3*v^2 ≤ b^3*(N-v*v)^3 := by sorry

end CoveringArrayLowerBound
