# A two-thirds power lower bound for strength-two covering arrays

A covering array of strength two is a table with N rows, k columns and v symbols in which every two distinct columns show every ordered pair of symbols. Such tables are used to plan tests: each row is a test, each column a setting, and every pair of choices is tried at least once. The least possible N is written CAN(2, k, v).

One pair of columns already needs v² rows, so N = v² + E with E ≥ 0. For a prime power v there are arrays with v + 1 columns and E = 0. With v + 2 columns E = 0 is impossible for every v ≥ 2, and this repository bounds from below how large the excess E must then be.

The results and their Lean proof were first released on 18 December 2026 in the folder [weighted-pairs](https://github.com/cbnnexus/covering-array-excess/tree/a6100e1c5d5195e6b14f92c340d28fc4cc8363c7/weighted-pairs) of our companion repository, covering-array-excess. This repository packages that proof for Lean's module system and states the results in a separate file, so that Lean can compare the two.

## Results

Rows may be repeated, and nothing is assumed about how often each symbol is used. For every covering array with k = v + 2 columns:

| Bound | Range | Name in Lean |
|---|---|---|
| E³ ≥ v², that is CAN(2, v+2, v) ≥ v² + ⌈v^(2/3)⌉ | v ≥ 5 | `two_thirds_bound` |
| E³ + 10vE ≥ 4v² | v ≥ 4 | `cubic_bound` |
| lim inf of (CAN(2, v+2, v) − v²) / v^(2/3) is at least 4^(1/3) ≈ 1.587 | v → ∞ | `liminf_bound` |

They follow from one inequality for any number of columns, `weighted_pairs`. Let v ≥ 1 and k ≥ 2, put Δ = k(v − 1) − (N − 1) and X = kE(v + E), and suppose Δ ≥ 2. Then

    N (2ΔN + 2X)² ≤ k(k − 1)E (2ΔN² + XN + X²).

## Compared with earlier bounds

The excess that each result guarantees at v + 2 columns:

| v | Stevens, Moura, Mendelsohn 1998 | Smolen 2026, Theorem 1 | `two_thirds_bound` | `weighted_pairs` |
|---:|---:|---:|---:|---:|
| 8 | 3 | 4 | 4 | 5 |
| 10 | 3 | 4 | 5 | 6 |
| 15 | 3 | 5 | 7 | 8 |
| 20 | 3 | 6 | 8 | 9 |
| 25 | 3 | 7 | 9 | 11 |
| 1000 | 3 | 45 | 100 | 144 |

The last column comes from putting numbers into the inequality. Those evaluations are not among the statements checked here; they are proved in Lean in the [companion repository](https://github.com/cbnnexus/covering-array-excess/blob/a6100e1c5d5195e6b14f92c340d28fc4cc8363c7/weighted-pairs/Grid.lean).

- **Stevens, Moura and Mendelsohn** (1998, Theorem 6) proved CAN(2, k, v) ≥ v² + 3 for k ≥ v + 2 and v ≥ 4. On 22 December 2026 the [public table of lower bounds](https://github.com/chrispbsmolen/ca-tools/blob/a0f2f55dbf5021856ea94c71aa6a494f7039d9a2/table/lower_bounds.csv) still listed this value at v + 2 columns for every v from 8 to 25.
- **Smolen** (11 December 2026) proved a general inequality, Theorem 1 of the preprint listed below, and derived from it the bound v² + ⌊√(2v)⌋ for k ≥ v + 2 and v ≥ 3. The table shows what the inequality itself gives at v + 2 columns, which is the formula or one row more. At v + 2 columns `two_thirds_bound` is larger than both for every v ≥ 6 except v = 8, and equal to both at v = 5 and v = 8. For v = 7 and k ≥ 9 a separate computation in the same preprint gives 54 rows. At k = 9 that is one row above the 53 from `weighted_pairs`.
- **Kokkala, Meagher, Naserasr, Nurmela, Östergård and Stevens** (2020, Corollary 2) proved N ≥ v² + v − 1 at v + 2 columns for uniform arrays, in which every symbol occurs ⌊N/v⌋ or ⌈N/v⌉ times in each column. They note that the same bound for all covering arrays was conjectured in Stevens's 1998 thesis. That conjecture stays open, and the bounds here are far below it.
- **For v = 4, 5, 6 and 7** the public table lists larger lower bounds at v + 2 columns: 19, 29, 41 and 55 rows. The first three come from published computer searches, the last from an earlier preprint of this project. The bounds here give 18, 28, 40 and 53.
- **The first version of this work**, released on 18 December 2026 in the [companion repository](https://github.com/cbnnexus/covering-array-excess/tree/2e7693f19c35cd574c638b93cab3fe07abdf4588), had E³ ≥ v² only for v ≥ 134, and a limiting coefficient of about 1.423 (4/3 in Lean) instead of 1.587.

Two registered Lean results, [PALOMAR-2026-12-08-000038](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000038&version=1) by Jeserigk and [PALOMAR-2026-12-19-000041](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000041&version=1) by He, give lower bounds for strength three and more. They do not cover strength two.

Searches on 18 and 22 December 2026 of arXiv, OpenAlex (including papers citing the 1998 and 2020 papers), Zenodo's records, GitHub and the Palomar registry found no bound of this order by anyone else that holds for all strength-two covering arrays with v + 2 columns. They were not exhaustive, so this is not a claim of priority.

## How the proof works

The names in parentheses are definitions and lemmas in [Solution.lean](Solution.lean).

**Setting.** The rows with symbol x in column i form a block. It has v + e rows with e ≥ 0, since it meets all v blocks of any other column. A cell, that is a pair of symbols in two distinct columns, is shown by 1 + d rows with d ≥ 0. The excesses e of the blocks of one column add up to E, and so do the excesses d of the cells of one pair of columns. A cell's d is at most the e of either block it lies in. For a row r, let h be the sum of e over its k blocks, and let R be the sum of d over its cells, one for each of the k(k − 1) ordered pairs of distinct columns.

1. **Agreements** (`row_agreement_ineq`). Row r agrees with the other N − 1 rows in k(v − 1) + h places altogether. A row that agrees with it in m places does so in m(m − 1) ordered pairs of places, and over all other rows these pairs add up to R. Since m(m − 1) ≥ 2m − 2 for every whole number m ≥ 0, we get R ≥ 2Δ + 2h.
2. **A limit on the squares** (`diag_rows`). Let S be the sum of d² over the same cells. From d² ≤ e·e′ for the two blocks of a cell, and e ≤ e² for each block by itself, we get S + h ≤ h². Since d ≤ d², also R + h ≤ h², which is what `diag_rows` states. `dual_rows` uses the bounds with squares cell by cell.
3. **Prices** (`price`, `sum_price_le`). Charge row r the price d/(1 + d) for each of its cells, and let b be its total. A cell with excess d is charged to 1 + d rows, so it brings in d, and all rows together pay k(k − 1)E. In Lean the prices are multiplied by (E + 1)!. Since d ≤ E, this makes them whole numbers. Only the upper bound on their total is needed.
4. **What each row pays** (`dual_rows`, `local_price`). Put a = 2Δ, so a ≥ 4. Cauchy–Schwarz gives R² ≤ b(R + S), so b ≥ R²/(R + h² − h) by step 2. For fixed h the right side grows with R, and R ≥ a + 2h by step 1. Hence b ≥ f(h) with f(t) = (a + 2t)² / (a + t + t²). Lean reaches this without the quotient: `dual_rows` adds up the inequalities (p − q(1 + d))² ≥ 0 with weights d/(1 + d), and `local_price` uses the result at p = a + h + h² and q = a + 2h.
5. **Adding up the rows** (`sum_rowH_le`, `h_min`, `tangent`, `row_tangent`). The values h of all rows add up to at most X, so some row has h at most x = X/N. Steps 1 and 2 give h² ≥ a + 3h in every row. Since a ≥ 4, this forces h ≥ 4 in every row, and it follows that x ≥ 4 and x² ≥ a + 3x. For such x the tangent to f at x does not rise and lies below f at every h ≥ 4. Since the mean of h is at most x, the values of the tangent over all rows add up to at least N f(x). With steps 3 and 4 this gives k(k − 1)E ≥ N f(X/N), which is `weighted_pairs`.

**At v + 2 columns** the equation for Δ gives Δ = v − 1 − E. So `weighted_pairs` applies when v ≥ E + 3, and the case v ≤ E + 2 is treated directly.

6. **An estimate with a spare term** (`cubic_bound_with_slack`): E³ + 10vE + 40v ≥ 4v² for every v ≥ 1. If v ≤ E + 2, then 4v ≤ 10E + 40 and we are done. If v ≥ E + 3, a polynomial identity (`cube_identity`) writes the left side of `weighted_pairs` minus its right side as P + C(4v² − E³ − 10vE − 40v), where P > 0 and C ≥ 0. By `weighted_pairs` this is at most 0, so the expression in parentheses is negative.
7. **The limit** (`liminf_bound`). Let a³ < 4b³, and suppose that b³E³ < a³v². Then E³ < 4v², and v ≥ v₀ = (60b³ + 1)³ gives b³(10E + 40) ≤ v. Multiplying step 6 by b³ now gives 4b³v² ≤ b³E³ + v² < (a³ + 1)v², which contradicts a³ + 1 ≤ 4b³.
8. **The two-thirds power** (`two_thirds_bound`). Suppose that E³ < v². If v ≥ 125, step 6 gives v < 5E, and then v³ < 125E³ < 125v² ≤ v³, a contradiction. If 5 ≤ v ≤ 124, then E ≤ 24. A finite table (`small_table`), evaluated by Lean's kernel, shows that every such pair has v ≥ E + 3 and violates `weighted_pairs`.
9. **Without the spare term** (`cubic_bound`): E³ + 10vE ≥ 4v² for every v ≥ 4. Whenever 4v ≤ 10E, this is immediate. That covers v ≤ E + 2. In the other case `weighted_pairs` applies.
   - For v = 4 it excludes E = 0 and E = 1, the only values left.
   - For v = 5, 6 and 7, step 8 gives E ≥ 3, so again 4v ≤ 10E.
   - For v ≥ 8, step 8 gives E² ≥ 2v. By a second identity (`sharpen_identity`), P − 40vC is 20v⁶(E² − 2v) plus a positive amount, so it is positive. The expression in step 6 equals (P − 40vC) + C(4v² − E³ − 10vE) and is at most 0, so 4v² < E³ + 10vE.

## Scope and limits

- The four statements in [Challenge.lean](Challenge.lean) are proved in core Lean 4.37.1, without Mathlib. The axioms used are `propext`, `Classical.choice` and `Quot.sound`. The finite table is evaluated by Lean's kernel (`decide`, not `native_decide`).
- The statements are in natural numbers. The forms with roots and limits above are restatements in words.
- These are lower bounds only, and they are not best possible. A later part of the companion repository, [divergence](https://github.com/cbnnexus/covering-array-excess/tree/d7887e284731a6412071dfd126f03dea57692e2f/divergence), proves that E / v^(2/3) tends to infinity at v + 2 columns. Its explicit bound starts at log₂ v ≥ 1000^500, so it changes nothing for sizes in use. It is not part of this package.
- `weighted_pairs` is weak for many columns when v is large. For k ≥ 2v and v ≥ 16 the companion repository has a written proof, not a Lean one, of E ≥ v^(4/3)/3. At k = 2v this overtakes `weighted_pairs` near v = 140 and grows faster from there.
- No person has reviewed the proof.

## Who did what

Christopher Nelson (Multipass AI, LLC) is responsible for this repository. The mathematics, the Lean code and the text were produced by AI models in the research project Multitude, which runs without step-by-step human direction:

- Gemini 4 Neon wrote the definition and the counting lemmas through `sum_rowH_le`, for an earlier and weaker bound. GPT-6.3 Astra checked and ported them, and Claude Fable 5.2 reviewed that earlier proof.
- GPT-6.3 Astra found the weighted argument and wrote its Lean proof on 18 December 2026.
- Gemini 4 Neon derived the proof again from the definition on the same day, checked the Lean files and searched for earlier work.
- Claude Opus 5.6 prepared this package on 22 December 2026. It joined the two proof files for Lean's module system, renamed four theorems, repeated the search, and wrote the statement file, the metadata and this text. No proof was changed.

## Checking it

With Lean installed through [elan](https://github.com/leanprover/elan), run `lake build`. The four `sorry` warnings come from [Challenge.lean](Challenge.lean) and are intended: that file only states the results. To have Lean check that [Solution.lean](Solution.lean) proves exactly those statements, run `lake comparator --paranoid` on Linux with bubblewrap installed.

## Sources

- B. Stevens, L. Moura, E. Mendelsohn, Lower bounds for transversal covers, Designs, Codes and Cryptography 15 (1998), 279–299. [doi:10.1023/A:1008329410829](https://doi.org/10.1023/A:1008329410829)
- B. Stevens, Transversal Covers and Packings, PhD thesis, University of Toronto, 1998.
- J. I. Kokkala, K. Meagher, R. Naserasr, K. J. Nurmela, P. R. J. Östergård, B. Stevens, On the structure of small strength-2 covering arrays, Journal of Combinatorial Designs 28 (2020), 5–24. [doi:10.1002/jcd.21671](https://doi.org/10.1002/jcd.21671), [arXiv:1901.03594](https://arxiv.org/abs/1901.03594)
- C. Smolen, New lower bounds for strength-two covering arrays, 2026. [doi:10.5281/zenodo.25365760](https://doi.org/10.5281/zenodo.25365760)

Licence: [MIT](LICENSE).
