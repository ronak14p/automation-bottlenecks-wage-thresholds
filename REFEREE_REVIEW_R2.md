Verdict: APPROVE
Blockers: 0

# Referee Report, Round 2: Diff Check and Sign-Off

Manuscript: *When Does Automation Lower Wages? Two Thresholds in a Compute Economy* (Paper I, "Superintelligence and the Global Economy"). Lean library: `AutomationBottlenecks` (namespace `AB`), Lean and Mathlib v4.33.1.

Scope: every R1 finding (P1-1, P2-1, P2-2, P2-3, M1–M8) was checked against the revised shipped files. All new or extended Lean declarations were read in full. Every release gate was re-run from a clean shell, with temporary outputs written to `/tmp` only. The only file this round adds to the package is this report.

---

## 1. R1 findings, item by item

| R1 item | R1 request | What the revision does | Status |
|---|---|---|---|
| **P1-1** | Export the general-M bound v₋ ≤ V ≤ v₊ (M = max(a,u)) and compose it on S, Y/C and W | `globalEnvelope` now carries `lo ≤ (a+x)^r⁻¹ ∧ (a+x)^r⁻¹ ≤ hi` in its conclusion. The new `finiteBounds` (Limits) states all six inequalities directly on `S a (y^(1-r)*b) r x`, `Y a (y^(1-r)*b) r x / x` and `W a (y^(1-r)*b) r l x`, with `u := y^(1-r)*b/x^r` and `m := max a u`. Its proof rewrites through `normalizedShare`, `wageScale` and `ratio`, then applies `globalEnvelope`. `envelope` (the u ≤ a case) is now a corollary via `max_eq_left`. Theorem 3 in the manuscript matches: u/(2M) ≤ s_L ≤ u/M, v₋ ≤ V ≤ v₊, and (B/L)(ζv₋)^q ≤ w ≤ (B/L)(ζv₊)^q, with ζ = εC ↔ `y*x` and q ↔ `1-r`. The §9 row for Result 3 lists `finiteBounds` | **Resolved** |
| **P2-1** | Compose the corridor end to end. Add witnesses for the balanced (η→m>0) and dominance (η→∞) branches | New in Dividend: `residual c x n = c n^(-x)`, `assigned`, `powerPath` (builds a `Path` from any `c n > 1`, `c → ∞`, r < 0, x > 0 through `actualPath`), and `powerCorridor` (composes `powerPath` + `powers` + `corridor`). New in Root: `stockGt`, `stockTop` (C_n = n+2), `corridorWitness` (σ = ½, p = ¾), `balancedWitness` (σ = ½, p = ½: share → ½, Y/C → ½, w → ∞), and `dominanceWitness` (σ = ½, p = ¼: share → 1, w → ∞). I checked each constant by hand. With r = −1 we get −r/(1−r) = ½ = 1−σ. Then η = C^{−½}·C^{½} = 1 gives share 1/(1+1) and V = 2^{−1}, and η = C^{−¼}·C^{½} = C^{¼} → ∞. Theorem 5 now restricts the corridor sentence to 0 < σ < 1, which matches the hypothesis `r < 0` of `powerCorridor` exactly. §9 lists all the new declarations and states the three witness exponents | **Resolved** |
| **P2-2** | Cite Baumol (1967) | Cited in the introduction (line 65) and before Theorem 2 (line 129). Reference entry: Baumol, William J. (1967), "Macroeconomics of Unbalanced Growth: The Anatomy of Urban Crisis," *The American Economic Review* 57(3), 415–426. Bibliographically correct (June 1967 issue) | **Resolved** |
| **P2-3** | The σ = 2 share rate should read C^{−1/2} | Now reads "The labor share decays as the reciprocal square root of compute, s_L ∼ (b/a)C^{−1/2} = (b/a)/√C", consistent with C^ρ s_L → b/a, ρ = ½ | **Resolved** |
| M1 | Confirm the deposit title | Title is identical in `manuscript.tex`, `Manuscript.pdf`, `README.md` and `zenodo-metadata.json`. The review brief again uses a different working title. That is an editorial choice for the depositor, not a defect in the package | Noted (consistent) |
| M2 | Complete the Acemoglu–Restrepo and Aghion–Jones–Jones references | AER 108(6), 1488–1542, doi 10.1257/aer.20160696. AJJ (2019): ch. 9, pp. 237–282, University of Chicago Press, with the NBER chapter record link. Both correct | Resolved |
| M3 | Symbol clash between `c` and the η-limit | Theorem 4 now uses η_∞ | Resolved |
| M4 | Add a remark on convergence rates | §8 adds w ∼ C^{−(p−1)/σ} for p > 1 (C^{−1/8} at σ = 2, p = 1.25, explaining w = 0.1). It also notes Cτ_min = 1 + O(w) | Resolved |
| M5 | State the wage-parameter coupling | §9 states that `W` equals the marginal product when the coefficient is b₀L^ρ (`laborMarginal`), with B = (A_L L)^ρ for `wage` | Resolved |
| M6 | Forced page breaks | All `\newpage` removed. The PDF is now 9 pages (was 11) | Resolved |
| M7 | Audit hardening | `audit.py` now counts `theorem` and `lemma`, and exits on `example`, `instance`, any other unsupported declaration keyword, or a forbidden token (now also `sorryAx`, `axioms`, `extern`). `build.log` now records per-file `lake env lean` elaboration in addition to the offline build | Resolved |
| M8 | Decide whether referee files ship, and regenerate checksums | `verify_independent.py`, `independent.log` and `REFEREE_REVIEW_R1.md` ship, are described in the README, and are covered by `SHA256SUMS.txt` (25 entries) | Resolved |

No regressions: all 67 R1 theorem names are still present (67 + 8 new = 75), and `envelope` keeps the form R1 described (bounds with M = a under `hg : u ≤ a`). All Theorem 1–8 rows of the R1 audit table still hold.

---

## 2. New and extended Lean declarations (read in full)

| Declaration | File | Statement checked | Non-vacuity | Axioms |
|---|---|---|---|---|
| `globalEnvelope` (extended) | Limits | Share bounds, the general-M bound on V for either sign of r⁻¹ (via `rpow_le_rpow` / `rpow_le_rpow_of_nonpos`), and the wage sandwich | Hypotheses are positivity and r < 1 only | standard 3 |
| `finiteBounds` (new) | Limits | Theorem 3 verbatim on S, Y/C, W | Same | standard 3 |
| `envelope` (re-proved) | Limits | Unchanged statement. Now a corollary of `finiteBounds` | Same | standard 3 |
| `powerPath` (new) | Dividend | A `Path` from ε = c^{−x}, c > 1, r < 0 | Used by all three witnesses | standard 3 |
| `powerCorridor` (new) | Dividend | 0 < σ < 1, 1−σ < p < 1 ⇒ s_L → 0, w → ∞ | `corridorWitness` | standard 3 |
| `stockGt`, `stockTop` (new) | Root | n+2 > 1 and n+2 → ∞ | trivially concrete | standard 3 |
| `corridorWitness` | Root | s_L → 0, w → ∞ at σ = ½, p = ¾ | concrete | standard 3 |
| `balancedWitness` | Root | s_L → ½, Y/C → ½, w → ∞ at σ = ½, p = ½ (instantiates `balanced` and `balancedWage` with m = 1 > 0) | concrete | standard 3 |
| `dominanceWitness` | Root | s_L → 1, w → ∞ at σ = ½, p = ¼ (instantiates `dominance`) | concrete | standard 3 |

Theorem count: 67 (R1) + `finiteBounds`, `powerPath`, `powerCorridor`, `stockGt`, `stockTop`, `corridorWitness`, `balancedWitness`, `dominanceWitness` = **75**.

---

## 3. Release gates re-run (clean shell, temporary outputs to `/tmp`)

| Gate | Result |
|---|---|
| `source env.sh && nice -n 15 lake build --offline` | exit 0. "Build completed successfully (2273 jobs)". 0 errors, 0 warnings |
| Fresh `lake env lean <file>` on all 7 `.lean` files | rc = 0 and empty output for every file (Core, Dividend, Growth, Impact, Limits, Phase, root) |
| Forbidden-token scan (`sorry admit axiom native_decide unsafe implemented_by partial opaque @[extern] set_option`) | no matches in any file. No `lemma`, `example` or `instance` declarations |
| Axiom audit (my own `#print axioms` over all 75 theorem names) | 75/75 report exactly `[propext, Classical.choice, Quot.sound]`. Output is identical (sorted) to `lean_check.log` |
| `audit.py` (copy redirected to write `/tmp/r2_lean_check.log`) | "75 proofs passed". Its log is byte-identical to the shipped `lean_check.log` |
| `python3 verify_primary.py` → `/tmp` | exit 0, `PASS 3376`. Output identical to the shipped `primary.log`, and `numbers.tex` reproduces exactly |
| `python3 verify_independent.py` → `/tmp` | exit 0. 2606 checks passed, 0 failed. "ALL INDEPENDENT CHECKS PASSED" |
| `pdftotext Manuscript.pdf -` | 9 pages. Zero `??`. Zero undefined references or citations |
| Fresh `tectonic` build of `manuscript.tex` in `/tmp` | exit 0. No LaTeX warnings (only host fontconfig notices). Extracted text is identical to the shipped PDF |
| Leak scan (PDF text and source tree, excluding `.lake/`) | none found. Patterns: `D-NNNN`, `C-NNNN`, `/home/ronak_…`, Tailscale `100.x` IPs, `boxsmall`, `omarchy`, AI model and vendor names. "Avon Labs" appears only as the author affiliation |
| `sha256sum -c SHA256SUMS.txt` | 25/25 OK, before and after all gate runs. No shipped file was modified |

---

## 4. Remarks for the depositor (not conditions for release)

* This report, `REFEREE_REVIEW_R2.md`, is not in `SHA256SUMS.txt`, because this round was told to leave the checksum file untouched. If it ships, regenerate the checksums with the command in the README.
* The shipped `build.log` shows a cached Lake build plus per-file elaboration. The per-file pass is the evidence for zero warnings, and I reproduced it independently above.
* Title (M1): confirm the intended deposit title. The shipped artifacts agree with one another.

## 5. Sign-off

All R1 findings are resolved, the mathematics is unchanged and correct, the Lean development is complete for the claims mapped in §9 with standard axioms only, and every release gate passes. The package is approved for release.
