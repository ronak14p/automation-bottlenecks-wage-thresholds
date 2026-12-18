# Referee Report, Round 1: Mathematics and Lean 4.33.1 Audit

**Verdict: REQUEST_CHANGES**
**Blockers: 4** (P0 = 0, P1 = 1, P2 = 3)

Manuscript reviewed: *When Does Automation Lower Wages? Two Thresholds in a Compute Economy* (Paper I, "Superintelligence and the Global Economy"). Lean library: `AutomationBottlenecks` (namespace `AB`). The review brief gives a different working title ("Task-Automation Phase Transitions, Baumol Bottlenecks, and Wage-Collapse Thresholds…"). The shipped `manuscript.tex`, `Manuscript.pdf`, `README.md` and `zenodo-metadata.json` all agree with each other on the title above (see Minor note M1).

---

## 1. Executive summary

This is a careful, compact paper. Every theorem, formula, sign rule, phase boundary, constant and numerical entry I re-derived is **mathematically correct**. The Lean development builds offline with 0 errors and 0 warnings. It contains no forbidden tokens. Each of its 67 theorems depends only on `[propext, Classical.choice, Quot.sound]`, which I checked myself and which matches `lean_check.log` exactly. My from-scratch Python verifier reproduces `numbers.tex` digit for digit and passes 2606 checks with 0 failures. It computes factor prices as derivatives of the primitive integral-mean technology and never uses the paper's closed forms.

I nonetheless request changes, for statement fidelity and packaging rather than correctness:

* **P1-1.** One displayed conclusion of Theorem 3 is not the conclusion of any Lean theorem: the general-case bound v₋ ≤ V ≤ v₊ with M = max(a,u). `globalEnvelope` proves it internally but does not export it. The abstract says the main results are machine-checked, and Section 9 maps Result 3 to these declarations, so this is a claim-fidelity gap. The fix is easy, and I compiled the missing lemma myself (§4).
* **P2-1.** The power-path corridor clause of Theorem 5 is never composed end to end in Lean. The share-interior (η→m>0) and dominance (η→∞) branches of Theorem 4 have no Lean non-vacuity witness. Their hypotheses are satisfiable: I composed a corridor witness that checks with standard axioms only.
* **P2-2.** Theorem 2 is titled "the Baumol ceiling", but Baumol is not cited.
* **P2-3.** The prose after Theorem 2 says the σ = 2 labor share "decays as its reciprocal". That can be read as C⁻¹; the correct rate is C^{-1/2}.

---

## 2. Lean and build audit

| Check | Result |
|---|---|
| `source env.sh && nice -n 15 lake build --offline` | exit 0, "Build completed successfully (2273 jobs)" |
| Warnings / errors | 0 / 0. Each of the 7 `.lean` files was recompiled with `lake env lean <file>` to force fresh elaboration: no output at all, rc = 0 for every file |
| Toolchain | `leanprover/lean4:v4.33.1`. Mathlib `v4.33.1` (rev `0df444a3…`) |
| Forbidden tokens (`sorry admit axiom native_decide unsafe implemented_by partial opaque @[extern] set_option`) | none in any of the 7 files. Also none of `lemma`, `example`, `instance` |
| Theorem inventory | 67 `theorem` declarations (my own enumeration). The set equals the 67 names in `lean_check.log` |
| `#print axioms` (independent run) | 67/67 report exactly `[propext, Classical.choice, Quot.sound]`. Output is byte-identical (after sort) to `lean_check.log` |
| `lakefile.toml` | `name = "automation_bottlenecks"`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true` |
| `lake-manifest.json` | `"name": "automation_bottlenecks"`. Mathlib pinned at `inputRev v4.33.1`. No template remnants |
| Root module witnesses | `halfTrap`, `twoBoom`, `halfImpact`, `realPath`, `examples`, `criticalExamples`: each instantiates the corresponding general theorem at concrete parameters |

**Non-vacuity, my own scratch file (not shipped).** It imports `AutomationBottlenecks` and adds:
* `corridorWitness`. σ = 1/2, ε_n = (n+2)^{-3/4}, C_n = n+2 (p = 3/4 ∈ (1/2, 1)). Composes `actualPath` + `powers` + `corridor` to give s_L → 0 and w → ∞. Axioms: standard three.
* `generalV`. min(M^{1/r}, (2M)^{1/r}) ≤ (a+u)^{1/r} ≤ max(…) with M = max(a,u). Axioms: standard three.
* `alwaysFalls` instantiated at (r, t, z) = (1/2, 3/4, 1).

---

## 3. Theorem-by-theorem mathematical and statement-fidelity audit

Notation follows the paper: ρ = 1 − 1/σ, q = 1/σ, a = θ^q A_C^ρ, B = H^ρ, b = ε^q B, η = εC^{1−σ}, ζ = εC, u = Bη^q. Lean's `eta r e x = e·x^{−r/(1−r)}`. I checked −r/(1−r) = 1 − σ.

| # | Manuscript claim | Independent derivation | Lean statement(s) | Fidelity |
|---|---|---|---|---|
| 1 | CRS. w = A_L(εY/H)^q, R = A_C(θY/X)^q, s_L = b/(aC^ρ+b), wL + RC = Y. Y and w ↑ in C. s_L ↓ (ρ>0), ↑ (ρ<0) | Verified symbolically from the primitive θx_C^ρ + εx_L^ρ and by finite differences at 42 random points over σ ∈ {¼, ½, 0.8, 1, 1.5, 2, 5} | `scale`, `marginal`, `laborMarginal`, `accounts`, `rising`, `wageRises`, `shareOrder` | ✔. The A_L(εY/H)^q form is a disclosed unit change. W is the labor MP when b = b₀l^r (`laborMarginal`) |
| 2 | ρ>0: C^ρ s_L → b/a, w/C^q → (b/L)(a^{1/ρ})^q, s_L → 0, w → ∞. ρ<0: Y < Y_max = b^{1/ρ} = ε^{−1/(1−σ)}H, s_L → 1, w → Y_max/L | Verified at C = 10⁶⁰ and 10⁸⁰ (rel. err. < 1e-12). The σ = 2 elasticities are exactly +½ (wage) and −½ (share) | `fixedBoom`, `ceiling`, `trapLimits`, `coefficient` | ✔ (see P2-3 on the prose) |
| 3 | u/(2M) ≤ s_L ≤ u/M, v₋ ≤ V ≤ v₊, wage sandwich, M = max(a,u) | Verified at 400 random interior allocations (σ from 0.2 to 8, ε down to 1e-9, C from 1e-3 to 1e12) | `envelope` (needs u ≤ a), `globalEnvelope` (abstract scalars: exports share and wage bounds only), `normalizedShare`, `scaling`, `ratio`, `wageScale` | ✘ partial. The general-M V bound is **not exported** (P1-1) |
| 4 | s_L → 0 ⇔ η → 0, and then V → A_C. η → c ∈ (0,∞): s_L → Bc^q/(a₀+Bc^q), V → (a₀+Bc^q)^{1/ρ}, w → ∞. Complements with η → ∞: s_L → 1, w → ∞. Substitutes: η → 0 automatically | Checked: converse η = [a s_L/(B(1−s_L))]^{1/q}. Row p = 1−σ matches the limits to 30 digits at C = 10⁴⁰⁰ | `exactBreach`, `breach`, `balanced`, `balancedWage`, `dominance`, `abundant`, `substitute`, `actualPath`, `interior` | ✔ statements. No Lean witness for the balanced/dominance hypotheses (P2-1) |
| 5 | Given s_L → 0: w → 0 ⇔ ζ → 0, and ζ → ∞ ⇒ w → ∞. ζ → m ⇒ s_L → 0 and w → A_L(A_C m/(A_L L))^{1/σ}. Corridor 1−σ < p < 1 of width σ | Constant w*(m) checked symbolically. Corridor midpoint, p = 1 and p > 1 rows checked at C = 10²⁰⁰ and 10⁴⁰⁰ | `exactCollapse`, `finiteZeta`, `stabilization`, `corridor`, `wageConstant`, `gap`, `powers` | ✔ statements. The corridor is not composed end to end (P2-1) |
| Table (§4) | five power-path rows | All five rows reproduced numerically for σ ∈ {¼, ½, ¾} (complement rows) and σ ∈ {½, 2, 3}. The ε = (log C)/C example also checked | none (disclosed as an algebraic specialization) | ✔ (disclosed) |
| 6 | d log w/dθ = (q/(ρε))·((ε−ρ)z^ρ − ε)/(θz^ρ + ε). ε > ρ: sign = sign(z − z*), z* = (ε/(ε−ρ))^{1/ρ}. ε ≤ ρ: always < 0. σ = 1: log z − 1/ε, cutoff e^{1/ε} | Re-derived by hand (numerator coefficient qε − ρθ = ε − ρ). SymPy derivative vs. formula on 54 points in both regimes. Finite differences on a 7×5×5 grid. Edge case ε = ρ (σ = 2, θ = ½) is strictly negative at z = 10⁶ and 10³⁰. The CES formula tends to the Cobb–Douglas one as ρ → 0. σ = ½, θ = ½ gives z* = 3, with z = 2 negative and z = 4 positive | `impact`, `intensity`, `signRule`, `alwaysFalls`, `cobb`, `cobbSign`, witness `halfImpact` | ✔ |
| 7 | Fixed point C* = (b/((δ/k)^ρ − a))^{1/ρ}, unique and monotonically attracting. γ = k a^{1/ρ} classification table. Uniform trap bound for ρ<0. Geometric lower bound for ρ>0, γ ≥ δ | 120 random recursions (ρ ∈ {−3, …, 0.7}): boundary equivalence, monotone convergence to C*, extinction, takeoff with C₀(1+γ−δ)^n, and the trap bound all hold. Critical cases γ = δ: extinction (ρ = −1) and takeoff (ρ = ½). The boundary example (a = b = 1, C* = 1) holds | `down`, `fixed`, `uniqueRoot`, `boundary`, `attraction`, `sides`, `extinction`, `uniformTrap`, `takeoff`, `exponential`, witnesses `halfTrap`, `criticalExamples` | ✔ |
| 8 | τ_min = max{0, (f−w)/K}. Feasible ⇔ f ≤ w + K = Y/L. ζ → 0 ⇒ Y/L → ∞, K → ∞, τ_min → 0 | Checked on 200 random draws and along paths up to C = 10²⁴⁰. The prose limits τ_min K → f and Cτ_min → fL/A_C hold, with gap O(w): slow, ~C^{−1/8} at σ = 2, p = 1.25 | `minimumRate`, `feasible`, `rentPos`, `collapse`, `breach`, `finiteZeta`, witness `realPath` | ✔ |
| Intro | Quadruple C and halve ε (σ = ½) ⇒ interior share, w → ∞. Quarter ε ⇒ finite wage, share → 0 | η constant, so the share is interior. ζ constant gives w = w*(½) = ¼ to 20 digits | (Theorem 4/5 specializations) | ✔ |
| §8 table | `numbers.tex` | Recomputed from primitives with A_C = A_L = L = 1, C = 10⁸: **all 10 rows identical** to 5 significant digits, including the τ_min zeros (w is slightly above 1 at p = 1) | n/a | ✔ |

**Hypotheses checked for vacuity.**
* `Path` is inhabited (`realPath`).
* `Econ` together with a < (δ/k)^ρ is inhabited (`halfTrap`).
* `fixedBoom` is witnessed by `twoBoom`. Extinction and takeoff at criticality are witnessed by `criticalExamples`.
* `signRule` and `alwaysFalls` are satisfiable.
* The corridor is inhabited (my `corridorWitness`).
* `balanced` with m > 0 is vacuous for r > 0 (η → 0 is forced). This is consistent with the paper ("for substitutes η → 0 automatically"), not a defect.

**Citations.**
* Zeira (1998, QJE 113(4) 1091–1117, doi correct).
* Acemoglu–Restrepo (2018, AER, doi correct; volume and pages missing, M2).
* Aghion–Jones–Jones (2019, NBER volume, ch. 9).
* Nordhaus (2021, AEJ: Macro 13(1) 299–332, doi correct).
* Korinek–Suh (2024, NBER WP 32255, doi correct).

All characterizations are accurate. The no-priority disclaimer is appropriate. Baumol (1967) is missing (P2-2).

---

## 4. Independent verification summary

`verify_independent.py` → `independent.log` (2606 checks passed, 0 failed). It does not import `verify_primary.py`.

| Block | Content | Result |
|---|---|---|
| 1 | Exact SymPy derivatives of the primitive integral-mean technology. Every closed form of Thm 1 and eq. (1), the Thm 2/5 constants, and the share converse. Each identity is evaluated at 12 random rational points at 80 digits | pass |
| 2 | SymPy d log w/dθ vs. the Thm 6 formula (54 points, both regimes). z* annihilates the numerator. z* = 3 example | pass |
| 3 | mpmath finite-difference prices, Euler exhaustion, share formula, monotonicity in C (7 elasticities) | pass |
| 4 | Thm 2 scaled limits at C = 10⁶⁰. Ceiling strictness and convergence at C = 10⁸⁰. σ = 2 elasticities ±½ | pass |
| 5 | Thm 3 sandwich at 400 random interior allocations | pass |
| 6 | Five-row phase table at C up to 10⁴⁰⁰ (2500-digit working precision, needed because w/Y is about 1e-600 in collapse rows). Corridor midpoint. Width σ. log-path. Intro experiment | pass |
| 7 | Thm 6 finite-difference sign grid. ε = ρ edge. Cobb–Douglas cutoff. ρ → 0 continuity | pass |
| 8 | Thm 7: 120 random recursions plus critical and boundary examples | pass |
| 9 | Thm 8 identity w + K = Y/L. τ_min monotone to 0. τ_min K → f. Cτ_min → fL/A_C with O(w) gap. Feasibility equivalence | pass |
| 10 | `numbers.tex` recomputed and compared row by row | pass (exact) |

**Release gate.**
* `Manuscript.pdf` is 11 pages, Letter. A fresh `tectonic` build of the shipped `manuscript.tex` in a scratch directory gives text identical to the shipped PDF.
* The extracted text contains no `??`, no undefined refs or citations, and no overfull/underfull warnings.
* Leak grep found nothing in the PDF text or the source tree (excluding `.lake/`). Patterns searched: `D-NNNN`, `C-NNNN`, `/home/`, Tailscale `100.x` IPs, `boxsmall`, `omarchy`, agent/model/vendor names. "Avon Labs" appears only as the stated author affiliation.
* `sha256sum -c SHA256SUMS.txt`: 22/22 OK, `.lake/` excluded.
* `LICENSE` (CC BY 4.0 manuscript plus MIT code), `README.md` and `zenodo-metadata.json` are mutually consistent.

---

## 5. Numbered findings

### P0 (blockers on correctness)
None.

### P1 (substantive / claim fidelity)

**P1-1. Theorem 3's general bound on V = Y/C is not stated in Lean.**
*Where:* `AutomationBottlenecks/Limits.lean`, `globalEnvelope`. Manuscript Theorem 3 and §9 table row 3.

*Problem:*
* Theorem 3 displays v₋ ≤ V ≤ v₊ for M = max(a,u).
* `envelope` exports V bounds only under the extra hypothesis `hg : u ≤ a` (i.e. M = a).
* `globalEnvelope` proves the general V bound as the local `have h`, but its conclusion contains only the two share inequalities and the two wage inequalities. The V bound is therefore not a theorem of the library.
* `globalEnvelope` is also stated on abstract scalars (x/(a+x), (a+x)^{1/r}). The identification with S, Y/C and W, through `normalizedShare` + `scaling` + `ratio` + `wageScale`, is done by hand.

*Required action (either option is acceptable):*
* **(a) Preferred.** Add `min (m^r⁻¹) ((2*m)^r⁻¹) ≤ (a+x)^r⁻¹ ∧ (a+x)^r⁻¹ ≤ max …` to the conclusion of `globalEnvelope`. The proof is already there as `h`. My scratch `generalV` compiles verbatim. Also add one composed theorem, e.g. `finiteBounds`, stated directly on `S a (y^(1-r)*b) r x`, `Y a (y^(1-r)*b) r x / x` and `W a (y^(1-r)*b) r l x` with `u := y^(1-r)*b/x^r` and `M := max a u`. Then update the §9 table and re-run `audit.py`.
* **(b)** Otherwise, say in §9 and in the Theorem 3 proof that the general-M bound on V is verified only in the u ≤ a case. Also soften the abstract's "The main results are machine-checked in Lean" to reflect which parts were composed by hand.

### P2 (clarity / packaging / disclosure)

**P2-1. Corridor clause and two Theorem 4 branches lack a Lean composition or witness.**
* Theorem 5's sentence "powers ε = C^{−p} with 1−σ < p < 1 yield s_L → 0 and w → ∞" depends on `powers`, `corridor` and a `Path` for ε = C^{−p}. Building that Path needs ε_n ∈ (0,1) for every n (`actualPath`). No Lean theorem performs this composition.
* `balanced`/`balancedWage` (η → m > 0) and `dominance` (η → ∞) have no concrete instance in the root module.
* The statements are correct and the hypotheses are satisfiable. Below is a sketch of my scratch `corridorWitness` (σ = ½, ε_n = (n+2)^{−3/4}); it checks with the standard three axioms.
  ```lean
  have p := actualPath (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1) (by norm_num : (-1:ℝ) ≠ 0)
    (by norm_num) he (fun n => zero_lt_one.trans (hc n))
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/4)).comp tc) tc
  have w := powers (r := -1) (x := 3/4) (fun n => zero_lt_one.trans (hc n)) tc (by norm_num) (by norm_num) (by norm_num)
  exact corridor p one_pos w.2.1 w.2.2
  ```

*Required action:*
* Add this corridor witness, a balanced-path witness (e.g. ε_n = (n+2)^{−1/2} at σ = ½, so η ≡ 1), and a dominance witness (e.g. ε_n = (n+2)^{−1/4} at σ = ½) to `AutomationBottlenecks.lean`.
* List them in §9 and re-run `audit.py` so that `lean_check.log` and `SHA256SUMS.txt` are regenerated.

**P2-2. Missing Baumol citation.** Theorem 2 is titled "Divergence and the Baumol ceiling", and the bottleneck mechanism is central to the paper, but Baumol is not in the references. *Required action:* cite Baumol, William J. (1967), "Macroeconomics of Unbalanced Growth: The Anatomy of Urban Crisis," *American Economic Review* 57(3), 415–426. Optionally mention the link to Aghion–Jones–Jones' "Baumol's cost disease" framing in §2.

**P2-3. Ambiguous rate statement after Theorem 2.** The sentence "when σ = 2, the wage grows asymptotically as the square root of compute and the labor share decays as its reciprocal" lets "its reciprocal" be read as the reciprocal of compute (C⁻¹). Theorem 2 gives C^ρ s_L → b/a with ρ = ½, so s_L ∝ C^{−1/2}; my verifier confirms an elasticity of −½. *Required action:* rewrite as "…and the labor share decays as the reciprocal square root, C^{−1/2}."

### Minor notes (no revision required for the gate; recommended)

* **M1. Title.** The review brief's working title differs from the shipped title. The shipped artifacts are internally consistent. Confirm the intended deposit title before release.
* **M2. References.** Add volume, issue and pages for Acemoglu–Restrepo (2018): *AER* 108(6), 1488–1542. Add pages 237–282 for Aghion–Jones–Jones (2019).
* **M3. Symbol clash.** Theorem 4 writes the η-limit as `c`, while Lean uses `c` for the compute sequence. Consider η_∞ (or m, as in Lean's `balanced`).
* **M4. Convergence rates.** In the p > 1 rows the wage falls only as C^{−(p−1)/σ}: C^{−1/8} at σ = 2, p = 1.25, which explains w = 0.1 at C = 10⁸. A one-line remark on rates would help readers of the numerical table. Likewise, the gap in Cτ_min → fL/A_C is O(w).
* **M5. Wage-parameter coupling in Lean.** `W a b r l x = b/l·Y^{1−r}` takes `b` and `l` as independent parameters. It equals the marginal product of labor exactly when b = b₀·l^r (`laborMarginal`). Section 9 could state this coupling (B = (A_L L)^ρ) explicitly for the Phase/Dividend `wage`.
* **M6. Layout.** A forced `\newpage` after almost every section produces 11 pages with large blank areas. Consider removing most of the forced breaks.
* **M7. Audit hardening.** `audit.py` counts only `theorem`. Consider also rejecting or including `lemma`/`example`/`instance` (none exist now). `build.log` records a cached build, so it is not by itself evidence of zero warnings; a per-file `lake env lean` pass (as done here) or a clean-rebuild log would be stronger.
* **M8. Referee files and checksums.** This review adds `verify_independent.py`, `independent.log` and `REFEREE_REVIEW_R1.md`, which are not in `SHA256SUMS.txt`. Decide whether they ship. Either way, regenerate the checksums after revisions.

---

## 6. Summary of required revisions

1. **P1-1:** export the general-M V bound (and preferably a composed `finiteBounds` on S, Y/C, W), or narrow the claim.
2. **P2-1:** add corridor, balanced and dominance witnesses to the root module and list them in §9.
3. **P2-2:** cite Baumol (1967).
4. **P2-3:** correct the σ = 2 share-rate sentence to C^{−1/2}.

After revision, rebuild, re-run `audit.py` and `verify_primary.py`, recompile the PDF, and regenerate `SHA256SUMS.txt`. The mathematics itself needs no change.
