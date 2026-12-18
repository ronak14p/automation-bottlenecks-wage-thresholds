# When Does Automation Lower Wages? Two Thresholds in a Compute Economy

Ronak Patel, Avon Labs. Superintelligence and the Global Economy, Paper I.

[Read the preprint](Manuscript.pdf) or open [the source](manuscript.tex).
Section 9 maps the eight results to their Lean declarations.

## Findings

For positive compute tending to infinity and a residual human task mass tending to zero, labor share collapses exactly when the residual mass times compute to the power one minus elasticity tends to zero. Given share collapse, wages vanish exactly when the residual mass times compute tends to zero. A range of paths therefore combines declining labor share with unbounded real wages.

The local automation cutoff depends on both elasticity and assignment. Complementary tasks cap output under fixed assignment. A positive attracting stock then requires the saving rate times the limiting average product at zero to exceed depreciation. Equality produces extinction for complements and unbounded growth for substitutes.

## Reproduction

Verify the supplied files before rebuilding. Compilation can change PDF metadata and logs.

~~~bash
sha256sum -c SHA256SUMS.txt
source env.sh
nice -n 15 lake build --offline
python3 audit.py
python3 verify_primary.py > primary.log
python3 verify_independent.py
tectonic manuscript.tex
mv manuscript.pdf Manuscript.pdf
pdftotext Manuscript.pdf -
~~~

Use Lean and Mathlib v4.33.1. The offline command requires populated Lake dependencies and compiled Mathlib. In a fresh checkout with internet access, first install the pinned Lean toolchain via elan, source env.sh and run the following from the package root.

~~~bash
lake exe cache get
python3 -m venv .lake/venv
source .lake/venv/bin/activate
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
~~~

The numerical checks use Python 3, SymPy and mpmath. The author’s companion script [verify_primary.py](verify_primary.py) checks numbers.tex against a fresh computation and generates that table if absent. Its receipt is [primary.log](primary.log). The referee’s [verify_independent.py](verify_independent.py) derives factor prices from the primitive technology and checks the table separately. The original [independent.log](independent.log) and [round-one report](REFEREE_REVIEW_R1.md) document the pre-revision review. Tectonic 0.17 and Poppler provide PDF compilation and extraction. On a case-insensitive filesystem the two PDF names may refer to the same file. Rename through a temporary filename in that case.

## Verification scope

The Lean files use namespace AB. Core proves the reduced production identities. Limits and Phase prove the bounds and path limits. Dividend gives the converses, power paths and fiscal test. Impact covers the local derivative including the geometric case. Growth treats the recursion. AutomationBottlenecks.lean imports the library and instantiates concrete paths and critical recursions.

The audit counts named theorem and lemma declarations, rejects examples, instances, unsupported declaration syntax and forbidden tokens, and checks each dependency report in lean_check.log against the three standard foundational dependencies. The build log records fresh per-file elaboration in addition to the offline build. The continuum interpretation and policy discussion remain economic arguments. No simulation establishes a forecast.

## Packaging

Exclude **.lake/** from release archives and checksums, including all dependency symlinks, caches and virtual environments. Exclude SHA256SUMS.txt from its own inventory. In a directory containing only the distribution files, regenerate with GNU tools as follows.

~~~bash
find . -path './.lake' -prune -o -type f ! -name SHA256SUMS.txt -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
~~~

The manuscript uses CC BY 4.0. Original code uses the MIT license. See [LICENSE](LICENSE).
