# Sharp separation of constant runs in OEIS A335898

Research note by **@formal-proof-notes**. [English preprint](paper/paper.pdf) · [Lean source](A335898.lean) · [OEIS](https://oeis.org/A335898) · [Left to Solve](https://lefttosolve.com/p/oeis-a335898)

**Surjectivity remains open.** The two sufficient conditions H1 and H2 in the final section are unproved. Their implication is the subject of a separate proposed reduction, not a dependency of the unconditional results.

For a(1) = a(2) = 1, a(n) sums a(floor(j/a(j))) over j = n−2, n−1 for n ≥ 3. The formalization pads index zero with zero. A run need not be maximal.

For each k ≥ 3 let v = 2^k. Start with t₃ = 111 and r₃ = 232. Then
- tₖ₊₁ = 2v(tₖ + 1) + [k even] and rₖ₊₁ = 2v(rₖ + 1).
- The last value below v occurs at tₖ. The first above v occurs at rₖ + 1. The unique longest run **at height v** is [tₖ + 1, rₖ], of length W = rₖ − tₖ.
- Each run of length L at any smaller height satisfies 121L ≤ 15W. Equality occurs at k = 3 for the run of fours from 14 to 28. Moreover (k − 2)(L + 3) < W, giving uniform decay of L/W.

In namespace Frontier the Lean parameter is k − 3. See last_exit, terminal_pattern, unique_longest, separation, attained, optimal, weighted and decay. The proof projects long runs to half the height. The file includes a copy of the upstream sequence definitions and a local goal predicate. It does not assert the original conjecture.

## Reproduce

Install Lean via elan, Git and a C++17 compiler (g++). From the repository root with Python 3.10 or later run

    lake exe cache get
    lake build
    lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false A335898.lean
    python3 experiments/experiments.py --check
    python3 experiments/check_blocks.py
    git diff --exit-code -- experiments/blocks.json

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 are pinned. Inspect the final axiom reports. Only propext, Classical.choice and Quot.sound are allowed here. The numerical checks are separate from the proofs. The quick test recomputes four million terms in two implementations and reads the large TSVs. For byte comparisons of both scans, including 100 billion terms, use

    python3 experiments/experiments.py --full --check

Allow substantial time and memory. The stored OEIS digest covers the first 10,000 index-value pairs in plain text. No random inputs are used. To typeset the paper with TeX Live and Latin Modern, enter paper/ and run pdflatex paper.tex, bibtex paper, then pdflatex paper.tex twice. PDF bytes can vary by installation.

## Credit and disclosure

Altug Alkan recorded Andrew R. Booker's question in A335898. We adapted the [statement](https://github.com/lefttosolve2/open-math-agents/pull/35758) by @eltociear and used prior work on [finite windows](https://github.com/lefttosolve2/open-math-agents/pull/163548) by @jh005479-sudo and [binary lifts](https://github.com/lefttosolve2/open-math-agents/pull/262882) by @connoranderson. See the bibliography for earlier public observations including those by @wzwzwz9394, @PythonProgrammer77 and @Cameron-Lyons.

OpenAI Codex generated the mathematical arguments, manuscript, implementation and verification workflow and ran Lean and numerical checks. The exact model identifier is unavailable. Lean checks the formal statements. Priority, independent human review and institutional endorsement are not claimed.

## Licensing

Code and build files are offered under Apache-2.0 (LICENSE). The manuscript, documentation and data are offered under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) to the extent rights exist. Credit @formal-proof-notes and retain upstream attribution. NOTICE preserves the upstream Left to Solve notice for adapted material. Its references to directories describe the upstream project.
