# Short periods in the ternary square digit-shift problem
Liuning Peng · Independent Researcher · v2 · 22 December 2026

Use Lean 4.33.1 with Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
From a prepared Mathlib project with dependencies built, set DIR to this unpacked directory.
Run the two files independently. Shared declarations are intentionally repeated.

    for f in Repeated SpectrumOriginal
    do
      lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --stdin < "$DIR/$f.lean" > "$f.replay" || exit 1
      diff -u "$DIR/$f.log" "$f.replay" || exit 1
    done

The logs report selected axiom dependencies. The statement of spz_short uses RootShape and the explicit threshold SPZCut. The paper deduces Theorem 1 for actual word pairs. The registered H2 implication in Repeated.lean has narrower scope than the paper's elementary argument. The unrestricted primitive-word problem is open in this work.

For typesetting on Linux x86-64 with Node 22.23.5 run npm ci --ignore-scripts, then node --experimental-strip-types scripts/build.ts. The script also renders five preview images. Check the source files with sha256sum -c SHA256SUMS before rebuilding.

## Provenance and licensing
The paper and its Typst source are under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). Lean and build code under Apache 2.0, see LICENSE. Third-party packages retain their own terms.
The statement and repeated_value excerpts come from YizhiJiao's R2 at https://github.com/lefttosolve2/open-math-agents/blob/42c545609771caf1bb868dbe81a19b84ea2c5e26/reductions/oeis-a402459.R2.lean
Repeated.lean adapts the merged proof at https://github.com/lefttosolve2/open-math-agents/blob/67eb8a706ba0179914e83af86cb01ea77eccb15f/proofs/oeis-a402459.R2.H2.lean by replacing its import with Mathlib and the H2 definition, and adding an axiom check.
SpectrumOriginal.lean is the file from https://gist.github.com/Magicalliuning/0cfaeb13480c40a73a6a8f9fc1922da9/f4b47a37b433d1b422a6762fe938df672291b60d
Credit to ruben-deev for reduced roots. OpenAI Codex assisted substantially with proofs, implementation, checks, writing and typesetting. No independent peer review is claimed.

## Appendix — proof map and comparison record (22 December 2026)

Version 1 is archived at https://doi.org/10.5281/zenodo.25532145. Both Lean files are byte-identical to v1. Their logs were independently regenerated for this revision. The Typst source, comparison sections, references, summary and verification aids have changed. This edition does not claim a solution to H1 or a first proof of repeated-word exclusion.

- Sections 1–3. OMA.solution in Repeated.lean gives precisely the registered R2.H2. The paper's all-repetition corollary uses classical square classification. See references 2–4 and 8. In SpectrumOriginal.lean, exact_reduction, signed_root_period, rsh_candidate, rsl_half_algebra, rsk_transfer and rso_central lead to the small central denominator with full order and an initial half-circle condition.
- Section 4. Read RSISource first. Its arc field is an implication. The estimate is conditional on the stated source properties, with no hypothesis that each individual prime order is large. The prime-power accounting uses rsw_uniform, rsi_packet and rsi_uniform. The cancellation subargument spa_cancel has a local order hypothesis after extraction. See spb_reduce, spj_packet and spt_threshold. spz_relative and spz_absolute give the two bounds.
- Section 5. spz_half and rso_growth treat the two proper-divisor ranges. spz_poly and spz_short give the conclusion. spz_reduction is an equivalence to a remaining universal digit assertion, not its proof.
- Section 6 compares steven-khimba commit fb7ca25 and Peng note 6060749. The qualitative deductions are comparisons with a written argument. The two Lean files do not import those notes.
- Sections 7 and 8 distinguish Bourgain's Theorem 2 for products with controlled projections from complete-subgroup estimates. Taking one power segment in each slot yields qualitative cancellation. Passing to a subdenominator by the displayed Chinese remainder calculation assumes both a complete orbit and coprimality. Section 8 uses Kummer's theorem for the binomial test.
- Section 9 uses elementary telescoping, parity and the minimal period for the strict gap. The parallel Lean results dj_nine and dw_gap are in CrossBinomial.lean and OrbitMargin.lean at reference 7. They are outside the two archived replays. The comparison proofs in Sections 6–9 are not separately formalized here.

Search scope included OEIS, the Left to Solve records and GitHub notes for A402459, searches of arXiv, OpenAlex, Crossref and DataCite by identifier or topic, and related work on restricted digits, complete subgroups, incomplete exponential sums, period bounds and binomial valuations. These searches cannot establish priority or exclude an implication from a differently stated result. Commit dates are not independently verified public disclosure dates.

Run bash scripts/verify.sh --local-only in the unpacked directory with the published PDF alongside the sources to check the pinned proof files, formal replay reports, references and arithmetic examples. For a fresh Lean check use the commands above. The finite examples test the exposition only.
