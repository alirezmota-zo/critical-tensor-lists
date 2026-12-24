# Verification record

23 December 2026 AEDT. These results describe the verification of the 145 Lean sources, test files and build drivers included here. The editorial changes concern scope, attribution, references and documentation. The proof inputs and the recorded reference data are unchanged. Separate Codex checks used the same pinned installation. The reviewer of the combined proof had also contributed to the residual calculation. No independent human review is implied.

## Commands for a new extraction

Use a clean directory and the six variables in [Dependencies.md](Dependencies.md). Start in the extracted root. Python 3.15.2 was used. The scripts require assertions, have no network steps and use only the Python standard library and the identified Lean installation. The fresh directory must not yet exist. Work in a new extraction for a repeat. The command sequence below uses the archive-relative spelling of the executed commands.

```sh
set -eu
umask 077
shasum -a 256 -c SHA256SUMS
python3 -I -B -u build.py
python3 -I -B -u check.py audit
python3 -I -B -u check.py native
python3 -I -B -u tests/coverage.py
python3 -I -B tests/routes.py fresh/Graph.tsv > fresh/Paths.tsv
cmp reports/Paths.tsv fresh/Paths.tsv
python3 -I -B tests/stress.py
python3 -I -B tests/residual.py
```

The checks compare rebuilt objects and statement probes against [object digests](reports/objects.tsv) and [reference output](reports/Statements.log). Coverage checks the local table, probes, objects and per-module totals. Run logs tied to the preparation environment are omitted.

## What was checked

| Stage | Result | Evidence |
|---|---|---|
| Frozen inputs | Verified the two predecessor work ledgers with 1,014 and 187 records and both archives with 183 and 63 payloads. Copied 122 and 23 proof files without modification. | [Source digests](reports/objects.tsv) |
| Clean build | The 59,710 external inputs matched. Two workers at most, each invoking lean -j1. All 145 modules built from source, including every local import. All 145 source and object digest pairs matched the two predecessor builds. | [Object table](reports/objects.tsv), [compiler output](reports/Compiler.log) |
| Local declarations | 1,946 stored entries, 1,942 distinct names. Four generated equations occurred twice. Each pair had the same level parameters, type and value. | [Census](reports/census.log), [inventory](reports/Local.tsv) |
| Statements and axioms | 955 selected local names from 395 lemmas, 267 theorems, 260 definitions, 16 abbreviations, 16 generated names and one structure. Also 13 principal upstream probes, 72 printed declarations and five further external cut statements with their axiom lists. | [Catalogue](reports/Declarations.tsv), [signatures](reports/Statements.log), [axioms](reports/declarations.log), [cuts](reports/CutTerms.log) |
| Negative controls | Lean rejected an attempted use with reversed sign at line 8 and one dropping the slope hypothesis at line 13. The subprocess exit of 1 was required. These tests detect signature drift and do not prove impossibility of other generalizations. | [Inputs](tests/Mutations.lean.txt), [type mismatches](reports/negative.log) |
| Logical dependencies | Loaded 18,697 modules. The 1,942 local declarations include 1,489 theorem entries. Their closure contains 174,820 names from 8,933 modules with 8,427,734 references, zero skipped entries and just propext, Classical.choice and Quot.sound as axioms. | [Graph](reports/graph.log), [coverage](reports/Coverage.tsv) |
| Relative kernel replay | The 14 external roots load 18,552 modules and none of the project modules. All 1,942 local names were absent from that base. All 2,434 external boundary references were available. Replayed all local declarations and checked the output names. | [Relative](reports/relative.log) |
| Additional leanchecker passes | The selected modules were CritAccept, CritValid, CritResult, CritActual and CritTensor. This covers both owners of the three repeated equations in the new proof, the uniform count and both operational applications. | [Native](reports/native.log) |
| Initially empty trust-zero Lean kernel | 336 selected roots reached 46,759 entries. The replay includes 242 of 244 new local names and the one new external name. All expected names were checked in the resulting kernel environment. | [Seeds](tests/seeds.txt), [empty run](reports/empty.log), [per-module coverage](reports/Coverage.tsv) |
| Dependency routes | 84 root closures with the required links in the final column. The analytic critUniform reaches 39,173 entries with zero OAI names. The operational criticalCount reaches 173,253 entries with 76,669 OAI names. The analogous pair for the price consists of criticalResidual and criticalActual. | [Paths](reports/Paths.tsv) |
| Finite diagnostics | 207 wire parameter sets in the earlier stress test. The additional test used 18 parameter choices, two decimal precisions, 270 floor probes and 1,620 allocation probes. All three acceptance cases occurred. These do not compute the optimal high-dimensional count, certify rounding by intervals or prove any limit. | [Stress test](tests/stress.py), [residual test](tests/residual.py) |

## Meaning of the checks

The graph walker follows type and value references and includes mutual inductive names. It rejects unsafe, partial and unaccounted dependencies. A separate traversal from all local names checks reachability. It also reconstructs the exact set used in the empty replay. The proof source scan rejects sorry, sorryAx, admit, axiom, unsafe, partial, native_decide, run_tac, elab, implemented_by and extern. The proof macro polyBnd in PhysScalarPoly.lean applies ordinary lemmas. Inspection programs in tests/ use unsafe IO outside the project proofs.

The two warnings are unused names ha and hb in CritMoment.lean at 130:19 and 130:32. Preserving these lines preserves the verified proof input. No other proof compiler warnings were observed.

The historical merged graph prediction used the two independently preserved graphs as keyed tables. Comparing the new graph against their union checked every declaration owner and ordered list of references and every module row. The prior 174,575 names gained exactly the 244 names from the 23 additions and the Mathlib lemma le_of_pow_le_pow_left₀. The [reference hashes](reports/Replay-sha256) include the large tables reproduced under fresh/. Enumeration order may affect whole-file digests. The predecessor workspaces are needed only to repeat the historical comparison.

The two new declarations outside the initially empty replay are ArcCost.Endpoint.MD.criticalActual and ArcCost.Endpoint.MD.criticalCount. Both use the operational tensor reduction. They passed the relative kernel replay and leanchecker. The supporting analytic estimate and inversion are in the empty replay. All checks use the identified Lean implementation. They do not constitute a separate implementation of its kernel.

For a separate historical comparison, the R6, Window and Physical audit ledgers were rehashed in full. Their 78, 91 and 119 source and object pairs matched the new build, as did the 59,708 external source and object digests with multiplicity. All three named dependency and module tables agreed with the corresponding rows of this build. The R6 empty replay covered 173,536 entries. The Window and Physical empty replays added 156 and 795 distinct entries. The present run adds 320 beyond those. The union of these four recorded checks thus contains 174,807 names, including all 172,878 external ones. The 13 remaining names are local. A further check on the same sources withheld them, checked absence, then replayed each separately over the 1,929 other locals and pinned external base. These historical comparisons require separate predecessor and review data, outside this distribution. This evidence is cumulative, with substantial overlap across checks.

This split check does not establish a single initially empty replay of all 174,820 entries. An earlier attempt on the 173,402-entry residual graph was interrupted without a confirmed exit. No success is inferred from it. An optional, more expensive check is to run build.py in a separate new extraction and then `python3 -I -B -u check.py full` instead of the audit sequence. It requests native replay for all 145 modules and a single empty replay of the whole graph. That optional path has not been run on this combination. The split coverage script expects the files produced by audit.

## Production

The 24-page [paper](manuscript/CriticalLists.pdf) was built with Tectonic using `--only-cached --keep-logs CriticalLists.tex` in manuscript/. All pages were rendered with PDFium. No unresolved references, missing characters, overfull boxes or underfull boxes were reported. The manifest covers PDF and TeX separately. PDF metadata may vary on recompilation.

The kernel checks certify formal statements under the hypotheses shown in the [proof map](Map.md). They cannot establish priority, attribution, accuracy of the prose or applicability outside those hypotheses.
