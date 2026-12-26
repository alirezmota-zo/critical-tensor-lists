# Critical list sizes for exact tensor conversion on trees of squares

**Revision of 26 December 2026.** The bibliography distinguishes the date on [J. Su’s manuscript](https://hexagonmath.org/pdf/2612.05443v1) from its [posting date](https://hexagonmath.org/2612.05443v1). The order of limits and the boundary assumptions are unchanged.

Ali Reza Motavalli · 26 December 2026 · revision of version 2.0.0, unrefereed preprint

**Manuscript:** [CriticalLists.pdf](manuscript/CriticalLists.pdf) ([TeX](manuscript/CriticalLists.tex)).

This revision expands the bounded-remainder range to every fixed cubic-window prefactor, 1≤x≤K m^(2/3), under a local quartic upper bound and a global lower cubic bound. It proves the uniform integer-budget inverse for all losses s≥1 in the same range, with positive attained actual operational fixed and flexible price minima. The baseline general vanishing-cap theorem and consequences remain. No claim of a third-order coefficient, optimality of the window, or applicability outside its hypotheses.

## Reproducibility
- [Verification-v2](Verification-v2.md) and [proof map](Map-v2.md): claims, exact scope and fresh additive replay evidence.
- [Baseline v1.0.0](baseline-v1.0.0/): all 194 originally manifested files plus unchanged original manifest, including 145 Lean sources and prior verification.
- [LeanSupplement](LeanSupplement/): 28 new Lean sources; source digests, strict compiler logs and native replay logs.
- [Replay driver](replay-v2.py): proposed portable offline driver for a new extraction. Set six directory variables described in baseline-v1.0.0/Dependencies.md, then run python3 -I -B -u replay-v2.py. It invokes the original 145-source baseline build and checks the object table; then strictly compiles and replays all 28 additional modules. No claim of another full clean 173-source run: baseline previously freshly built, 28 new modules freshly rebuilt/replayed against matching pinned baseline dependencies. No dependencies bundled or installed.

Text: CC BY 4.0. Lean proof sources and test/replay code: Apache 2.0, matching the original archive licenses. AI contributions are explicitly disclosed in the paper: The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies. The author also specified scope and verification criteria.

**AI assistance.**  OpenAI ChatGPT (Codex) assisted with mathematical development, formalization, computation and drafting; Google Gemini assisted with mathematical critique and refinement. This work is unrefereed; verification is not human peer review.

## Revision record

OpenAI Codex assisted with the citation review, editing and typesetting of this revision. The [revision record](REVISION-2026-12-26.md) distinguishes these edits from the earlier proof checks. The original contribution disclosures remain in the manuscripts.
