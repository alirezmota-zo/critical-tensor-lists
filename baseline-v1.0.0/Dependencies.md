# Offline replay environment

The paper uses Lean 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52. This is a pinned local replay. The distribution assumes a legally obtained, already built library tree matching [inputs.tsv](tests/inputs.tsv). Neither dependency installation nor fetching is performed by the scripts.

## Identifying the inputs

[Source references](tests/sources.tsv) give the precise upstream locations and revisions. The first two entries refer to [Lean](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52) and [OpenAI math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean). The latter's lean/lake-manifest.json pins Mathlib, Lemmata and FixedPointTheorems. The Mathlib manifest supplies the remaining rows. Cli is a manifest dependency with no separate source rows reached here. Only the modules listed in [imports.txt](tests/imports.txt) and their transitive imports enter this build.

For a matching environment, set six absolute directory variables in the calling shell. The layout follows the installed build used for this archive.

| Variable | Directory contents |
|---|---|
| LEAN_BIN | lean and leanchecker. Its parent is the toolchain root containing src/lean and lib/lean. |
| MATHLIB_ROOT | Mathlib sources and .lake/build/lib/lean, with package trees in .lake/packages and their .lake/build/lib/lean directories. |
| OAI_SRC | The lean subdirectory of the pinned OpenAI math tree, containing OAI. |
| FIXED_SRC | Directory containing FixedPointTheorems with the compatible source files. |
| LEMMATA_SRC | The Lemmata repository's lean directory containing Lemmata. |
| OAI_LIB | Directory with OAI, FixedPointTheorems and Lemmata object subtrees. These are the only external directories linked in fresh/external. |

The installed external inputs comprise 18,552 Lean sources, 18,552 principal objects, 11,302 server parts, 11,302 private parts and the two executables. Each entry in inputs.tsv is a directory key, a relative path and a SHA-256 digest. The file itself has digest bc5491668252206b2459e0f60bdb5fa71fa9572efa77f4806669bf174c311ca5. The two executable hashes and the 59,708 source and object hashes must all match before building. The toolchain's other dynamic libraries and the host OS are outside that check.

## Source provenance and limitations

The earlier sealed R6 provenance census compared the installed OAI library sources with the pinned local Git tree. Of 7,245 source files, 7,207 matched exactly. The 38 in [compatibility.tsv](tests/compatibility.tsv) have an additional terminal line feed in the installed copy. The full SHA-256 column identifies that installed form. Both compatibility patches in the [pinned upstream patch directory](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/patches) were likewise observed locally with an extra terminal line feed.

| Patch | Upstream Git blob ID | Installed patch SHA-256 |
|---|---|---|
| fixed-point-theorems-lean4341.patch | 1213fb0a7a24f0be2ba1b9a8db5af1434f02c4ec | 229b33e0033086cc9400fb264a1ded90a398b3ab4d3ccecca5c7112328fd5e6e |
| lemmata-lean4341.patch | 0a33d2e4e3b1805c8889417db253c53ab186504a | 7d3b579311683537ce86210ea1c7e19d5c7fbd0645e8fea401a2e152a7e269b6 |

The five FixedPointTheorems and 21 changed Lemmata files matched the abbreviated Git postimage identifiers in those patches. Sixteen further Lemmata files had earlier local fingerprints only. All reachable files were rehashed here. These comparisons do not independently authenticate the third-party histories or establish how the installed objects were compiled. The exact hashes can reject an otherwise sound build on another platform. No clean upstream rebuild or cross-platform reproduction is claimed. For an independent reconstruction, use the pinned manifests, the corresponding Lean compatibility patches and the build guidance in the cited upstream sources. Any differing external input needs its own recorded provenance and replay. The package is a reproducible check against an identified installation, with a remaining portability and upstream provenance limitation.

The project source imports include OAI even for some analytic results with zero OAI logical dependencies. The inspection programs use Lean IO, including unsafe metaprograms, solely outside the proof modules. Their output and the Lean replay depend on the installed compiler and kernel. No independent proof checker implementation is claimed.
