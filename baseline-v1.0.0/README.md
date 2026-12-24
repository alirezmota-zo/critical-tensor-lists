# Critical list sizes for exact tensor conversion on trees of squares

**Ali Reza Motavalli** · 23 December 2026 · Version 1.0.0

[Read the paper](manuscript/CriticalLists.pdf) · [TeX source](manuscript/CriticalLists.tex) · [Proof map](Map.md) · [Verification](Verification.md) · [Dependencies](Dependencies.md)

One counting theorem subsumes the critical-price, square-root-window and physical-curvature arguments. Sections 4–8 give the wider estimate and §9 obtains a bounded remainder for actual wire arcs. The exact operational reduction is in §2 and the integer-budget consequences are in §3. The archive includes earlier proof modules to keep the verified dependency tree intact. Results found only in those files are outside the paper's claims.

For a fixed endpoint curve and each positive ε, the error after subtracting the linear and quadratic terms and the displayed logarithm is bounded by C + εx²/m on 1 ≤ x ≤ tm for all sufficiently large m. Both t and C can depend on ε. This distinguishes bounded uncorrected error at x = O(√m) from positive divergence above that range when x/m tends to zero. On the physical arcs the corrected error is uniformly bounded for 1 ≤ x and x⁵ ≤ m³. This range includes the critical probes.

With the exact floor and saturation in (10), the normalized price residual changes sign as the bit reduction crosses its critical multiple. At equality the residual Λm√E − s is −¼ log log m + O(1) and eventually negative. Here s = log(4^m √m / L). At the different budget L = 4^m the corresponding correction is −½ log log m + O(1). The excess E itself stays positive.

The operational question permits choosing all side dimensions. The single profile with bit totals (7,7) in the worked example certifies why the split matters. Prescribing the displayed split would require at least 2^(4n) terms. The paper proves the same cost threshold for a bounded list with one image each or with subexponentially many images drawn from that list. The block length tends to infinity first.

## Where to begin in Lean

* [CritResult.lean](proofs/CritResult.lean) gives the bounded remainder and residual. [CritActual.lean](proofs/CritActual.lean) and [CritTensor.lean](proofs/CritTensor.lean) state the results over actual purchases.
* [UniformList.lean](proofs/UniformList.lean) proves the wider estimate, first for boxes and then for actual tensors.
* [PhysLimit.lean](proofs/PhysLimit.lean) combines the matching upper and lower estimates. [WideWindow.lean](proofs/WideWindow.lean) supplies control in the complementary range.
* [Counter.lean](proofs/Counter.lean) expands the ordinary sum into matrices and proves the prescribed-split obstruction.
* [Certified.lean](proofs/Certified.lean) is the earlier Codex verification bridge from the budget theorem to the actual infimum and signs.
* [Verification.md](Verification.md) gives the recorded commands and scope. A clean build needs a matching local Lean and library installation. No executables or library objects are included.

## Scope and comparison

A list of dominating decisions is the finite-adaptability problem of Bertsimas and Caramanis. The compact-set result of Kedad-Sidhoum, Medvedev and Meunier gives fixed-dimensional convergence here. Bertsimas, Goyal and Sun supply a multiplicative approximation theorem. Alderliefste's coordinated work gives a fixed-list formula for a tagged sum on a line. Section 10 of the paper compares the hypotheses and conclusions. The contribution here is the matching count as dimension grows and excess per square vanishes, its bounded remainder for the specified wire curves and its operational realization on trees of squares. The calibrated sign follows by elementary inversion once the error is small enough.

## Contributions and terms

Ali Reza Motavalli initiated this programme and set its scope and verification criteria. OpenAI Codex agents developed the mathematics and Lean proofs, performed computational checks and drafted the text. The agent who checked the consolidated proof also developed part of the residual argument. The checks provide no independent assessment of that contribution and no human peer review.

The proposed terms for the author's contributions are [CC BY 4.0](LICENSE-CC-BY-4.0.txt) for the paper, documentation and reports and [Apache-2.0](LICENSE-Apache-2.0.txt) for Lean proofs and verification code. Rights in cited works, libraries and third-party material remain with their respective holders.
