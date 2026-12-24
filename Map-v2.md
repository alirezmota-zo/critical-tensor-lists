# Theorem-to-Lean map, v2 proposed
All names below in ArcCost.Endpoint.MD except where listed. The original proof map (baseline-v1.0.0/Map.md) retains inherited proofs and dependency details.

| Manuscript statement | Formal statement |
|---|---|
| Thm1.1(4), abstract uniform C+εY | CriticalLists.uniform, baseline proof |
| Thm1.1(5), abstract quartic cubic window | abstractCubicUniform in AbstractCubicWindow.lean; fixed B≥1, x³≤Bm² |
| Positive attained least admissible box count | abstractCubicAttained |
| Global lower-only upper count | abstractCubicUpper |
| Quartic local trial and lower count | abstractTrialCubic, abstractCubicLower |
| Physical Thm1.1(5) | critUniformGeneral, criticalCountGeneral in GeneralCubicUniform.lean |
| Prop2.1 exact tensor list conversion over arbitrary fields and square trees | baseline exact tensor reduction; operational count in criticalCountGeneral |
| Cor3.1(7), all losses s≥1 uniform inverse | inverseGeneralCubicAllLoss in GeneralCubicAllLoss.lean |
| Actual fixed/flexible price sets equality and attained positive minimum | actualInverseGeneralCubicAllLoss in GeneralCubicActualAllLoss.lean |
| Cor3.1 broader vanishing-cap and cancellation, Cor3.2 | baseline statements remain in original map; stronger inverse supplies bounded window |

The abstract theorem assumes no continuity of h; hypothesis on [0,z] only, z≤Z. Analytic and operational forms checked; latter imports pinned spectral library. Written shift-polynomial reserve replaced by equivalent power reserve in Lean. All principal new statements print propext, Classical.choice, Quot.sound only. Physical hypotheses and block-limit order unchanged. No third-order coefficient or endpoint optimality.
