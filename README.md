# Erdős Problem #287 — a Lean-verified investigation

## What is the problem?

An Egyptian fraction is a sum of distinct fractions with numerator 1. For example, 1/2 + 1/3 + 1/6 = 1. In that example the denominators are 2, 3, and 6, so the consecutive differences are 1 and 3.

[Erdős Problem #287](https://www.erdosproblems.com/287) asks whether this must always happen: if a finite, strictly increasing list of integers greater than 1 has reciprocals summing to exactly 1, must at least one pair of consecutive denominators differ by 3 or more? Erdős stated this conjecture in [1950, printed p. 194](https://users.renyi.hu/~p_erdos/1950-02.pdf#page=3), crediting Kürschák for the known gap-of-at-least-2 result.

A counterexample would be a list that sums to exactly 1 while every gap is only 1 or 2. We are pursuing two complementary goals: rule out counterexamples up to an explicitly certified numerical cutoff, and develop an argument that works for every possible denominator, with no cutoff. The first is a partial result, however large the cutoff becomes; the second would solve the conjecture.

Lean is a proof assistant. It checks formal mathematical statements and their proofs against a small logical kernel. This repository contains Lean-checked results, proof-search experiments, and replay notes. The full conjecture remains open, and local kernel verification is distinct from independent replay and human peer review.

## Credits and related work

- **Reza Ramji** — [Zed-Rez/erdos-287-lean](https://github.com/Zed-Rez/erdos-287-lean): a substantial earlier Lean development, produced with Claude under Ramji's orchestration. It reports kernel-checked finite exclusions, gap and harmonic bounds, prime-power obstructions, and parity and residue machinery. We acknowledge this independent prior work; this is not a claim that every proof here was derived from it.
- **@sloan111 / Open Math Agents** — [the 10,309-row computational certificate](https://github.com/lefttosolve2/open-math-agents/pull/333331). Our project formalized its continuation from our overlapping prefix and extended the resulting continuous bound.
- **Ahraz Arifuddin, Ethan Cheung Wang, and Pengcheng Chen** — earlier prime-power chain construction and published certificate extensions, integrated and credited in the historical notes below.
- **Xuyang Peng** — [finite reduction and prime-search template](https://hexagonmath.org/pdf/2612.00039v1); **David Rosa** — [progression and local arithmetic investigations](https://github.com/davidautentico/erdos_problems_from_jaen/tree/main/problems/287). These and other cited works inform our structural experiments.

This project is directed and maintained by Maya Tobi, with substantial AI-generated mathematics and Lean implementation by Gustav (OpenAI), and with explicit attribution to external work incorporated above and in the individual replay notes. The repository's results should be judged by their exact statements and proof artifacts, not by an assumption of novelty or priority.

## Latest Lean-checked finite bound

**January 2, 2027 — independently replayed continuous coverage, with attribution:** approximately **5.4215484394742953 × 10^4627**, exact cutoff `2^15373 - 1`. [SloanJoinFrom1694Through3480.lean](experiments/peer-sloan/SloanJoinFrom1694Through3480.lean) joins our W1694 proof to 57 earlier rows and the first 3,480 newly replayed suffix rows of Sloan's day-27 certificate. This theorem has passed Lean 4.37.1 with only standard axioms. The earlier bridge avoids relying on the restored W1778 chain.

**Separately verified high interval:** approximately **2.4842883513739614 × 10^5120** (5,121 digits), exact upper endpoint `13590 * ((12 * 34491865536135210967^262 - 1) / 5000)`. [PeerHighWindow11.lean](experiments/peer-sloan/PeerHighWindow11.lean) joins eleven new prime-power windows to [Joe Wandy's independently replayed extension](experiments/peer-sloan/ExtendDay27.lean), starting at `1053741 * 2^16970 / 1000000`. A continuous theorem through this new upper endpoint is conditional on the intervening lower certificate. Sloan reports a verified proof of that lower certificate; our own replay is still underway. These are finite results, not a resolution of the conjecture.

Credit: [Sloan's full day-27 certificate](https://github.com/sloan111/open-math-agents/tree/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27) and [Wandy's day-27 extension](https://github.com/joewandy/open-math-agents/tree/3aed025906451f0923f2048fbb780d667c225023/research/erdos287/day27) are independently developed Open Math Agents work. See [the research update](https://github.com/lefttosolve2/open-math-agents/issues/377688) and our [replay notes](experiments/peer-sloan/CONTINUOUS-REPLAY.md).

### Earlier W1778 checkpoint

**Window 1778 (January 1, 2027): approximately 2.1713436404335771 × 10^3580.** The exact cutoff is `w1778U = 13590 * ((6 * 70118286817^330 - 1) / 5000)` with natural-number division. The theorem excludes every hypothetical counterexample whose largest denominator is at most this cutoff, without assuming an earlier range.

- [Latest theorem](https://github.com/mmayasaurus/erdos-287-lean/blob/main/experiments/W1778.lean) and [replay note](https://github.com/mmayasaurus/erdos-287-lean/blob/main/experiments/W1778-replay.md).
- Lean 4.37.1 checks the joined theorem using only standard axioms; this is project verification backed by an existing checked dependency chain, not an independent replay or peer-review verdict.
- Earlier computational certificate: [@sloan111 / Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/333331). The project formalized and extended that certificate, then developed additional prime-power windows. The conjecture remains open; the cutoff is finite.

Window 1597 passed staged verification. [The double–triple density theorem](experiments/XingDoubleTripleDensity.lean) proves a conditional unavailable reserve mass of at least 1/(8 log M) when the pool contains both specified bands and the grid omits their primes.

Windows 1594–1596 passed staged verification. [The cofactor-product loss theorem](experiments/XingMonotoneCofactorCount.lean) proves that each distinct prime–cofactor product on short missing rows costs one unavailable site in the monotone reserve under the explicit pool, grid, and row-height hypotheses.

Windows 1592–1593 passed staged verification. [The exception-robust target cap](experiments/XingTopBandSmallExceptionTarget.lean) allows missing sites in the prime-double pool and preserves a loss of at least 1/(24 log M) under its exception budget, excluding monotone exact correction when the geometric slack is smaller.

Windows 1590–1591 passed staged verification. [The top-band density loss](experiments/XingTopBandDensityRealLoss.lean) proves an unavailable mass of at least 1/(12 log M) for a monotone correction pool containing the prime-double band under the specified smooth-grid and interval assumptions.

Window 1589 passed staged verification. [The top-band reserve cap](experiments/XingTopBandReserveMassCap.lean) needs no logarithmic-height assumption and [the two-carrier example](experiments/XingTopBandTwoCarrierFixture.lean) checks that the actual gap-safe 24–64 correction pool could cross 1 before excluding carriers 31 and 62, but cannot afterward.

Window 1588 passed staged verification. [The monotone target cap](experiments/XingMonotoneReserveTargetCap.lean) excludes exact monotone grid corrections when the pool remaining after removing missing log-height rows cannot provide the required mass.

Windows 1586–1587 passed staged verification after cloud restoration. [The monotone reserve support theorem](experiments/XingMonotoneReserveSupport.lean) excludes all missing logarithmic-height prime-power rows from a one-sided grid-preserving correction; [the signed change mass bound](experiments/XingDisjointRowChangeMass.lean) gives total absolute changed mass at least twice the number of changed disjoint equal-mass rows divided by M.

Window 1585 passed staged verification. [The terminal target cap](experiments/XingTerminalTargetCap.lean) combines the terminal-component mass cost with the available exterior addition pool to exclude exact target one when its upper bound is smaller than one, under explicit minimality, disjointness, contact and pool assumptions.

Windows 1582–1584 passed staged verification. [The grouped terminal mass bound](experiments/XingGroupedTerminalMass.lean) handles disjoint groups with arbitrary internal contact cycles, proving an external removed reciprocal mass of at least G.card/(2M) under its minimum-support and terminal-contact hypotheses.

Windows 1580–1581 passed staged verification. [The isolated row budget](experiments/XingIsolatedRowBudget.lean) bounds the number of changed disjoint equal-mass rows by twice the number of external removed denominators, under the minimality and no-cross-reachability hypotheses. This is a conditional bound, not a full conjecture proof.

Windows 1578–1579 passed staged verification. [The exact directed-contact criterion](experiments/XingRestoreDirectedContacts.lean) and [actual row-exit theorem](experiments/XingActualLogRowExit.lean) prove that a changed logarithmic-height row in a minimum-support exact correction must have a directed dependency chain to a removed site outside the specified disjoint row family. This is a restriction on corrections under stated hypotheses, not a full conjecture proof.

Windows 1576–1577 passed staged verification. [The closed logarithmic-row component theorem](experiments/XingActualClosedLogComponent.lean) proves that a minimum-support exact repair leaves an entire closed component of disjoint prime-power rows unchanged under the stated height and missing-digit hypotheses. Arbitrary internal contact cycles are covered; the exterior contact condition is essential.

Windows 1573–1575 passed staged verification. [The minimum-support theorem](experiments/XingRestoreMinimalSupport.lean) combines exact signed-row cancellation with the physical gap rule to prove that a minimum-support repair never changes a missing logarithmic-height prime-power row when the external neighbor bits agree. This is a conditional restriction on exact repairs, not the full conjecture.

Windows 1571 and 1572 passed staged verification. [The frozen-target fraction theorem](experiments/XingFrozenGapTargetUniformFraction.lean) bounds the proportion of gap-safe patterns with smooth-grid mass by 2^(-F.card), where F.card·log M≥M/12 at large scales under the stated geometry and grid hypotheses. [The signed logarithmic-row theorem](experiments/XingSignedLogRow.lean) proves the change in mass of a missing prime-power row vanishes exactly under its cofactor-height bound. Neither theorem establishes nonexistence of sum-one patterns.

Windows 1565–1570 passed staged verification. [The global signed-exchange bound](experiments/XingExchangeTopBandBudget.lean) uses ordinary prime density to show that at least M/(12 log M) even sites are frozen under grid-preserving exchanges for sufficiently large M, a≤2M/3, and grids with prime factors at most M/3. This constrains local and global correction methods but does not exclude all gap-two representations.

Window 1096 and 1097 passed staged Lean 4.37.1 verification, with only standard axioms. The [proper-power contact root budget](experiments/PowerRootIntervalBudget.lean) transfers a quadratic unit-fiber bound to actual bounded integer witnesses of a fixed signed cofactor contact. The asymptotic aggregate and uniform supply arguments remain open.

Windows 1098 and 1099 passed staged Lean checks with only standard axioms. The [uniform proper-power contact budget](experiments/ProperPowerUnionBudget.lean) now bounds all signed contacts over cofactor and exponent ranges jointly, without prime-distribution assumptions. The ordinary-prime and smooth-supply steps are not yet established.

Windows 1100–1101 passed staged Lean verification. The [prime-local label color budget](experiments/PengLocalResidueColor.lean) extends the dyadic template barrier to arbitrary primes and complete cross-group families. This is a constraint on Peng-style templates; it does not improve the claimed asymptotic cutoff.

Windows 1102–1103 passed staged Lean verification. The [relative proper-power contact budget](experiments/ProperPowerRelativeBudget.lean) proves a vanishing-fraction conclusion under explicit pool-size and scale hypotheses. The supply and ordinary-prime estimate remain unresolved.

Windows 1104–1105 passed staged Lean verification. The [logarithmic-scale proper-power budget](experiments/ProperPowerLogScale.lean) derives vanishing loss for polylogarithmic cofactor budgets and adequately large pools. Ordinary-prime loss and actual pool supply remain unresolved.

Window 1106 passed staged Lean verification. The [unified contact-loss averaging theorem](experiments/UnifiedContactLoss.lean) combines unequal ordinary-prime and proper-power loss budgets to guarantee an eligible multiplier with many remaining choices. Its analytic ordinary-prime bound and pool supply assumptions remain open.

Windows 1108–1109 passed staged Lean verification. The [smooth-multiplier power-loss theorem](experiments/PowerSmoothLoss.lean) bounds large-base square contamination and small-base threshold power contamination. The [updated peer adapter](experiments/PeerDyadicAdapter1109.lean) verifies the occupied dyadic shell through exponent 11479, crediting Open Math Agents PR #387263. The conditional supply and ordinary-prime estimate remain open.

Window 1110 passed staged Lean verification. The [buffered powersmooth supply transfer](experiments/PowerSmoothBuffer.lean) converts any ordinarily smooth eligible set into a powersmooth set with loss at most 2X/floor(sqrt Y). Ordinary smooth density and prime-contact estimates remain open.

Windows 1112–1113 passed staged Lean verification. The [smooth-product supply counting theorem](experiments/SmoothProductSupply.lean) bounds multiplicity when generating smooth numbers via subsets of large prime factors and cofactors. The requisite prime reciprocal sums and eligible cofactor intervals remain to be established.

Windows 1114–1115 passed staged Lean verification. The [uniform parity-cofactor supply theorem](experiments/ParityCofactorSupply.lean) counts compatible coprime cofactors in arbitrary intervals, and transfers through our smooth-product counting bridge. The prime-subset reciprocal-sum lower bound remains open.

- [Positive reciprocal prime mass in fixed power bands](experiments/PrimeDyadicReciprocalMass.lean): disjoint dyadic shells give a uniform positive mass using weak PNT; a step toward the smooth repair supply, not a full lifting theorem.

- [Prime-band product mass and smooth supply](experiments/PrimeBandProductMass.lean): reciprocal mass multiplies across disjoint bands, with a quantitative cofactor-rounding bound and a verified transfer to the count of smooth, parity-compatible multipliers under explicit hypotheses.

- [Uniform two-band smooth supply](experiments/TwoBandSmoothSupply.lean): a positive-density supply of smooth multipliers of either parity, coprime to any prescribed odd prime, in sufficiently wide intervals; weak PNT supplies the prime bands. Protected repair application remains open.

- [Sparse Peng template color budget](experiments/PengSparseColorBudget.lean): graph independence controls the local color incidences, and residue spacing bounds fiber multiplicity. Necessary constraints, not an improved far-tail cutoff.

- [Arbitrary-scale buffered powersmooth supply](experiments/DyadicSmoothTransfer.lean): every sufficiently large endpoint supplies a uniform positive density of p-free, parity-compatible integers with bounded prime powers in fixed-relative-width intervals. Exact repair still open.

- [Cube-root powersmooth supply](experiments/ThirdPowerSmoothTransfer.lean): positive density of parity-compatible, p-free multipliers at arbitrary scales with maximum prime powers at cube-root scale, via three disjoint prime bands. Protected repair remains open.

- [Croot-style buffer threshold](experiments/CrootBufferThreshold.lean): exact sufficient inequality for protecting high prime-power layers using cube-root smooth supply and small cofactors; polynomial slack above the quarter-power boundary suffices. Ordinary-prime contacts remain open.

- [Arbitrarily many prime bands](experiments/ManyBandProductSupply.lean): recursive mass and product-geometry theorems with a conditional supply transfer; concrete exponent designs remain to be chosen.

- [Indexed exponent-band design](experiments/IndexedBandDesign.lean): explicit separated bands for any fixed exponent parameter, with positive exponent slack and uniform product reciprocal mass. Supply transfer remains unfinished.

- [General indexed ordinary-smooth supply](experiments/IndexedBandGeometry.lean): actual positive-density supply for arbitrary fixed root thresholds at dyadic scales, with explicit interval width. Full prime-power pruning and arbitrary-endpoint transfer remain open.

- [Arbitrary fixed-root powersmooth supply](experiments/GeneralRootSmoothTransfer.lean): positive density in every sufficiently large fixed-relative-width interval, all maximal prime powers bounded by an arbitrary fixed root scale; uniform in prescribed odd prime and parity. Protected repair remains open.

- [General protected-layer buffer](experiments/GeneralLayerBuffer.lean): any fixed positive layer exponent admits a sufficiently deep powersmooth supply and physical buffer margin, including odd multipliers for the dyadic layer. Contact and exact-sum constraints remain open.

Window 1130 passed staged Lean 4.37.1 checks. The [weighted Peng template budget](experiments/PengWeightedColorBudget.lean) proves a necessary width-height tradeoff for sparse contact graphs, summing valuation-dependent capacities; it does not improve the far-tail cutoff.

Windows 1131–1133 passed staged Lean 4.37.1 checks. The [Selberg sieve coordinate and error bound](experiments/SelbergOptimalCoordinates.lean) extends Mathlib's diagonal identity using classical Möbius inversion, attaining the reciprocal main term with explicit weights and a uniform remainder budget. The prime-contact application still needs the arithmetic progression estimates.

Windows 1134–1135 passed staged Lean 4.37.1 checks. The [finite Selberg progression bound](experiments/SelbergProgression.lean) controls prime values by a reciprocal-totient sum and explicit level error. A uniform logarithmic lower bound for that sum remains to be applied to ordinary-prime contacts.

Window 1136 passed staged Lean 4.37.1 checks. The [uniform logarithmic prime progression estimate](experiments/SelbergOddSquarefree.lean) obtains an explicit bound 81X/k for X≥2^(8k), k≥32, with the contact slope's coprimality structure. The aggregate ordinary-contact bound remains to be proved.

Windows 1137–1139 passed staged Lean 4.37.1 checks. The [ordinary-prime contact aggregation theorem](experiments/OrdinaryContactProgression.lean) proves a relative loss bound over both signs and all small cofactors for the actual two-prime slope. The scale and repair-supply integration remains open.

Windows 1140–1142 passed staged Lean 4.37.1 checks. The [joint contact scale](experiments/JointContactPolylogScale.lean) combines the two prime-neighbor loss estimates and proves a density retention theorem without independence. The physical smooth supply and arithmetic repair integration remain open.

Windows 1143–1146 passed staged Lean 4.37.1 checks. The [protected smooth supply](experiments/ContactProtectedSmoothSupply.lean) and [common multiplier column theorem](experiments/ProtectedColumnDensity.lean) combine smoothness, both contact bounds, and averaging over prime columns. Their scale hypotheses remain explicit; exact-sum construction is open.

Windows 1147–1149 passed staged Lean 4.37.1 checks. The [actual protected prime-power residue pool](experiments/ProtectedPrimeTargetCoverage.lean) combines weak PNT, shared multiplier protection, and the Fourier criterion to realize every row residue under explicit scale assumptions. It does not yet settle exact gap-two repair or the conjecture.

Windows 1150–1151 passed staged Lean checks. [Physical protected residue supply](experiments/ProtectedPhysicalResidueSupply.lean) places the previously constructed actual prime columns strictly within the original denominator interval, with prescribed parity, exact valuation, protected neighbors and lower cofactor powers, and complete inverse-cofactor residue coverage for odd prime-power rows under explicit scale conditions. Starting-pattern compatibility, short rows and exact mass remain open.

Windows 1152–1153 passed staged Lean checks. [Uniform physical residue rows](experiments/UniformPhysicalResidueRows.lean) proves the protected physical pool supply at any fixed positive power lower layer and sufficiently large fixed polylogarithmic separation from the endpoint. [The endpoint mass bound](experiments/PhysicalEndpointMass.lean) proves the required endpoint ratio for any sum-one subset at M≥50. [Peng's finite pair correction](experiments/PengFiniteMomentBarrier.lean) cannot alone overcome the classical distribution level under its stated occupancy bound. The short-row, starting-pattern and exact-sum challenges remain open.

Windows 1154–1155 passed staged Lean checks. [Uniform physical residue rows for all primes](experiments/UniformPhysicalResidueRowsAll.lean) includes the dyadic row with odd multiplier and even physical sites. [Short-row baseline protection](experiments/ProtectedShortRowBaseline.lean) proves both neighbors of all such protected sites remain selected when omissions are confined to short rows, so even repairs preserve the gap rule jointly. Establishing the baseline, the untreated layers, and exact mass remains open.

Windows 1156–1157 passed staged Lean checks. [Physical LCM sweep from columns](experiments/PhysicalLCMSweepFromColumns.lean) connects the actual protected prime-power columns to normalized universal-LCM numerator digits, proves pairwise disjointness and descending preservation of earlier digits, and verifies joint gap-preserving correction conditional on the compatible baseline and initial-prefix arithmetic. Short-row feasibility, unhandled layers and exact mass remain open.

Windows 1158–1159 passed staged Lean checks. [Threshold lifting](experiments/ThresholdLifting.lean), inspired by Rosa's high-congruence formulation, verifies that a passing high test yields the required short-row baseline and automatic prefix arithmetic; given the actual protected pools throughout a band it lifts the congruence to the lower cutoff. No initial passing assignment for 1 or exact rational mass is asserted.

Windows 1160–1161 passed staged Lean checks. [Unordered threshold lifting](experiments/ThresholdLiftingUnordered.lean) constructs the complete descending layer family internally. [Localized intermediate-row contact accounting](experiments/MaximalBandFailureCharge.lean) charges actual relevant holes rather than every possible cofactor; each hole can block at most two distinct sites. [Maximal-mask missing residue](experiments/MediumRowZeroFree.lean) is a structural restriction for disjoint support rows. Quantitative medium-row supply and exact mass remain open.

Window 1162 passed staged Lean checks. [Uniform omitted-prime-column density](experiments/PrimeHoleUniformDensity.lean) proves a vanishing relative size for zero-sum-free subsets of the polynomial-scale prime columns under the stated modulus bounds, using the previously checked Fourier coverage theorem. [Scalar zero-free transfer](experiments/PrimeHoleZeroFreeScalar.lean) connects this arithmetic restriction to maximal masks under disjoint row support. It does not bound all holes or settle medium-row supply or exact mass.

Windows 1163–1164 passed staged Lean checks. [Actual high-quotient product omission density](experiments/HighQuotientProductDensity.lean) combines scalar normalization, automatic high-row disjointness, maximal-mask zero-free columns and bounded product multiplicity. It obtains vanishing relative omitted-site density in the stated represented product families at polynomial cofactor heights, conditional on passing high congruence. A global contact/supply bound and exact mass remain unresolved.

Window 1166 adds a variable-band Fourier omission bound, uniform over fixed polynomial scales, and a bounded-multiplicity aggregation across disjoint prime bands with different multiplier pools. Under explicit supply counts, logarithmically many bands yield positive proportional represented supply. The high quotient omission bound is now verified across such families; neither universal coverage nor exact mass follows yet. [Staged replay](experiments/MultiBandPositiveSupply-REPLAY.md).

Window 1167 realizes the multiband supply in actual denominator geometry, including parity and coprimality. Explicit disjoint dyadic prime bands give positive proportional selected supply under the stated intermediate high-row height and precision conditions. A separate bound counts all omitted products with a column prime in these bands (not just rectangular sub-pools), with relative density tending to zero at any cofactor height under the precision condition. Remaining products and the exact sum are still open. [Staged replay](experiments/ActualMultiBandDensity-REPLAY.md).

Window 1169 combines classical Turán variance counting, a wide polynomial prime-band reciprocal mass bound, and the high-quotient Fourier estimate. Under explicit height and quotient precision cutoffs, the fraction of *all* omitted exact-valuation sites in a high prime-power row is arbitrarily small, rather than just sites divisible by a chosen column prime. This is a conditional all-scale structural result; short or low-precision rows, initial compatibility and exact sum remain open. [Staged replay](experiments/ActualWideRowOmission-REPLAY.md).

Window 1170 proves a global sparse-high-mask lifting theorem: if a gap-safe high-congruence passing mask exists, there is also one with at most M/R omissions for every fixed R at sufficiently large scale above the specified power-separated cutoff. The proof aggregates all ordinary-prime rows, controls short rows and proper powers, and restores inactive sites by maximality. It does not prove the initial feasibility condition or exact reciprocal sum. [Staged replay](experiments/HighMaskSparseLift-REPLAY.md).

Window 1172 combines the sparse high-mask lift with an actual positive-density gap-safe even powersmooth reserve. Arbitrary subsets can be deleted while preserving high congruence. Under explicit relative width, endpoint and cutoff conditions, initial high feasibility alone yields a mass interval of fixed width near the full harmonic sum, and in a narrow harmonic strip above one it yields a high-pass gap-safe sum in [1,1+1/a]. This is not exact equality; initial feasibility and complementary grid resolution remain open. [Staged replay](experiments/SparseHighTargetOne-REPLAY.md).

Window 1173 obtains quadratic reciprocal-mass resolution from actual dense safe reserves: disjoint bounded-distance pairs refine coarse deletion error to K/a² on a fixed-width shifted interval, preserving the original gap geometry and high arithmetic test. Initial high feasibility, target placement within that shifted interval and exact complementary-grid resolution remain open. [Staged replay](experiments/SparseHighFineMass-REPLAY.md).

Window 1174 places one within the quadratic mass-resolution interval under the stated fixed harmonic excess and initial high-pass feasibility conditions. It also verifies second finite differences, dense disjoint four-site equal-gap supply, and compatible crossed-deletion switches, giving the ingredients for cubic precision. No cubic target theorem or exact solution is claimed. [Staged replay](experiments/SparseHighQuadraticOne-REPLAY.md).

W1175 and W1176 join new plus/minus certificates, extending the continuous range. [Cubic target theorem](experiments/SparseHighCubicOne.lean): under the stated initial high compatibility and scale/interval assumptions, three disjoint correction reserves give a gap-safe high-compatible mass within K/a³ above 1. The four-site equal-gap corrections have verified capacity and preserve all protected arithmetic checks. Exact equality and initial compatibility remain open; all new modules passed staged Lean 4.37.1 checks with standard axioms only.

W1177: [nested prime-digit pair repair](experiments/PairRepairNestedDigitMass.lean) controls both exact modular arithmetic and reciprocal mass. A sufficiently large disjoint protected reserve of nonzero normalized switches covers any prime digit, preserving earlier divisibility from the baseline and with mass shift at most K·|E|/a², at fixed deletion count. [Mixed-layer switches](experiments/MixedPairDigit.lean) work even for p=2, whereas equal-layer dyadic switches provably cannot repair their next digit. Existence of sufficient jointly protected pairs and exact residual equality remains open.

W1178–W1179: [simultaneous pair sweep](experiments/PrimeBandPairSweep.lean) clears an entire ordered prime-power band with fixed omission count and bounded mass change. [Exact target bridge](experiments/PrimeBandPairExact.lean) gives conditional exact equality if the residual grid and baseline satisfy explicit inequalities. The [supply barrier](experiments/PairSupplyCapacityBarrier.lean) shows the linear pair-count criterion requires (p−1)p^j ≤ M, so cannot handle some large prime rows. Initial high compatibility, joint supply and the grid conditions remain unproved together. All checks are staged Lean 4.37.1 with standard axioms only.

W1180: [mixed-layer Fourier coverage](experiments/MixedPrimeColumnPairCoverage.lean) transfers Croot-inspired inverse-prime coverage to binary pair choices, removing the linear p−1 supply assumption from the [conditional exact-grid bridge](experiments/PrimeBandPairExactMenu.lean). Sorting and close partner disjointness are verified, but sufficient globally protected partners and all exact-grid hypotheses remain unproved together.

W1181: [dyadic partner Fourier menu](experiments/DyadicPartnerFourierMenu.lean) constructs actual close, even lower-layer partners on a powers-of-two grid under explicit scale and exception-budget conditions. Each destroyed local window costs H distinct unusable sites; the surviving disjoint choices give Fourier coverage. Global protected placement and the exact target remain open.

W1183–W1184: [prime dyadic partner contact](experiments/PrimeDyadicPartnerContact.lean) shows that odd-prime quotients on the dyadic partner grid permit the earlier two-prime-slope contact sieve. [Common partner contact budget](experiments/CommonPartnerContactBudget.lean) combines four exclusion budgets at one shared multiplier. Short-window prime supply and global placement remain open.

W1185–W1186 extend the joined finite range. `SelbergManyPrimeDensity.lean` generalizes the contact sieve to arbitrary sets of odd prime factors with reciprocal mass at most 1/4; `RoughPartnerBudget.lean` proves actual composite-or-prime partner supply in sufficiently long progressions 1 mod 210. Aggregate cross-layer contact and matching, and exact sum, remain unresolved.

W1187–W1188 extend the finite range; the rough dyadic partner construction and the full ordinary/proper-power contact loss now pass Lean under explicit scale conditions (`RoughPartnerBothContacts.lean` and its dependencies). Proper powers are counted using only the dyadic factor, avoiding an explosion of root counts over the composite slope. Cross-layer disjointness and exact sum remain open.

W1189–W1190 extend the joined range. `RoughFamilyFourierMenu.lean` connects rough partner supply, actual interval contact bounds, common multiplier averaging, pair disjointness within a row, and exact Fourier residue coverage under explicit hypotheses. Individual partner choices and the shared multiplier are conclusions. Global matching, starting compatibility, and exact sum remain open.

W1191–W1192 extend the joined range. `RoughUniformGeometry.lean` constructs a fourth-root rough partner window and the physical multiplier band, and discharges the ordinary and proper-power sieve parameters using explicit size inequalities. Smooth supply and matching across different layers still need to be assembled.

W1193–W1194 extend the joined range. `RoughSupplyAssembly.lean` assembles actual prime-column and smooth multiplier supply, physical rough partner geometry, ordinary/proper-power contacts, and next-digit Fourier coverage for odd active primes under explicit ambient scale inequalities. Global cross-row matching, the dyadic active prime, starting compatibility and exact sum remain open.

W1197 extends the joined finite range. `RoughAmbientMenu.lean` proves the earlier ambient-scale requirements follow for separated intermediate exponential bands of odd prime powers with sufficiently large base primes. It is an all-scale local supply theorem for those bands, not a solution to the conjecture; cross-row matching, smaller/larger rows, starting compatibility and exact sum remain open.

W1198–W1199 extend the finite range. `SmallPrimeAmbientMenu.lean` and its dependencies supply actual protected mixed-layer pairs for smaller base primes, including 2, in separated intermediate bands, using Cauchy–Davenport instead of the large-base Fourier criterion. The remaining base-prime-size gap, cross-layer matching, starting compatibility and exact sum are open.

**W1200 structural result:** [AllPrimeAmbientMenu](experiments/AllPrimeAmbientMenu.lean) combines the large-prime Fourier and wider small-prime linear menus, covering every prime base in the separated intermediate scale band with protected local pairs and complete next-digit coverage. The global matching and exact-sum problems remain open. See [replay notes](experiments/AllPrimeAmbientMenu-REPLAY.md).

**W1201 structural result:** [ForbiddenPairBudget](experiments/ForbiddenPairBudget.lean) proves that previous denominator sites can be avoided at a quantitative cost in the multiplier supply. The [linear](experiments/SmallPrimeRoughAvoid.lean) and [Fourier](experiments/LargePrimeRoughAvoid.lean) local menus retain complete residue coverage under the strengthened budget, with exact active valuation and displacement bounds. Global allocation is still open. [Replay notes](experiments/ForbiddenPairBudget-REPLAY.md).

**W1203 structural result:** [AllPrimeAmbientAvoid](experiments/AllPrimeAmbientAvoid.lean) establishes full next-digit menus avoiding any polynomially sized forbidden set on separated intermediate scales, with actual prime and multiplier supply, exact active valuation, and lower partners. Allocation across exponentially many rows remains open. [Replay notes](experiments/AllPrimeAmbientAvoid-REPLAY.md).

**W1205 structural result:** [AllLowerBandMenus](experiments/AllLowerBandMenus.lean) verifies simultaneous disjoint protected menu allocation for all prime-power rows of a separated band below the square-root scale, using an exponential forbidden-site budget and a finite greedy allocation theorem. Upper layers, global digit repair and exact equality remain open. [Replay notes](experiments/AllLowerBandMenus-REPLAY.md).

**W1206 structural result:** [AllLowerBandMenusLayer](experiments/AllLowerBandMenusLayer.lean) establishes exact active-layer uniqueness in the simultaneous lower-band menu allocation. [LayerPairTriangular](experiments/LayerPairTriangular.lean) verifies that strictly lower prime-power row switches preserve every higher digit. Starting orientations, upper rows and exact equality remain open. [Replay notes](experiments/AllLowerBandMenusLayer-REPLAY.md).

**W1208 structural result:** [LowerBandSweepAssembly](experiments/LowerBandSweepAssembly.lean) verifies the full lower-band arithmetic repair with actual simultaneous protected pairs and a restored gap-safe baseline. It assumes high compatibility and short-cofactor high holes; exact mass remains open. [Replay notes](experiments/LowerBandSweepAssembly-REPLAY.md).

**W1210 structural result:** [SparseLowerBandSweep](experiments/SparseLowerBandSweep.lean) proves a conditional repair avoiding arbitrary sparse holes. However [SparseStartImpossible](experiments/SparseStartImpossible.lean) proves that high compatibility forces too many prime holes for that global sparsity hypothesis. This identifies a rigorous obstruction to this shortcut; local structured contact control remains necessary. [Replay notes](experiments/SparseLowerBandSweep-REPLAY.md).

**W1211 structural result:** [ExceptionalLowerBandSweep](experiments/ExceptionalLowerBandSweep.lean) reserves only long-cofactor high omissions rather than all holes; [SlopedForbiddenBudget](experiments/SlopedForbiddenBudget.lean) counts only sites on a relevant slope and [DescendingCarrierCollision](experiments/DescendingCarrierCollision.lean) proves that higher active sites cannot collide with lower pairs. Exceptional-size and partner allocation bounds remain open. [Replay notes](experiments/ExceptionalLowerBandSweep-REPLAY.md).

**W1213 structural result:** [AllOddPrimeTaggedMenu](experiments/AllOddPrimeTaggedMenu.lean) supplies protected local menus for odd prime rows with exact two-adic active and partner tags, reducing forbidden-site budgets to the relevant tag classes. Distinct tags are disjoint automatically. Same-tag allocation and dyadic row coordination remain open. [Replay notes](experiments/AllOddPrimeTaggedMenu-REPLAY.md).

Window 1214 also checks a packing obstruction for the square-root dyadic tag construction (above the two-thirds exponent) and a replacement composite-modulus proper-power contact bound, with vanishing relative loss under explicit exponential pool-size conditions. See [replay notes](experiments/CompositeContactAsymptotic-REPLAY.md). This removes a requirement for a large dyadic factor in that contact estimate, not the global matching or exact-sum problem.

Window 1215 supplies actual smaller-tag protected pairs for every odd prime base, conditional on the stated separated scale and forbidden-site budget. The common tag is r+1 rather than the square-root tag, and complete next-digit coverage survives. Also formalized Li and Zhang's rational-grid addition lemma (arXiv:2612.04037, Lemma 4.1) for signed correction intervals. See [replay notes](experiments/AllOddPrimeSmallTagMenu-REPLAY.md). Global matching, initial compatibility and exact mass remain open.

Window 1217 verifies simultaneous disjoint protected repair menus for all odd prime-power rows in any fixed power-separated intermediate band, no longer restricted below the square-root scale. Ascending rank allocation eliminates active collisions; wide rough quotient choices and divisor-incidence averaging handle partner collisions. [Replay notes](experiments/AllOddBandAscendingAllocation-REPLAY.md). The power-of-two rows, compatible initial pattern, and exact mass are not yet resolved.

Window 1218 extends the simultaneous repair allocation to all prime powers, including the powers of two. The reserved-site version and conditional separated-band digit sweep pass Lean without the previous square-root restriction, subject to their initial high compatibility and exceptional-hole incidence budgets. See [replay notes](experiments/ExceptionalSeparatedSweep-REPLAY.md). Exact mass and unconditional starting compatibility remain open.

W1219 and W1220 extend the continuous finite exclusion by two prime-power certificates. The [sharp grid addition theorem](experiments/SharpGridMerge.lean), adapting Li–Zhang's grid merger via the classical two-generator Frobenius conductor, proves optimal endpoint trim for two complete translated arithmetic grids. An [actual seven-switch fixture](experiments/JointSwitchGridSparsity.lean) has 128 distinct masses but not even two consecutive grid points; thus grid membership is insufficient for exact-sum coverage. Both are Lean-checked; full conjecture remains open.

W1221–W1222 provide two further contiguous prime-power exclusions. The [protected complete-grid theorem](experiments/ProtectedCompleteGrid.lean) now transfers sharp grid merging to actual gap-safe protected pair choices preserving high-prime constraints. The [100–730 fixture](experiments/ProtectedCompleteGridFixture.lean) realizes 24 consecutive exact corrections from ten independent pairs. The [factor-pair parametrization](experiments/ReciprocalPairDivisorParam.lean) helps generate repeated reciprocal increments; all checked in Lean. Exact target equality and uniform large-scale supply remain open.

W1223 extends the finite bound. The [scaled equal-increment packing](experiments/EqualIncrementIntegerPacking.lean) gives arbitrarily many disjoint even pairs of identical reciprocal increment at suitable scales; [smooth protection](experiments/EqualIncrementSmoothPacking.lean) controls their maximal prime powers. A complementary [divisor-count bound](experiments/EqualIncrementSparseObstruction.lean) shows that a single increment family has vanishing total correction width at large scales. Mixed step lengths and actual mask availability remain necessary. All are Lean-checked.

W1225–W1226 extend continuous coverage. [Mixed-step coverage](experiments/MixedRadixProtectedPairs.lean) combines independent protected pairs with varied weights, preserving the high arithmetic checks and gap rule. The [22-pair fixture](experiments/MixedRadixProtectedFixture.lean) proves 1,441 consecutive exact corrections on a 1/48048 grid without enumerating millions of masks. General digit ladders and coarse-grid refinement also pass Lean. Actual starting compatibility and sufficient fine-grid supply remain open.

W1227 extends the finite frontier. [Protected packet choices](experiments/ProtectedPacketRadix.lean) combine several sites into each switch, yielding a [verified 87-point correction run](experiments/ProtectedPacketFixture.lean) at spacing 1/14414400, 300 times finer than the preceding 22-pair grid and finer than any single positive pair increment in this interval. The Peng discrete occupancy audit is also verified; it does not improve the far-tail cutoff. Uniform supply, compatibility and exact target remain open.

W1228 crosses 10^3479. The [mixed packet bridge](experiments/MixedPacketBridgeCard.lean) achieves 63,351 consecutive exact correction points on a 1/21621600 grid from 19 packets, fixing cardinality at 585 and preserving high congruence and gap safety. It starts below the single-pair increment floor and then incorporates ordinary pair switches. General equal-cardinality packet coverage is verified. No solution of the exact target or uniform availability is asserted.

W1229–W1230 extend the verified bound. [Exact grid target](experiments/ProtectedPacketMassBracket.lean) verifies the arithmetic membership and interval-bracketing condition needed to extract an exact correction. It does not assert that the target is on a supplied grid.

The larger [mixed packet bridge](experiments/LargeMixedPacketBridge.lean) now verifies 503,955 consecutive exact correction points at spacing 1/43243200, fixed cardinality 1130, in [200,1400] with cutoff 1200. The proof avoids memory-intensive cleared sums by checking each retained denominator divides the smaller LCM, and splits geometry, arithmetic and packet checks. The exact target 1 and all-scale availability remain open; W1230 remains the continuous bound.

W1231–W1232 extend the verified continuous bound. The [shifted baseline bracket](experiments/TargetGridBracketFixture.lean) straddles 1, but a [unique prime-carrier obstruction](experiments/TargetGridNoExact.lean) proves that integer corrections on its chosen grid cannot reach 1. Packet menu, geometry and high-congruence checks passed separately; the combined transfer is not yet verified. The full conjecture remains open.

Windows 1233–1234 passed staged Lean 4.37.1. The [complete target-grid transfer](experiments/TargetGridExact.lean) proves all 4,525 grid points are realized by actual gap-safe subsets of [150,730] preserving the high arithmetic test; the earlier obstruction at prime 367 excludes exactly 1 on this grid. [Replay](experiments/TargetGridTransfer-REPLAY.md).

Windows 1235–1236 passed staged Lean verification. The [prime-pole repair](experiments/TargetGridPoleRepairExact.lean) preserves the full 4,525-point gap-safe grid and target bracket while excluding all multiples of 367. Other prime obstructions remain; no claim of exact equality. [Replay](experiments/TargetGridPoleRepair-REPLAY.md).

Windows 1237–1240 passed staged Lean verification. The [half-scale all-power grid](experiments/AllPoleGridStrength.lean) realizes 183 exact rational values bracketing 1 with every denominator's prime powers at most 365 in [150,730]. This removes every upper-half prime-power carrier but not lower prime obstructions. [Replay](experiments/AllPoleGrid-REPLAY.md).

Windows 1242–1243 passed staged Lean verification. The larger [350,1600] half-scale target-grid experiment now has checked geometry and [high arithmetic](experiments/LargePoleGridHighFast.lean); final grid coverage is not yet claimed.

Window 1244 passed staged Lean verification, as did [the complete larger grid](experiments/LargePoleGridStrength.lean): 21,078 consecutive exact rational sums from gap-safe subsets of [350,1600], each denominator's prime powers at most 800. The target bracket also passed Lean; no exact sum-one claim. [Replay](experiments/LargePoleGrid-REPLAY.md).

Windows 1245–1246 passed staged Lean verification. A [replacement baseline](experiments/MultiPoleRepairData.lean) preserves the upper-half arithmetic test while targeting 13 singleton lower prime carriers; the geometry and full grid transfer now passed, excluding every multiple of all 13 primes while preserving 21,078 exact grid values. The target bracket is still checking. [Grid proof](experiments/MultiPoleRepairOmissions.lean).

Window 1248 passed staged Lean verification. Rebuilding the lower-prime grid jointly with seven additional prime omissions yielded a candidate 10,378-point grid on [350,1600]. The new baseline high arithmetic is Lean-checked ([proof](experiments/RebuiltGridHigh.lean)); the geometry and protected sites also passed Lean. The full grid and target bracket remain pending.

The rebuilt 16-packet grid now has a checked exact transfer and excludes every multiple of the 20 designated primes: [RebuiltGridOmissions.lean](experiments/RebuiltGridOmissions.lean). All 10,378 points are gap-safe, with prime powers at most 800; this does not establish exact sum 1.

The two residual sites 547 and 1094 in the rebuilt grid baseline are verified in [RebuiltGridSites.lean](experiments/RebuiltGridSites.lean). The obstruction proof is still under investigation. [RebuiltGridBracketFast.lean](experiments/RebuiltGridBracketFast.lean) verifies that the full grid interval strictly brackets 1, using 13 small floor-sum checks. This does not prove that 1 belongs to the grid.

A fresh audit of Peng's Lemma 2.2 gives [the exact CRT compatibility test for shared edge factors](experiments/PengSharedEdgeCRT.lean) and [a three-edge extension](experiments/PengSharedEdgeTriple.lean); this removes an unnecessary local collision avoidance assumption but does not improve the full analytic cutoff.

The [generic grid contact logic](experiments/PrimeGridContactLogic.lean) transfers two conditional omission facts into an obstruction to the grid condition across adjacent sites. A dependency-light replay of the existing pole lemmas now verifies the arithmetic instantiation: [the interval grid obstruction](experiments/CompactIntervalGridObstruction.lean) forbids all targets with denominator dividing 4324320 on [350,1600], and [the prime disjunction](experiments/CompactPrimeGridDisjunction.lean) shows every gap-safe sum there has reduced denominator divisible by 1093 or 547. This is finite, not an all-scale exclusion.

The [prime-disjoint contact product theorem](experiments/CompactPrimeFactorProduct.lean), inspired by Chen's exceptional-numerator prime-budget argument, now multiplies the smaller prime in each disjoint contact pair to lower-bound the reduced denominator. [The 47-contact fixture](experiments/Compact47ContactFixture.lean) is now verified: every gap-safe reciprocal sum spanning [350,1600] has reduced denominator at least 4.5179 × 10^123. This finite result uses 94 distinct primes.

**Protected four-site repair (W1283).** [Exact menu](experiments/CompactFourSiteRepair.lean) and [high-prime preservation](experiments/CompactFourSiteProtection.lean) verify a conditional 13² correction with only four adjustable sites in the interval 350–1600, preserving every previously satisfied prime-power constraint with base ≥48. Initial compatibility and exact sum remain open. [Replay notes](experiments/CompactFourSiteProtection-REPLAY.md).

**Joint protected menus (W1284).** [General join](experiments/CompactJointMenus.lean) and [three-row fixture](experiments/CompactJointMenuFixture.lean) show that 14 protected sites suffice to clear 13², 17², and 19² simultaneously under the stated starting conditions, without disturbing each other's residues or breaking the gap rule. [Replay](experiments/CompactJointMenuFixture-REPLAY.md).

**Seven protected menus (W1285).** [Seven-row construction](experiments/CompactSevenMenus.lean) and [protection theorem](experiments/CompactSevenProtection.lean) jointly clear seven prime squares using 38 sites, preserving previously satisfied large-prime powers, under the explicit starting conditions. [Replay](experiments/CompactSevenProtection-REPLAY.md).

**Top-digit repair and coupled menus (W1286).** [Full 13-square repair](experiments/CompactTopDigitRepair.lean) removes one initial divisibility assumption. [Single-edge geometry and coupled residue count](experiments/CompactCoupledTop.lean) show that a 26-site pool has one adjacency, leaving 144 of 169 independently possible pairs of top residues. [Replay](experiments/CompactTopDigitRepair-REPLAY.md).

**Coupled digit lift (W1287).** [Conditional joint lift](experiments/CompactCoupledLift.lean) clears all three prime squares without an initial divisibility premise, given the actual feasible upper-digit pair and protected geometry. [Replay](experiments/CompactCoupledLift-REPLAY.md).

**Full three-row modular coverage (W1288).** [33-site wider construction](experiments/CompactFullThreeRows.lean) removes the prior arithmetic assumptions for the three prime squares; [existence theorem](experiments/CompactFullThreeWitness.lean) starts from the full interval and preserves the gap rule. This is not an exact sum-one witness. [Replay](experiments/CompactFullThreeRows-REPLAY.md).

**Complete multi-layer menus (W1289).** [Arbitrary-exponent joint repair](experiments/CompactCompleteLayerMenu.lean) and [actual denominator transfer](experiments/CompactActualMenuLayers.lean) lift the exact local digit menus to any number of prime-power rows without a starting divisibility condition, assuming protected geometry, disjointness and complete residue coverage. [Replay](experiments/CompactCompleteLayerMenu-REPLAY.md).

**Cofactor digit menus (W1292).** [Cofactor transfer](experiments/CompactCofactorMenu.lean), [actual lift](experiments/CompactCofactorActualLift.lean), [four-row fixture](experiments/CompactFourCofactorFixture.lean) and [partial existence theorem](experiments/CompactFourCofactorWitness.lean) clear four prime squares without explicitly calculating the large interval LCM. [Replay](experiments/CompactFourCofactorFixture-REPLAY.md).

**Symbolic fixed-prime repair (W1293).** [Even cofactor supply](experiments/CompactEvenMenuSupply.lean), [full fixed-prime repair](experiments/CompactEvenMenuRepair.lean) and [large endpoint](experiments/CompactEvenMenuEndpoint.lean) clear all powers of 13, 17, 19 and 23 under explicit endpoint conditions. A concrete 130-digit endpoint checks without expanding its interval. Arbitrarily large endpoint recurrence remains pending. [Replay](experiments/CompactEvenMenuSupply-REPLAY.md).

**Arbitrarily large four-prime modular feasibility (W1295).** Finite pigeonhole on normalized multiplicative power bins proves that the endpoint conditions for 13, 17, 19 and 23 recur unboundedly. `CompactEvenRecurrence.even_arbitrarily_large` (namespace `Erdos287.FreeLayerLift`) constructs a gap-safe set with those four full prime-power divisibility constraints at some endpoint beyond any specified bound. This does not enforce the other prime constraints or reciprocal sum 1. [Proof](experiments/CompactEvenRecurrence.lean) · [Replay](experiments/CompactEvenRecurrence-REPLAY.md).

**Unbounded 25-prime feasibility (W1297).** The earlier four-prime construction extends to every prime from 13 through 113. Twenty-five complete inverse-cofactor menus are jointly cross-coprime and even. The recurrence theorem works beyond any prescribed endpoint bound. [Proof](experiments/CompactExpandedRecurrence.lean) · [Replay](experiments/CompactExpandedRecurrence-REPLAY.md). This does not establish exact sum 1 or the remaining prime constraints.

**Bounded-ratio row supply (W1298).** At endpoints in the prescribed power bands, every digit of the four fixed primes has a full-residue menu of at most six even protected sites strictly inside the interval from ceil(B/5) to B. Finite menus plus periodic CRT shifts give uniform supply. The full repair and mass approximation are still open. [Proof](experiments/CompactBoundedSites.lean) · [Replay](experiments/CompactBoundedSites-REPLAY.md).

**Bounded-ratio conditional mass repair (December 29).** The four prime-power menus now join into an exact simultaneous repair; the pool has at most six sites per digit. Under two explicit mass inequalities for the initial interval, greedy selection and the repair yield a gap-safe list with all four full divisibility constraints and mass error at most (1+6 sum of exponents)/ceil(B/5). The two mass inequalities are not yet formally discharged. [Proof](experiments/CompactBoundedNearOne.lean) · [Replay](experiments/CompactBoundedNearOne-REPLAY.md).

**Unconditional bounded-ratio near-one family (December 29).** For every N there is an endpoint B>N and a gap-safe list in [ceil(B/5),B] with reciprocal mass within 1/(N+1) of one, whose LCM-normalized numerator satisfies all four full prime-power divisibilities (13,17,19,23). The initial mass inequalities are now proved using rational subdivision bounds. This is partial modular feasibility and approximation, not exact equality. [Proof](experiments/CompactBoundedUnconditional.lean) · [Replay](experiments/CompactBoundedUnconditional-REPLAY.md).

**Unconditional 25-prime near-one family (W1300).** A dyadic smooth multiplier scales the checked 25 top menus into the narrow interval. Lean proves that for every N, some B>N and a gap-safe list in [ceil(B/5),B] satisfy all 25 full prime-power divisibilities for primes 13 through 113, with reciprocal sum within 1/(N+1) of one. This neither ensures exact equality nor controls all primes. [Proof](experiments/CompactExpandedUnconditional.lean) · [Replay](experiments/CompactExpandedUnconditional-REPLAY.md).

**Arbitrary finite menu families (W1302).** The narrow-band near-one construction now works for any finite family of primes with certified cross-coprime even top menus covering the inverse-residue subset sums. The number of primes and menu-cardinality cap are parameters, not fixed constants. Proving such menu supply for arbitrary or growing prime sets and achieving exact equality remain open. [Proof](experiments/CompactGenericUnconditional.lean) · [Replay](experiments/CompactGenericUnconditional-REPLAY.md).

**Unbounded number of cleared primes (W1303).** Fourier concentration plus distinct inverse residues certifies a sparse progression menu at every sufficiently large new prime. Infinitude of primes permits extending any certified family. For every n and N, there is a gap-safe list on a bounded-ratio interval with B>N, mass within 1/(N+1) of one, and full prime-power divisibility for a family of 25+n primes containing the original 25. The new primes may be sparse; this neither clears every prime below a growing cutoff nor proves exact equality. [Proof](experiments/CompactSparseUnbounded.lean) · [Replay](experiments/CompactSparseUnbounded-REPLAY.md).

Windows 1304–1305 passed staged Lean checks. The [whole-prime-band theorem](experiments/CompactSparseBandUnbounded.lean) extends the sparse-prime construction to every prime in [10x,11x] for every sufficiently large fixed x, retaining all previous targets, with the quantitative count |P| log(11x) ≥ x/2. For arbitrarily large endpoints A it clears all target prime-powers while producing gap-safe reciprocal sums arbitrarily close to 1. This does not control every prime up to A or prove exact equality.

Windows 1306–1307 passed staged Lean checks. The [fixed reserve construction](experiments/CompactOrdinalPrimeReserve-REPLAY.md) verifies a cubic inverse-residue coverage threshold, compatible menus for arbitrary nonreserve prime targets conditional on supply, and explicit counts for a sparse ordinal prime reserve. The remaining analytic supply estimate and exact equality are open.

Windows 1308–1309 passed staged Lean checks. The [fixed density-one target theorem](experiments/CompactDensityOneTargets.lean) proves that the reserve prime set has relative density zero among primes, and every finite initial segment of the fixed complementary target set can be cleared simultaneously, retaining gap safety and arbitrarily small mass error. This does not clear a density-one fraction up to the constructed denominator endpoint, and exact equality remains open.

Windows 1310–1311 passed staged Lean checks. [Effective recurrence and rational denominator results](experiments/CompactEffectiveNearOne-REPLAY.md) give a single convergent sequence whose reduced denominators eventually avoid every fixed density-one target prime, and an explicit upper endpoint bound for each finite target menu family and approximation error. Exact equality remains open.

Windows 1312–1313 passed staged Lean checks. The [descending-prime theorem](experiments/CompactCofiniteTargets.lean) replaces the sparse reserve by ordered repair: there exists a fixed threshold X such that every finite set of primes from X upward can be cleared simultaneously, with gap safety and arbitrarily small mass error. The finitely many smaller primes, endpoint-scale coverage and exact equality remain open.

Windows 1314–1315 passed staged Lean checks. The [explicit dense menu theorem](experiments/CompactDenseExplicit.lean) gives complete inverse subset-sum coverage for every prime p≥2048 via two greedy majorities. Smaller-prime certificates are being checked separately.

Windows 1316–1317 passed staged Lean checks. The [all-prime-from-13 theorem](experiments/CompactAllPrime13.lean) clears every prime 13≤p≤H for each fixed finite H while maintaining gap safety and arbitrarily small mass error at arbitrarily large denominator endpoints. The five smaller primes, endpoint-scale coverage and exact equality remain open.

Window 1318 also extends [arbitrary finite prime targeting down to 7](experiments/CompactAllPrime7.lean), including every power of 7 and 11 at arbitrarily large aligned endpoints with reciprocal mass arbitrarily close to 1. See [replay notes](experiments/CompactAllPrime7-REPLAY.md). Exact equality and uniform coverage up to the endpoint remain unresolved.

Window 1320 also verifies [full local 3- and 5-row digit lifting](experiments/CompactTinyRowLift.lean), [mixed-parity protected-pool mass approximation](experiments/CompactMixedPoolNear.lean), and [period-aligned endpoints](experiments/CompactPeriodAlign.lean). This is not yet a joint all-prime construction or exact sum; see [replay notes](experiments/CompactTinyRowLift-REPLAY.md).

Window 1322 also proves [simultaneous full-precision coverage for every finite family of odd primes](experiments/CompactAllOddPrimes.lean), on arbitrarily large gap-safe denominator lists with reciprocal mass arbitrarily close to 1. See [replay notes](experiments/CompactAllOddPrimes-REPLAY.md). The dyadic constraint, uniform coverage up to the endpoint and exact equality remain unresolved.

After Window 1322, the [dyadic trim and conditional joint repair](experiments/CompactDyadicFullConditional.lean) passed Lean. Deleting the upper dyadic valuation layers permits a singleton menu for each remaining digit; the conditional theorem preserves all targeted odd-prime checks and near-one mass. The compatible odd-row supply and joint separation still need construction. [Replay notes](experiments/CompactDyadicFullConditional-REPLAY.md).

Window 1324 also verifies [bounded-valuation odd repair menus, protected anchor geometry and joint dyadic application](experiments/CompactAdaptedJointApply.lean). The final unconditional endpoint/mass assembly remains to be checked. See [replay notes](experiments/CompactAdaptedJointApply-REPLAY.md).

Window 1327 also proves [unconditional simultaneous full prime-power coverage for any fixed finite cutoff, including 2](experiments/CompactAllFinitePrimeTargets.lean). A [diagonal theorem](experiments/CompactEveryPrimeDiagonal.lean) gives a single sequence of gap-safe reciprocal sums tending to 1 whose reduced denominators eventually avoid each fixed prime. [Replay notes](experiments/CompactAllFinitePrimeTargets-REPLAY.md). This does not assert that any sum equals 1 or that all primes up to the endpoint can be covered. The conjecture remains open.

Window 1329 extends the construction to [every rational target mass in [49/50, 6/5]](experiments/CompactAllFiniteTargetMass.lean), including [strict near misses on both sides of one](experiments/CompactStrictNearBoth.lean). A [Bertrand-prime cofactor variant](experiments/CompactAllFiniteSmallTrim.lean) lowers the dyadic trim bound to max(8H, 2^(V+3)) with the stated valuation cap V. [Replay notes](experiments/CompactAllFiniteTargetMass-REPLAY.md). The full conjecture remains open.

The latest structural proofs ([replay notes](experiments/CompactAllFiniteLogTrim-REPLAY.md)) substantially reduce the valuation and shallow-depth bounds in the finite-prime target construction. A disjoint-menu argument and the formal prime number theorem replace the deep product modulus by a fixed-width supply of five primes; the complete finite-target near-mass theorem checks again. Endpoint alignment and exact equality remain unresolved.

The rowwise supply refinement ([replay notes](experiments/CompactAllFiniteRowwise-REPLAY.md)) removes the remaining product-modulus supply bound and proves a quadratic dyadic trim bound in the target cutoff H. The complete finite-target mass theorem checks again. Simultaneous endpoint alignment and exact equality remain open.

The sparse-period refinement ([replay notes](experiments/CompactAllFiniteExplicit-REPLAY.md)) requires exponent congruences only for bases 3 and 5, and replaces the product of periods with their LCM. The full near-sum theorem now exposes an effective upper bound on the endpoint. A checked example at H=113 reduces the residue-coordinate state factor from more than 10^1352 to less than 10^32, not the least actual endpoint. Exact equality and uniform endpoint coverage remain open.

The constant-period construction ([replay notes](experiments/CompactAllFiniteConstantPeriod-REPLAY.md)) replaces large-prime shallow menus by inverse-residue menus divisible by 8, excluding every anchor collision by valuation rather than a prime-by-prime congruence. The explicit endpoint theorem now uses an absolute period independent of H. Real phase alignment and exact equality remain open.

The binary phase and logarithmic-step refinement ([replay notes](experiments/CompactAllFiniteLogstep-REPLAY.md)) reduces the phase state factor to (201*(log₂ L+2))^|I| and the recurrence step to logarithmic in the supply threshold. The complete explicit finite-target near-sum theorem verifies these improvements. Exact equality and uniform endpoint coverage are still open.

**W1337 structural continuation:** [phase-independent lower-digit menus and conditional whole-row repair](experiments/CompactUnalignedWholeRow-REPLAY.md). The top digit still needs a sufficiently tall cofactor menu; simultaneous starting compatibility and exact mass remain open.

**W1338 structural continuation:** [top-carrier separation in explicit geometric endpoint blocks](experiments/CompactTrimAllScale-REPLAY.md). A finite tracked prime collection has arbitrarily large endpoints with no neighboring maximal-power carriers. Endpoint and repair-site protection, and exact mass, remain separate problems.

**W1340 structural continuation:** [endpoint-safe simultaneous multi-digit trimming](experiments/CompactMultiTrimAllSafe-REPLAY.md). Arbitrarily many specified leading digits per tracked prime can be cleared by isolated omissions, with both endpoints retained; the lower repair connection and exact mass remain open.

**W1342 structural continuation:** [uniform protected lower-digit supply](experiments/CompactTrimDepthSelection-REPLAY.md) for every odd prime row, avoiding the entire multi-digit trim and its neighbors. Joint assembly, dyadic repair and exact sum remain open.

**W1344 structural continuation:** [complete alignment-free finite-prime target approximation](experiments/CompactAllPrimeTrimTarget-REPLAY.md), including the dyadic case and an endpoint bound singly exponential in the error parameter for fixed prime family. The full conjecture and exact equality remain open.

Window 1346 extends the continuous exclusion through 1.2312828923673727 × 10^3498. The [quadratic finite-prime approximation theorem](experiments/CompactAllPrimeTrimQuadratic.lean) replaces the exponential accuracy dependence with B ≤ C(N+1)^2 for a fixed prime family, with standard axioms only. The constant is not uniform in that family; exact sum 1 remains open.

Window 1349 extends the continuous exclusion to 3.1338170850791842 × 10^3498. The [log-linear pool budget](experiments/CompactLogLinearBudget.lean) is verified: A log₂(B) ≤ B if B ≥ 16(A+1)(log₂(A+1)+1). The complete near-linear endpoint theorem is now verified in CompactRelativeLogAccuracy.

Window 1350 extends the continuous exclusion through 6.5976348817299205 × 10^3498. [Relative interval approximation](experiments/CompactAllPrimeTrimRelative.lean) verifies a gap-safe near-sum with full finite-prime cancellation for an endpoint between N and C(N+1), with reciprocal error O(log B/B) for each fixed prime family. Exact equality and uniformity in the family remain open.

Window 1352 extends the continuous exclusion to 1.0933138784213315 × 10^3499. The [near-linear accuracy](experiments/CompactRelativeLogAccuracy.lean) bound is verified for any fixed finite target prime family, as is [strict approximation from either side](experiments/CompactOneSidedApproximation.lean). Neither implies exact equality or uniformity under a growing cutoff.

Window 1353 extends the continuous exclusion through 2.5430733465468689 × 10^3499. The [uniform polynomial trim supply](experiments/CompactPolynomialTrimDepth.lean) replaces blocker-dependent prime-count thresholds with two fixed constants and explicitly polynomial tag budgets. Endpoint separation and exact equality remain unresolved.

Window 1354 extends the continuous exclusion through 4.3786310143558316 × 10^3499. The explicit polynomial growth estimate for the repair supply is now verified.

Window 1356 extends the continuous exclusion through 1.1804736195294668 × 10^3500. [Uniform polynomial trim family](experiments/CompactPolyTrimFamily.lean) proves protected menus exist at every eligible endpoint B≥F(H+1)^15 with trimmed prime powers bounded by A(H+1)^4, for absolute A,F. Endpoint separation and exact equality remain open.

Window 1357 extends continuous exclusion through 2.4855576929128158 × 10^3500. [Uniform growing-prime target theorem](experiments/CompactUniformGrowingTargets.lean) controls all dependence on the prime cutoff via fixed constants and an explicit exponential polynomial separation factor. All finite target primes can be cleared near a prescribed mass; exact equality remains open. Six new structural modules passed Lean.

Window 1358 extends the continuous exclusion through 4.6739023740899967 × 10^3500. [Unit-equation bridge](experiments/CompactUnitEquationBridge.lean) formally reduces initial-scale separation to an explicit rank-three unit-equation hypothesis (Beukers–Schlickewei), not yet formalized. The alternate separation count is not claimed to improve the total numerical bound. Exact equality remains unresolved.

Window 1359 extends continuous exclusion through 9.6273523509388767 × 10^3500. [Unconditional local contact spacing](experiments/CompactLocalTrimContacts.lean) proves that fixed-cofactor signed contacts recur only at least quadratically separated carrier sizes. No external unit-equation hypothesis is required for this local statement. Global endpoint improvement and exact equality remain open.

Windows 1360–1362 passed staged Lean 4.37.1 verification. The [unconditional local separation theorem](experiments/CompactUniformGrowingLocal.lean) sharpens the uniform endpoint bound for finite prime targets using the contact-spacing lemma: the exponent loses a logarithmic factor in its dominant term, with no global unit-equation hypothesis. Exact equality and the full conjecture remain open.

Windows 1363–1364 passed staged Lean verification. The [one-cofactor endpoint theorem](experiments/CompactUniformGrowingOneCofactor.lean) reduces the uniform candidate budget from `(2*A^2+1)*(H+1)^10` to `(2*A+1)*(H+1)^6` unconditionally by allowing the second cofactor to vary in the contact-spacing argument. Exact equality remains open.

Windows 1365–1366 passed staged Lean verification. The [all-cofactor separation theorem](experiments/CompactUniformGrowingAllCofactor.lean) removes both cofactor dependencies and signed orientation from the contact-count budget, reducing the uniform number of endpoint candidates to `1+(H+1)^2`, with a larger polynomial geometric ratio. The finite-prime near-target result is unconditional; exact equality remains open.

Windows 1367–1368 passed staged Lean verification. The [quantitative prime-clearance theorem](experiments/CompactQuantitativePrimeClearExplicit.lean) now directly bounds the endpoint of a gap-safe reciprocal sum within `1/(H+1)` of one whose reduced denominator is coprime to every prime at most H. Exact equality is not asserted.

Windows 1369–1370 passed staged Lean verification. The [strict residual endpoint theorem](experiments/CompactStrictResidualEndpoint.lean) ensures a sum strictly below one with positive error ≤3/(H+1) and all reduced-denominator prime factors exceeding H. A remaining prime factor is witnessed by an actual selected denominator. This is a quantitative near-miss theorem, not a solution.

Window 1371 passed staged Lean verification. The [multilevel pole theorem](experiments/CompactMultiLevelPole.lean) incorporates partial cancellation: exact surviving prime valuations of reduced cofactor rows can be compared, and an integer sum requires any positive maximal reduced valuation to be tied by a different row. The full conjecture remains open.

Windows 1372–1374 passed staged Lean verification. The [tied-grid criterion](experiments/CompactManyTiedCriterion.lean) gives exact necessary and sufficient divisibility conditions for clearing any requested prime-power depth when reduced rows tie. Three [gap-safe fixtures](experiments/CompactTiedPoleFixtures.lean) demonstrate two, three, and four physical valuation layers cancelling jointly. The full conjecture remains open.

Windows 1375–1377 passed staged Lean verification. The [first-failure carry decoder](experiments/CompactCarryFailureDecoder.lean) returns the exact residual prime-power depth of a weighted grid rational, including partial cancellation and complete clearance. The four-layer dyadic fixture and its perturbed version pass the decoder checks. The full conjecture remains open.

Windows 1378–1379 passed staged verification. The [rescaled carry](experiments/CompactRescaledCarry.lean), [bounded carry](experiments/CompactBoundedCarry.lean), and [supported-grid](experiments/CompactSupportedGrid.lean) theorems certify local prime-free rescaling, shrinking modular precision, and reciprocal cofactor inverse weights without needing global clearing factors in the computation. They do not prove the infinite conjecture.

Windows 1380–1381 passed staged verification. The [unit-invariant carry](experiments/CompactCarryUnitInvariant.lean) and [supported-weight gap checker](experiments/CompactSupportedGapReach.lean) passed, together with [an end-to-end sum-one exclusion](experiments/CompactSupportedGapFull.lean) for endpoint-fixed gap-safe masks on [12,31] modulo 432. This illustrates a smaller exact computation, not an improved all-scale theorem.

The [minimal demand obstruction](experiments/CompactDemandRank.lean) and [actual neighboring-site clause](experiments/CompactDemandRankContact.lean) are Lean-checked for a ten-site demand in the 17-row of [40,280]; every single deletion has a modular witness. The [general rank budget](experiments/CompactDemandRankBound.lean) bounds an infeasible demand with distinct residues by the number of complementary subsets. These are local arithmetic constraints, not a new continuous cutoff.

Windows 1383–1385 passed staged checks. The [reflected demand residue theorem](experiments/CompactDemandReflection.lean) bounds any minimal infeasible demand and its reflected residue image by the actual complement sumset; the [reflected cardinality limit](experiments/CompactDemandReflectionLimit.lean) excludes a second residue when the centre is nonzero. These are all-scale local constraints, not an all-scale exclusion of counterexamples.

Windows 1387–1388 passed staged verification. The [reciprocal pair rigidity theorem](experiments/CompactReflectionPairRigidity.lean) transfers short-cofactor modular collisions to exact rational pair sums, and the [reflection intersection bound](experiments/CompactReflectionIntersection.lean) controls their count by divisors of a squared denominator. These estimates do not resolve the full conjecture.

W1389 and [uniform inverse-reflection demand bound](experiments/CompactReflectionUniform.lean) passed staged Lean 4.37.1 verification. For positive cofactors ≤K and prime p>2K³, the reflected minimal-demand rank excess has an explicit divisor-power bound for every positive exponent. This does not establish the full conjecture.

W1390 and [signed wrap collision bound](experiments/CompactReflectionWrapBudget.lean) passed staged Lean 4.37.1 verification. The collision theorem works for K<p, counting each modular wrap with its own signed divisor bound; the uniform asymptotic demand estimate remains to be assembled.

[Smaller-coefficient reflection demand bound](experiments/CompactReflectionCoeffDemand.lean): five modules passed staged Lean 4.37.1 verification. An elementary pigeonhole construction gives adjustable signed coefficients and an explicit uniform divisor-power bound on the reflected inverse-weight demand excess for K<p, at nonzero reflection centre. W1390 remains the numerical cutoff.

W1391–W1392 and [balanced all-centre reflection bound](experiments/CompactReflectionZero.lean) passed staged Lean 4.37.1 verification. Explicit integer parameter choices give a uniform bound for p>2K, including zero centre. The asymptotic collision scaling is classical (Bourgain–Garaev, [Sumsets of reciprocals in prime fields and multilinear Kloosterman sums](https://arxiv.org/abs/1211.4184), Corollary 4); our contribution here is explicit formal bounds and their application to minimal incompatible demands, not a new asymptotic claim.

[Actual short-prime-row contact rank theorem](experiments/CompactDemandActualContact.lean): four modules passed staged Lean 4.37.1 verification. Under explicit common-grid and weight-normalization hypotheses, an incompatible demand on a short prime row forces a neighbor choice through a minimal incompatible subdemand with the quantitative reflection-based rank bound. W1392 remains the numerical cutoff.

[Automatic prime-row grid and contact theorem](experiments/CompactDemandAutoContact.lean): three modules passed staged Lean 4.37.1 verification. For positive intervals with b<p², the common grid and weights are constructed automatically; the contact theorem applies directly to gap-two sum-one selections with p>2 floor(b/p). The example [7,50] is excluded by a singleton prime-43 row and a prime-11 demand. W1393 remains the numerical cutoff.

W1394–W1395 and [restricted-row demand rank](experiments/CompactDemandRestrictedRank.lean) passed staged Lean 4.37.1 verification. Previously forbidden cofactor sites can be deleted from a short prime row before extracting a minimal incompatible demand, strengthening the complement cardinality bound. The conjecture remains open.

W1396–W1397 and [witness-toggle cube rank](experiments/CompactDemandToggleCube.lean) passed staged Lean 4.37.1 verification. Arbitrary optional toggle sets yield monotone lower bounds on the completion-residue count; the prime-257 example has 72 distinct reflected residues from nine demands and two toggles. This is a structural finite method, not a full solution.

W1398 and [additive witness-cube rank theorem](experiments/CompactDemandCubeCauchy.lean) passed staged Lean 4.37.1 verification. Classical Cauchy–Davenport supplies a lower bound on completion-residue counts from anchor and optional-toggle menus without enumerating their cross product. The conjecture remains open.

Window 1399 and the [singleton-toggle anchor rank lemmas](experiments/CompactDemandAnchorSingleton-REPLAY.md) passed staged Lean verification. The loss from merging two shifted inverse-weight images is bounded by the number of divisors of the square of the toggled cofactor, for prime p > 2K².

Windows 1400 and 1401 and the [small-toggle exact-rank theorem](experiments/CompactDemandSmallToggle-REPLAY.md) passed staged verification. When the optional cofactor is no larger than all demanded cofactors, singleton removal preserves exact anchor cardinality under the quadratic prime bound.

Window 1402 and the [multiple-toggle grid rank](experiments/CompactDemandGridRank-REPLAY.md) passed staged checks, proving exact anchor cardinality for bounded common-grid offsets under explicit scale conditions.

Windows 1403 and 1404 and the [common-divisor grid supply](experiments/CompactDemandGridSupply-REPLAY.md) passed staged checks. The latter constructs the toggle offsets directly from divisors of a common grid denominator.

Windows 1405 and 1406 and the [product-grid residue bound](experiments/CompactDemandGridProduct-REPLAY.md) passed staged Lean checks. The new bound multiplies the demand count by the optional grid's distinct numerator count under explicit no-wrap conditions.

Windows 1407 and 1408 and the [signed grid-wrap budget](experiments/CompactDemandGridWrap-REPLAY.md) passed staged verification, controlling collision endpoints using separate divisor fibers without the no-wrap assumption.

Windows 1409 and 1410 and the [filtered divisor collision bound](experiments/CompactDemandGridFiltered-REPLAY.md) passed staged checks. The latter uses positivity and both cofactor interval and congruence restrictions to sharpen the wrap budget.

Windows 1411 and 1412 and the [modular separation product-rank proof](experiments/CompactDemandGridSeparated-REPLAY.md) passed staged verification. Modular separation suffices for exact product rank without the earlier no-wrap condition.

Windows 1413 and 1414 and the [graph-based separated subfamily bound](experiments/CompactDemandGridGraph-REPLAY.md) passed staged verification. Deleting at most one row per conflicting pair preserves a product lower bound for the original demands.

Windows 1415 and 1416 and the [narrow-grid and prime-331 fixture](experiments/CompactDemandGridFixture331-REPLAY.md) passed staged verification. The reflected witness cube contains 210 distinct completion residues while zero is absent.

Windows 1417 and 1418 and the [multi-anchor grid certificate](experiments/CompactDemandMultiGrid-REPLAY.md) passed staged verification. Ten explicit anchors and their reflected grids recover the complete 252-residue completion set of the prime-331 fixture.

Windows 1419 and 1420 passed staged Lean verification with standard axioms.

Windows 1421 and 1422 and the [circular gap counting identity](experiments/CompactDemandGridCircularFormula-REPLAY.md) passed staged verification. For a consecutive numerator grid the union cardinality equals the sum of truncated forward gaps, including the 210-residue example.

Windows 1423 and 1424 passed staged Lean verification using only standard axioms.

The circular-grid demand transfer and noncyclic bitset witness theorem are now formally checked, including a 35-site divisor grid with 293,508 consecutive attainable numerators. These are finite conditional tools, not a complete solution. A packed cardinality digit extends the witness checker: 94,236 consecutive numerator values are verified at both 17 and 18 terms; seven disjoint replacement packets give 128 selections at identical mass and eight term counts. The count-conditioned circular rank now transfers different-size anchors into a common fixed-size demand completion; the narrow grid supplies 2,012 shared values at every cardinality from 17 through 25. The exact circular union formula now supports differing interval lengths via the maximum preceding reach in each sector. The unequal-grid rank now transfers to fixed-cardinality demand completions, with anchor-specific lengths and offsets. The nearest-centre reach theorem also decides exact target membership in a constructed unequal-grid union without materializing it. A sorted-weight exact fixed-cardinality mass search now prunes by a verified prefix-weight bound; a restricted 70-term mandatory-odd family is excluded at the exact rational sum level. Three finite structural modules formalize local nearest-multiple pinning inspired by [Xing, Lemma 4](https://doi.org/10.20944/preprints202612.3473.v1), a telescoping weighted charge, and a global row/column budget. The analytic application remains open. W1443 and W1444 passed staged Lean 4.37.1 checks. The Xing-inspired finite phase accounting now includes disjoint-square segment bounds and adjustable prefix-feasible weights (`XingCarrierFinset.lean`, `XingCarrierPhase.lean`), with explicit local error hypotheses, not a full verification of the preprint's analytic estimates.

W1445 and W1446 passed staged Lean 4.37.1 checks. `XingCarrierDeletion.lean` and `XingCarrierToy.lean` prove a common arbitrary deletion budget and a 31-site weighted energy bound tolerating eight deleted sites under explicit missing-row hypotheses, with attribution to Xing. This does not verify the full analytic preprint or the conjecture.

W1447 and W1448 passed staged Lean 4.37.1 checks. `XingCarrierNearest.lean` proves the canonical nearest-multiple distance formula and missing-power error inequality, with attribution to Xing. The analytic carrier supply and full conjecture remain open.

The [actual frequency energy theorem](experiments/XingCarrierFrequency.lean) and missing-power choice now pass staged Lean 4.37.1 checks: under explicit divisor-cover and carrier hypotheses, the deletion energy bound applies to actual nearest-multiple distances. This credits Xing's Lemma 4 and does not prove the analytic supply or full conjecture. W1448 remains the verified numerical range.

W1449–W1451 all passed staged Lean 4.37.1 checks after restoring the checked dependency chain from archives and reinstalling the pinned Lean/Mathlib versions. This is a staged replay, not an independent clean build. The full conjecture remains open.

W1452 and W1453 passed staged Lean 4.37.1 checks. The [actual finite frequency certificate](experiments/XingCarrierToyFrequency.lean) now proves the positive energy guarantee over all 22,503 integer frequencies of the 31-site toy example after any eight deletions, without assumed missing rows or error values. This is finite, not a proof of Xing's analytic estimates or the conjecture.

The [combined cardinality–energy inequality](experiments/XingCarrierCombined.lean) now passes staged Lean 4.37.1 checks. It turns explicit base and carrier supply, multiplicity and deletion bounds into a quantitative exact squared-phase energy lower bound at any finite scale. This is the integer counting core of Xing’s large-frequency argument (credited), not a proof of its analytic supply assumptions or the original conjecture.

W1455 passed staged Lean 4.37.1 checks. The [effective divisor multiplicity theorem](experiments/XingCarrierMultiplicity.lean) removes the independent multiplicity assumption in the count-energy argument using the project's earlier divisor-power bound. The analytic supply and full conjecture remain open.

W1456 and W1457 passed staged Lean 4.37.1 checks. The [carrier divisor-cover lemmas](experiments/XingCarrierDivisorCover.lean) verify the maximum-power cover and powersmooth construction from two small squarefree factors and a target prime power. Quantitative supply and the full conjecture remain open.

Xing-inspired target-carrier and odd-LCM lemmas now verify the exact topped-up exponent, bounded prime powers, and the actual odd LCM containing each odd power-smooth carrier. The variable-smoothness supply is still open in this formalization. See [replay](experiments/XingOddLCM-REPLAY.md).

The Xing-inspired explicit interval phase-energy theorem now constructs each carrier from actual smooth multiplier pools and controls divisor multiplicity and arbitrary deletions in normalized rational units. The quantitative variable-smoothness supply and analytic Fourier conclusion remain open. [Replay](experiments/XingIntervalEnergy-REPLAY.md).

Variable-length odd squarefree prime products now have an exact binomial count, with injective smaller-cofactor extensions and an explicit uniform count bound. This builds toward Xing's required smooth-number supply; short-interval asymptotics remain open. [Replay](experiments/XingSmoothCofactorCount-REPLAY.md).

Odd squarefree cofactors now have an explicit interval count with a square-root error, and the exact product-count transfer retains smoothness and prime exclusion in a target interval. Quantitative variable-band placement remains open. [Replay](experiments/XingProductJoin-REPLAY.md).

An explicit uniform smooth-product supply gives at least K·choose(card P,r) odd squarefree products in a target interval under two band inequalities. Variable-scale parameter selection and prime supply remain open. [Replay](experiments/XingUniformProductSupply-REPLAY.md).

The audit of OpenAI's *Short Egyptian fractions* (Erdős #304) verifies its exact remainder reduction and shifted-divisor predecessor bound, plus the positive-tail obstruction for bounded denominators. This distinguishes the unrestricted construction from the gap condition in #287. [Replay and attribution](experiments/OAIRemainderBarrier-REPLAY.md).

The actual dyadic smooth-product supply constructs the prime pool from ordinary PNT and aligns a variable-length prime band with the target interval under explicit separation inequalities. The remaining work is the specific smoothness/count asymptotic and arbitrary endpoints. [Replay](experiments/XingDyadicActualSupply-REPLAY.md).

The arbitrary-endpoint smooth-product supply now has an explicit power lower bound after logarithmic accounting of prime-count and binomial losses. The specific asymptotic parameter choice and Fourier transfer remain open. [Replay](experiments/XingExplicitLoss-REPLAY.md).

A logarithmic factor-count choice makes the prime-count overhead automatic and supplies explicit near-full power counts at arbitrary endpoints, conditional on one alignment separation. Formal asymptotic extraction and Fourier transfer remain unfinished. [Replay](experiments/XingLogScaleSupply-REPLAY.md).

The eventual power-supply theorem discharges every scale and prime-count assumption for fixed D and relative interval width, guaranteeing 2^(z-floor(z/D)) odd squarefree q-free products with prime factors at most 2^floor(z/D). The varying smoothness-scale transfer remains open. [Replay](experiments/XingEventualPowerSupply-REPLAY.md).

The explicit shrinking smoothness bound now gives actual prime-power carriers, with arbitrary deletion tolerance under a count surplus, near-full supply for each fixed exponent loss, and concrete quotient-interval conditions. The global scale and Fourier transfer remain open. [Replay](experiments/XingVariableCarrierUniform-REPLAY.md).

A single global binary-scale window and explicit threshold now suffice to obtain all prime-power carrier rows, with inherited quotient interval widths. The exact global parameter choices and Fourier transfer remain unfinished. [Replay](experiments/XingCarrierGlobalThresholdJoin-REPLAY.md).

The actual global base-and-carrier energy theorem now constructs both pools and normalizes their aggregate energy, including arbitrary deletions and divisor multiplicity, from explicit global scale conditions rather than independent cardinality assumptions. The global parameter and Fourier-to-sum transfer remain open. [Replay](experiments/XingGlobalEnergyActual-REPLAY.md).

The Xing-inspired dyadic phase energy benchmark now proves high-frequency energy at least 2^(floor(h/2)) for odd LCM divisors in [M/2,M], M=2^(3h), despite arbitrary deletion of up to M^(2/3) sites. The associated cosine product decays exponentially in that energy. This is not a full weighted Fourier proof or an exact-sum construction. See [replay notes](experiments/XingDyadicPhaseEnergy-REPLAY.md).

The combined Xing-inspired estimate constructs a full near-power-size smooth pool and bounds the total centered cosine products over the frequency range from 2^(floor(7h/4)) to Q/2. The smallest frequencies and gap-safe structured deletions are still open. See [combined frequency replay notes](experiments/XingCombinedFrequencySum-REPLAY.md).

The combined centered-distance frequency estimate now permits arbitrary deletion of up to M^(5/6) sites and nonuniform Bernoulli probabilities in [1/4,3/4]. The signed phase transfer, smallest frequencies and gap-safe exact target remain open. See [weighted frequency replay notes](experiments/XingWeightedCombinedSum-REPLAY.md).

The actual cyclic weighted minor-arc norm is now bounded on both positive and negative frequencies by twice the previous exponential error bound. The central arcs, gap-safe geometry and exact target remain open. See [cyclic tail replay notes](experiments/XingCyclicFullTail-REPLAY.md).

The independent smooth-grid exact-target theorem now follows from relative Gaussian positivity in the central arcs and the previously proved cyclic minor-arc bound. Exact rational equality holds for a grid target that is the mean of probabilities in [1/4,3/4] when total pool mass is less than one. This does not yet impose the original gap condition or establish its required starting pattern. See [exact grid replay notes](experiments/XingDyadicExactGrid-REPLAY.md).

The smooth-grid exact target theorem now covers protected gap-safe corrections, including scaling to an even reserve and a parity baseline that permits a sparse set of forced even omissions. The exact residual and initial compatibility remain assumptions. See [gap-safe correction replay notes](experiments/XingDyadicParityWall-REPLAY.md).

The [exact residual join](experiments/XingProtectedResidualJoin.lean) connects the Xing-inspired protected reserve to the full scaled numerator: grid membership is equivalent to a precise LCM-quotient divisibility test, including all dyadic layers. A gap-safe initial pattern satisfying that test and the middle mass window gives an exact correction; jointly establishing these starting hypotheses remains open. See the [replay note](experiments/XingProtectedResidualJoin-REPLAY.md).

The [short-row parity budget](experiments/XingShortRowsParityBudget.lean) shows why the sparse dyadic parity wall alone cannot satisfy the exact odd-grid residual: ordinary-prime doubles in the top third force a forbidden-even set of cardinality at least M/(12 log M) at large scales under the stated geometry. The exact quotient also excludes short prime rows and their adjacent forbidden contacts. See the [replay note](experiments/XingShortRowsParityBudget-REPLAY.md); no full conjecture proof is claimed.

The [logarithmic short-row lemma](experiments/XingLogShortRow.lean) extends the exact odd-grid exclusion to every ordinary prime row with cofactor count bounded by K, provided 7K < log p and the displayed scale conditions hold. This uses the classical Chebyshev LCM estimate and further constrains the initial pattern; it does not settle the remaining full-grid compatibility.

The [tagged carrier supply](experiments/XingTaggedActualCarrier.lean) uses CRT classes to protect both neighbors of a smooth carrier against short ordinary-prime contacts, with an explicit squarefree and target-prime-free count. The displayed width and smoothness conditions still need to be assembled uniformly into the full Fourier pool and starting pattern. See the [replay note](experiments/XingTaggedActualCarrier-REPLAY.md).

The [quantitative tagged supply](experiments/XingTaggedAlignedSupply.lean) retains the entire binomial multiplier with a tag cost at most 15K². A [grid barrier](experiments/XingTaggedGridBarrier.lean) precisely identifies the inherited factor in the target and [complementary tag cover](experiments/XingDisjointTagGrid.lean) removes that obstruction conditional on actual carrier coverage. The uniform Fourier transfer and starting-pattern compatibility remain open. See the [replay note](experiments/XingTaggedAlignedSupply-REPLAY.md).

The [near-full tagged supply](experiments/XingTaggedNearFull.lean) removes the separate band-alignment assumption: at large scales it retains the original smoothness and cardinality exponent for polynomial logarithmic tag budgets and bases coprime to 3 and 5. [Replay note](experiments/XingTaggedNearFull-REPLAY.md). The full Fourier and starting-pattern conditions remain open.

The [complementary tagged carrier theorem](experiments/XingComplementaryUniformContact.lean) now supplies actual smooth carriers for every odd target prime power, using three disjoint alternative tag pairs to avoid both the target and one prescribed contact prime, conditional on the fixed six-prime-free base and scale inequalities. See [replay note](experiments/XingComplementaryUniformContact-REPLAY.md). Uniform energy and the global starting-pattern step remain open.

The [six-prime-free base pool](experiments/XingSixPrimeBasePool.lean) provides the needed bases for complementary tagged rows without asymptotic loss in the smooth-product count. See [replay note](experiments/XingSixPrimeBasePool-REPLAY.md). The global energy and gap-safe starting pattern remain open.

The [short-contact protected exact grid](experiments/XingShortContactResidualJoin.lean) now combines the complementary tagged carrier supply with the complete weighted Fourier inversion. The common correction pool excludes every ordinary-prime neighbor with cofactor at most the stated polynomial-logarithmic bound. The gap-safe exact correction holds under the displayed starting-pattern, high quotient, clear-site and residual mass hypotheses; establishing them jointly remains open. See the [replay note](experiments/XingShortContactResidualJoin-REPLAY.md).

**Protected maximal prime-power rows (W1538).** The Xing-inspired exact-grid construction now excludes both ordinary-prime and proper-power neighbor contacts. The top-row logarithmic cofactor bound yields a precise forbidden set; whenever a compatible seed exists, a canonical parity baseline avoids it and supports independent protected insertions attaining exact middle-grid masses. The baseline's full high-quotient compatibility and target-mass conditions are still open. See [the proof](experiments/XingShortForbiddenCube.lean) and [scope](experiments/XingShortForbiddenCube-replay.md).

**Adaptive exceptional-neighbor correction (W1544).** A compatible seed can be filled on the smooth reserve without changing its high quotient. Each short maximal prime-power row now uses its own cofactor cap, including dyadic singletons, and only neighbors of exceptional omissions consume the arbitrary-deletion budget. Exact prime-power endpoints are ruled out, so the construction allows truncated endpoints with equivalent arithmetic conditions. See [conditional exact-sum theorem](experiments/XingAdaptiveResidualJoin.lean), [strict fixture](experiments/XingAdaptiveStrictFixture.lean), and [scope](experiments/XingAdaptiveResidualJoin-replay.md). Initial compatibility, exceptional neighbor budget and middle residual mass remain hypotheses.

**Pinned maximal-row propagation (W1547).** Exact interval cofactor weights sharpen short-row exclusions. An omission-only cascade stabilizes in one round when short maximal rows are disjoint; a stronger, geometry-aware propagation checks each candidate pin and omission against a necessary integer interval and forces the opposite choice when impossible. Arbitrarily many rounds are sound; a concrete 108–112 example is excluded without enumerating its lists. See [general method](experiments/XingPinnedPropagation.lean), [fixture](experiments/XingPinnedPropagationFixture.lean), and [scope](experiments/XingPinnedPropagation-replay.md). This does not resolve every scale.

**Executable exact maximal-row propagation (W1555).** The stronger modular dynamic program uses at most p states for a prime p, subsumes the interval test, and is exact for its isolated row. Only one maximal power and minimal cofactor cap per prime need testing. A finite Boolean checker and its arbitrary propagation iterations are sound, with a concrete strict-improvement fixture. See [proof](experiments/XingExecIteration.lean) and [scope](experiments/XingExecIteration-replay.md). These necessary arithmetic checks are not a global solution.

**Joint upper-layer residue certificates (W1560).** Exact modular DP retains carries across any permitted number of upper prime-power layers, using a reduced cofactor clearing grid. The dyadic two-digit fixture fails despite first-digit acceptance. A bounded executable propagation and explicit failing-row replay are sound. See [proof](experiments/XingUpperLayerCertificate.lean) and [scope](experiments/XingUpperLayerCertificate-replay.md). These are necessary checks, not a sufficient global proof.

**Local exchange rigidity (W1564).** Motivated by [Wang's short-interval large-prime-factor preprint for Problem 295](https://aixiv.online/pdf/2612.13287v1), a signed local correction cannot change a denominator divisible by a prime power exceeding its span if that power is absent from the correction grid. This bounds the available reciprocal mass and forces neighboring sites of frozen omissions. See [Lean theorem](experiments/XingShortExchangeWall.lean), [fixture](experiments/XingShortExchangeFixture.lean), and [scope](experiments/XingShortExchangeFixture-replay.md). No unverified analytic estimate from the preprint is assumed; cross-interval compensation remains open.

The following sections preserve earlier milestones and structural experiments.

Windows 1281–1282 passed staged checks. [Residue-specific neighbor budgets](experiments/CompactResidueProtection.lean) charge at most one free site per omitted neighbor and combine this with the CRT cap. The [23 protected sites](experiments/CompactResidueProtectionFixture.lean) on [350,1600] guarantee conditional 13² gap-safe repair when all omissions carry a prime factor at least 100 and the top-digit test passes. Global starting compatibility and exact unit sum remain open.

Windows 1279–1280 passed staged checks. [Gap-safe free-layer lifting](experiments/CompactFreeGapLift.lean) allows replacement on separated, neighbor-protected sites with full prime-power residue coverage, and preserves any other modulus that divides all adjustable weights. The [13-power example](experiments/CompactFreeGapFixture.lean) checks conditional gap-safe lifting with up to 78 blocked sites. The availability of such a protected pool in general remains open.

Windows 1277–1278 passed staged checks. A [free-layer lifting limitation](experiments/CompactFreeLayerGeometry.lean) proves that any top-row numerator passing modulo p lifts to the whole prime power when the interval contains a full top-power block and lower sites remain freely adjustable. The [robust fixture](experiments/CompactFreeLayerFixture.lean) certifies the 90-site valuation-one layer of 13 and its 78-site exception budget. This does not establish simultaneous gap-safe choices.

Windows 1275–1276 passed staged checks. [Signed-packet constraints](experiments/CompactSignedPole.lean) deal with both present and absent sites, and the [four-base cascade](experiments/CompactSignedFixture.lean) combines gap and arithmetic implications to force one of 169,127,349,761 into the denominator on [350,1600]. This example shares prime bases with earlier results, and is within existing finite coverage.

Windows 1273–1274 passed staged checks. [Packet noncancellation](experiments/CompactPacketPole.lean) generalizes marked sites to simultaneous carriers. The [three-base example](experiments/CompactPacketFixture.lean) forces at least one of 127, 191, 571 into the reduced denominator, adding an independent factor of 127 to the earlier bound for [350,1600] (approximately 4.79754 × 10^149). This is inside existing finite coverage.

Windows 1271–1272 passed staged checks. The [marked-site pole criterion](experiments/CompactMarkedPole.lean) detects individual carriers that cannot participate in a zero-residue subset even if the row admits cancellation, using the actual interval cofactors. Nine new contacts passed in the [marked fixture](experiments/CompactMarkedFixture.lean); three independent edges improve the earlier bound by 3204841 to approximately 3.77759 × 10^147 for [350,1600], inside existing coverage.

Windows 1269–1270 passed staged checks. The [exact nonzero-residue pole test](experiments/CompactExactPowerPole.lean) replaces the sufficient cofactor budget with the exact nonempty-subset condition. The [contact fixture](experiments/CompactExactContactFixture.lean) strengthens the previously checked bound for [350,1600] by a factor of 1562168827 to approximately 1.1787140321168206 × 10^141. This remains within existing finite coverage.

Window 1266 passed staged checks. [Prime-power contacts](experiments/CompactPowerPole.lean) force an entire power in the reduced denominator when a cofactor numerator budget is below the base prime. The [weighted power cover](experiments/CompactPowerContactFixture.lean) improves the earlier interval [350,1600] example by another factor of 330625 to a 132-digit lower bound (approximately 7.54537 × 10^131), still inside the existing coverage.

Windows 1264–1265 passed staged checks. [Grouped contact-products](experiments/CompactCoverProduct.lean) verifies how independent groups of prime-contact constraints accumulate reduced-denominator factors even when edges share vertices. The [concrete 35-component contact graph](experiments/CompactCoverFixture.lean) has now passed Lean: every gap-safe selection spanning [350,1600] has a reduced reciprocal sum denominator at least 2.2821532104199255 × 10^126, about 505 times the earlier disjoint-pair bound. This is within the existing finite coverage.

[Uniform multiplier contact arithmetic](experiments/UniformMultiplierPrimeHits.lean), [prime-power unit-root budgets](experiments/CyclicPowerFiberBudget.lean), [Croot multiplier audit and scope](experiments/UniformMultiplierPrimeHits-REPLAY.md).

[High-row initialization obstruction](experiments/ShortHighBaselineFixture.lean), [compatible protected reserve](experiments/ShortHighCompatibleFixture.lean), [prime-contact linear forms](experiments/PrimeContactLinearForms.lean), [scope and replay](experiments/ShortHighCompatibleFixture-REPLAY.md).

[Initialized separated-site digit repair](experiments/InitializedSeparatedDigitRepair.lean), [mass budget and integrated repair](experiments/CompactSeparatedMass.lean), [scope and replay](experiments/InitializedSeparatedDigitRepair-REPLAY.md).

[Prime-only divisor logarithmic budget](experiments/PrimeDivisorLogBudget.lean), [arbitrary target Fourier budget](experiments/PrimePoolFourierBudget.lean), [Croot audit and scope](experiments/PrimePoolFourierBudget-REPLAY.md).

[Peer dyadic shell transfer through e=11459](experiments/PeerDyadicAdapter.lean), [replay and attribution](experiments/PeerDyadicAdapter-REPLAY.md), [buffered prime-power carrier](experiments/ProtectedHighCarrierLayer.lean), [initialized digit sweep](experiments/PrefixInitializedDigitSweep.lean), [even backbone barrier](experiments/EvenBackboneBarrier.lean), [scope and replay](experiments/ProtectedMultiplierPower-REPLAY.md).

[Protected arbitrary-occupancy digit sweep](experiments/ProtectedNestedDigitRepair.lean), [reserve margin](experiments/ProtectedToggleReserveMargin.lean), [Peng coefficient barrier](experiments/PengCoefficientSquare.lean), [scope and replay](experiments/ProtectedNestedDigitRepair-REPLAY.md).

[Centered tilted major-arc criterion](experiments/TiltedMajorIntegrated.lean), [core positivity](experiments/CenteredTiltCore.lean), [actual transition energy](experiments/TiltedShellActual.lean), [exact ordered residue DP](experiments/RankOrderedResidueDP.lean), [scope and replay](experiments/TiltedMajorIntegrated-REPLAY.md).

[Complete 16–70 five-rank exclusion](experiments/Rank1670FullExclusion.lean), [weighted character decay](experiments/WeightedEnergyDecay.lean), [weighted minor-arc bridge](experiments/WeightedMinorArcBridge.lean), [conditional exact protected completion](experiments/ProtectedTiltedCompletion.lean), [scope and replay](experiments/ProtectedTiltedCompletion-REPLAY.md).

[Complete 14–62 exclusion](experiments/Rank1462FullExclusion.lean), [LCM minor arc bridge](experiments/LCMMinorArcBridge.lean), [base-family witness count](experiments/BaseFamilyWitnessCount.lean), [conditional modular target](experiments/AllFrequencyLCMTarget.lean), [scope and sieve audit](experiments/Rank1462OtherCounts-REPLAY.md).

[Binary path support](experiments/Rank1262PathSupport.lean), [strict quartet class](experiments/Rank1462ActualExclusion.lean), [triple witnesses](experiments/Rank1462TripleWitness.lean), [protected carrier LCM](experiments/ProtectedCarrierLCM.lean), [digit-fiber budget](experiments/ProtectedDigitFiberBudget.lean), [scope and replay](experiments/Rank1462Quartet-REPLAY.md).

[Strict three-rank fixture 12–62](experiments/Rank1262FullExclusion.lean), [pair support](experiments/Rank1262PairSupport.lean), [sparse rank residue convolution](experiments/RankBlockResidueFold.lean), [frequency-specific pruning](experiments/FrequencyWitnessPruning.lean), [Croot audit and replay](experiments/Rank1262Menus-REPLAY.md).

[Strict two-rank fixture 11–62](experiments/Rank1162FullExclusion.lean), [private quotient uniqueness](experiments/PrivateQuotientUnique.lean), [actual conditioned row target](experiments/PrivateDigitActualTarget.lean), [unconditional fixed-constant shell](experiments/WeakPNTFixedShell.lean), [diverging normalized defect](experiments/WeakPNTDivergingDefect.lean), [scope and replay](experiments/Rank1162Menus-REPLAY.md).

[Block-complement congruences](experiments/ComplementaryRankPair.lean), [adjacent-menu pruning](experiments/RankMenuAdjacency.lean), [true multi-round cascade 12–69](experiments/Rank1269FullExclusion.lean), [private difference digit](experiments/PrivateDifferenceDigit.lean), [scope and replay](experiments/Rank1269Cascade-REPLAY.md).

[Complementary rank affine filter](experiments/ComplementaryRankAffine.lean), [iterated pruning](experiments/ComplementaryRankIteration.lean), [strict 11–63 fixture](experiments/Rank1163FullExclusion.lean), [three-cofactor omission mass](experiments/ThreeCofactorMass.lean), [log lower bound](experiments/ThreeCofactorLogLower.lean), [Peng audit and replay](experiments/ComplementaryRankAffine-REPLAY.md).

[Full rank exclusion 11–68](experiments/Rank1168FullExclusion.lean), [three-cofactor forbidden row](experiments/ThreeCofactorForbidden.lean), [overlapping prime phases](experiments/OverlappingPrimePhase.lean), [finite log shell](experiments/ShortPrimeLogShell.lean), [unary constraints limitation](experiments/ForcedUnaryGeometry.lean), [scope and replay](experiments/ShortPrimeLogShell-REPLAY.md).

[Exact conditioned rank lattice](experiments/RankBudgetAffine.lean), [strict 23-fold fixture](experiments/RankBudgetFixture.lean), [verified menus](experiments/Rank1168ActualMenus.lean), [allowed counts](experiments/Rank1168CountBounds.lean), [asymptotic budget](experiments/EntropyAsymptoticBudget.lean), [overlapping phase cover](experiments/ShortPrimePhaseCover.lean), [scope and replay](experiments/RankBudgetAffine-REPLAY.md).

[Inverse entropy threshold](experiments/InverseEntropyThreshold.lean), [height improvement](experiments/EntropyInverseGrowthLog.lean), [actual band contact transfer](experiments/BandContactReduction.lean), [inverse-band contact budget](experiments/InverseBandContactBudget.lean), [strict power saving](experiments/EntropyThresholdPowerTransfer.lean), [scope and replay](experiments/InverseBandContactBudget-REPLAY.md).

[Fixed-marker charge bounds](experiments/TerminalEntropyChargeBounds.lean), [strict terminal-band entropy saving](experiments/StrictBandEntropy.lean), [uniform exception transfer](experiments/BandEntropyExceptionTransfer.lean), [single-height numerator budget](experiments/BandHeightNumeratorBudget.lean), [scope and replay](experiments/StrictBandEntropy-REPLAY.md).

[Smooth core grid bound](experiments/SmoothCoreSmallGrid.lean), [core entropy estimate](experiments/SmoothCoreEntropyBound.lean), [actual band definition and leaf deficit](experiments/BandEntropyActual.lean), [exact marker partition](experiments/ActualMarkerPartition.lean), [band recursion](experiments/ActualBandDeficitRecursion.lean), [eventual actual entropy recursions](experiments/EventualMarkerRecursion.lean), [scope and replay](experiments/EventualMarkerRecursion-REPLAY.md).

[Entropy deficit charging](experiments/BandEntropyCharge.lean), [fixed-size prime children](experiments/FixedLeafPrimeCount.lean), [inherited bands](experiments/BandMarkerFactor.lean), [marker factorization](experiments/MarkerGridFactor.lean), [log bound](experiments/MarkerLogBound.lean), [eventual smallness](experiments/MarkerEventuallySmall.lean), [analytic argument and checked scope](experiments/BandEntropyCharge-REPLAY.md).

[Row-count potential](experiments/RowPotentialGrid.lean), [gap-word transfer](experiments/RowPotentialGapWord.lean), [fivefold fixture](experiments/RowPotentialFixture.lean), [high prime-power exchange invariant](experiments/UpperPowerNeutral.lean), [band entropy recursion](experiments/RowEntropyProduct.lean), [scope and replay](experiments/RowPotentialGrid-REPLAY.md).

[Two prime-row phases exclude 12–68](experiments/RowCount1268.lean), [strict phase witnesses](experiments/RowCount1268Witness.lean), [distinct count-31 phases](experiments/RowCount1268Strict.lean), [scope and replay](experiments/RowCount1268-REPLAY.md).

[Weighted periodic contact barrier](experiments/WeightedStripCount.lean), [sieve threshold](experiments/WeightedContactSieveThreshold.lean), [bounded occupancy limitation](experiments/WeightedContactBoundedOccupancy.lean), [Peng audit and scope](experiments/WeightedContactBarrier-REPLAY.md).

[Four-site carry determinant](experiments/FourColumnDeterminant.lean), [actual nonunit-minor fixture](experiments/FourCarryFixture.lean), [scope and replay](experiments/FourCarryFixture-REPLAY.md).

[Dyadic contact branching restriction](experiments/DyadicColorBranch.lean), [scope and replay](experiments/DyadicColorBranch-REPLAY.md).

[Three-site carry determinant](experiments/ThreeColumnDeterminant.lean), [normalized floor transfer](experiments/ThreeColumnFloorTransfer.lean), [coprime actual quotient fixture](experiments/ThreeJointCarryFixture.lean), [two-carry Bézout principle](experiments/ThreeJointCarryAffine.lean), [scope and replay](experiments/ThreeJointCarryFixture-REPLAY.md).

[Dyadic harmonic pair divisibility](experiments/HarmonicDyadicTransfer.lean), [cyclic dyadic invariant](experiments/DyadicCycleInvariant.lean), [square-root scale bound](experiments/HighDyadicSquareBound.lean), [scope and replay](experiments/DyadicCycleInvariant-REPLAY.md).

[Target-pruned exact affine menu union](experiments/QuotaMenuUnion.lean), [scope and replay](experiments/QuotaMenuUnion-REPLAY.md).

[Strict positive-surplus quota example 15–98](experiments/AffineQuota1598.lean), [exact witnesses and budget](experiments/AffineQuota1598Witness.lean), [old gcd comparison](experiments/AffineQuota1598Count.lean), [scope and replay](experiments/AffineQuota1598-REPLAY.md).

[Equal residue column arithmetic](experiments/EqualResidueColumns.lean), [spacing and reduced carry](experiments/EqualResidueDistance.lean), [scope and replay](experiments/EqualResidueColumns-REPLAY.md).

[Harmonic cycle parity](experiments/HarmonicParityCycle.lean), [actual cycle transfer](experiments/HarmonicParitySCC.lean), [conditional layer budgets](experiments/HarmonicParityLayerBudget.lean), [scope and replay](experiments/HarmonicParitySCC-REPLAY.md).

[Sharper inverse harmonic potential](experiments/InverseHarmonicDepth.lean), [actual six-edge impossibility](experiments/InverseHarmonicTransfer.lean), [two largest-partner edges](experiments/TwoLargePartnerEdges.lean), [scope and replay](experiments/InverseHarmonicTransfer-REPLAY.md).

[Fixed-count fractional window witness](experiments/WindowCompleteBarrier.lean), [exact grid bracketing](experiments/ProtectedWindowInterpolation.lean), [scope and replay](experiments/ProtectedWindowInterpolation-REPLAY.md).

[Sorted marginal budget test](experiments/SurplusBudget.lean), [actual anchor marginal costs](experiments/AnchorMarginalCosts.lean), [quota exclusion](experiments/AnchorMarginalQuota.lean), [scope and replay](experiments/AnchorMarginalQuota-REPLAY.md).

[Exact fixed-gap-count modulus characterization](experiments/GapWordAffineExact.lean), [actual list transfer](experiments/GapWordListTransfer.lean), [surplus affine collapse](experiments/SurplusAffineCollapse.lean), [odd minimum pair collapse](experiments/MinCountPairCollapse.lean), [segment composition](experiments/GlobalSegmentAffine.lean), [scope and replay](experiments/SurplusAffineCollapse-REPLAY.md).

[Harmonic contact contraction](experiments/AdjacentWeightPairGap.lean), [uniform monochromatic chain depth](experiments/HarmonicChainDepth.lean), [scope and replay](experiments/HarmonicChainDepth-REPLAY.md).

[Minimum-count affine segment constraints](experiments/MinCountAffine.lean), [sharp single-switch paths](experiments/MinCountAffineSharp.lean), [scope and replay](experiments/MinCountAffine-REPLAY.md).

[Quantitative terminal smooth correction obstruction](experiments/SmoothTailMassBarrier.lean), [actual gap-list transfer](experiments/SmoothTailGapTransfer.lean), [Croot audit and scope](experiments/SmoothTailMassBarrier-REPLAY.md).

[Larger strict count-conditioned affine exclusion](experiments/AffineStrict1169.lean), [joint determinant congruence](experiments/JointCountMassCongruence.lean), [scope and replay](experiments/AffineStrict1169-REPLAY.md).

[Strict advantage of count-conditioned affine constraints](experiments/AffineCountStrict524.lean), [scope and replay](experiments/AffineCountStrict524-REPLAY.md).

[Peng fixed template exact contact](experiments/PengTemplateContact.lean), [independent menu sum gcd](experiments/AffineMenuAdd.lean), [scope and replay](experiments/PengTemplateContact-REPLAY.md).

[General high harmonic contact uniqueness](experiments/HighTriplePartnerContact.lean), [compositional affine menu gcd](experiments/AffineMenuMerge.lean), [actual count-conditioned exclusion](experiments/AffineCountFixture38.lean), [scope and replay](experiments/HighTriplePartnerContact-REPLAY.md).

[Parity average exact envelope](experiments/ParityAverageEnvelope.lean), [finite weighted correction](experiments/ParityAverageMass.lean), [convex target barrier](experiments/ParityAverageBracket.lean), [scope and replay](experiments/ParityAverageEnvelope-REPLAY.md).

[Disjoint two-site and forced singleton mass floor](experiments/CarrierPairCertificate.lean), [actual row 7 interval exclusion](experiments/CarrierRowFixture.lean), [three-block cycle order](experiments/ThreeNeutralCycleOrder.lean), [scope and replay](experiments/CarrierPairCertificate-REPLAY.md).

[High-prime double-contact obstruction](experiments/HighTripleDoubleContact.lean), [two-edge mixed-cycle transfer](experiments/HighTripleCycleTransfer.lean), [odd carrier pair mass floor](experiments/OddCarrierPairFloor.lean), [scope and replay](experiments/HighTripleDoubleContact-REPLAY.md).

[General maximal signed row transfer](experiments/SignedRowGeneral.lean), [arbitrary sparse exact mass zero](experiments/SparseSignedMass.lean), [positive occupancy floor](experiments/SparseRowAggregate.lean), [actual four-carrier factorization](experiments/ActualQuadrupleTransfer.lean), [mixed triple cycle and safe phases](experiments/MixedTriplePhaseOrder.lean), [scope and replay](experiments/SignedRowGeneral-REPLAY.md).

[Neutral triple ordering](experiments/NeutralTripleOrder.lean), [actual directed example](experiments/NeutralTripleFixture.lean), [four-carrier factor decoder](experiments/QuadruplePartnerBudget.lean), [narrow four-carrier sign and coprime filters](experiments/QuadrupleSignClassification.lean), [scope and replay](experiments/NeutralTripleOrder-REPLAY.md).

[Triple signed factorization](experiments/TripleFactorDecoder.lean), [divisor-count partner budget](experiments/TriplePartnerBudget.lean), [actual triple transfer](experiments/ActualTripleFactor.lean), [exact high-prime cancellation](experiments/ActualTripleExact.lean), [scope and replay](experiments/TripleFactorDecoder-REPLAY.md).

[Exact short even-power cycle obstruction](experiments/ReflectionShortExact.lean), [reflection carrier CRT uniqueness](experiments/ReflectionCRTUnique.lean), [excluded equal-square example](experiments/ReflectionActualFourFixture.lean), [reverse order exclusion](experiments/ReflectionCRTReverse.lean), [scope and replay](experiments/ReflectionMod24-REPLAY.md).

[Two-carrier exact reflection](experiments/TwoCarrierReflection.lean), [arbitrary changed-run cycle obstruction](experiments/ReflectionRunCycle.lean), [alternating prime-power discrepancy](experiments/ReflectionCycleArithmetic.lean), [sparse residual mass gap](experiments/SparseRowGap.lean), [scope and replay](experiments/TwoCarrierReflection-REPLAY.md).

[Exact local signed denominator](experiments/LocalSignedGrid.lean), [cross-block compensation](experiments/CrossBlockGrid.lean), [terminal mask separation](experiments/LocalGridSeparation.lean), [joint halo-row test](experiments/TerminalHaloRowGeneric.lean), [actual three-row example](experiments/TerminalHaloRowFixture.lean), [scope and replay](experiments/LocalSignedGrid-REPLAY.md).

[Mixed-parity omissions outside high support](experiments/TerminalMixedParity.lean), [unique dyadic contact obstruction](experiments/TerminalDyadicGrid.lean), [quantitative prime-band count](experiments/TerminalParityLogCount.lean), [explicit logarithmic budget](experiments/TerminalParityBudget.lean), [scope and replay](experiments/TerminalMixedParity-REPLAY.md).

[Quantitative growing reserve obstruction](experiments/LogarithmicReserveScale.lean), [effective pruned density and conditional absorption](experiments/InteriorRobustAbsorption.lean), [neighbor prime count reductions](experiments/NeighborPrimeCountReduce.lean), [scope and replay](experiments/PrunedRobustAbsorber-REPLAY.md).

[Exact chain halo](experiments/HaloChainExact.lean), [eventual complete-reserve obstruction](experiments/EventuallyPrunedReserve.lean), [growing forced omissions](experiments/PrunedReserveMany.lean), [finite arbitrary-grid exclusion](experiments/PrunedReserveFiniteFixture.lean), [scope, attribution and replay](experiments/PrunedReserveHalo-REPLAY.md).

[Alternating representative recovery](experiments/AlternatingCarryComponents.lean), [adaptive integer branch](experiments/CarryFirstFractionalCut.lean), [labeled-component vertex bound](experiments/ComponentLabelsVertex.lean), [one-unit absorption capacity](experiments/OneUnitCapacityConsequence.lean), [scope and replay](experiments/ComponentVertexAbsorption-REPLAY.md).

[Integer left inverse](experiments/SparseIntegerLattice.lean), [two-site binary carry](experiments/TwoSiteActualCarry.lean), [three-site limitation](experiments/TripleBinaryCarryBarrier.lean), [arbitrary sparse adaptive carry](experiments/AdaptiveSparseRemainder.lean), [scope and replay](experiments/TwoSiteSparseCarry-REPLAY.md).

[Target-conditioned weighted dual](experiments/TargetConditionedDual.lean), [protected one-site fractional barrier](experiments/ProtectedEvenConvexBarrier.lean), [four dyadic carries](experiments/DyadicReciprocalCarry.lean), [scope and replay](experiments/SingleSiteConvexBarrier-REPLAY.md).

[Weighted overlapping contact dual](experiments/WeightedContactDual.lean), [actual forced-anchor exclusion](experiments/ForcedDebt171Transfer.lean), [exact mass floor and geometry control](experiments/ForcedDebt171Control.lean), [scope and replay](experiments/WeightedContactDual-REPLAY.md).

[Joint contact-mass dual bound](experiments/ContactMassDebt.lean), [actual five-row example](experiments/ContactDebtPartition171.lean), [grid-rounded row lower bound](experiments/ContactDebtGridLower171.lean), [scope and replay](experiments/ContactDebt171-REPLAY.md).

[Eventual unit integer step in unrestricted terminal rows](experiments/TerminalStepUnitUnconditional.lean), [no shared nontrivial modulus](experiments/TerminalUnitNoLinearObstruction.lean), [scope and replay](experiments/TerminalUnit-REPLAY.md).

[Prime-subset collisions](experiments/PrimeCofactorCollision.lean), [terminal-row polynomial step bound](experiments/EventuallyTerminalStepBound.lean), [conditional composite coverage reduction](experiments/TerminalStepCompositeCoverage.lean), [protected even reserve bridge](experiments/EvenReserveExactTarget.lean), [scope and replay](experiments/PrimeCollision-REPLAY.md).

[Actual terminal-row saturation](experiments/TerminalRowLCMSaturation.lean), [integer unit-step criterion](experiments/UnitStepCriterion.lean), [unit-step menu hole](experiments/ActualCofactorMenuUnitExample.lean), [scope and replay](experiments/TerminalRowLCMSaturation-REPLAY.md).

[Integer difference lattice](experiments/IntrinsicIntegerLattice.lean), [combined mass envelope](experiments/IntegerLatticeEnvelope.lean), [strict fixture](experiments/IntegerEnvelopeFixture.lean), [large-row grid-layer persistence](experiments/EventuallyMenuLayerSaturation.lean), [scope and replay](experiments/EventuallyMenuGridBarrier-REPLAY.md).

[Intrinsic mass grids](experiments/IntrinsicMassGrid.lean), [high-row cascade](experiments/HighRowMassCascade.lean), [actual-list transfer](experiments/HighRowMassTarget.lean), [exact mask recovery](experiments/HighRowMaskRecovery.lean), [affine menu fixed point](experiments/AffineMassFixedPoint.lean), [scope and replay](experiments/HighRowMassCascade-REPLAY.md).

[Forced-site affine grid pruning](experiments/AffineSharedGrid.lean), [conditional 12–93 exclusion](experiments/AffineGap93.lean), [safe combined sweep](experiments/AffineGapSweep.lean), [menu difference grids](experiments/AffineMenuGrids.lean), [three-menu cascade](experiments/AffineMassCascade.lean), [scope and replay](experiments/AffineMassCascade-REPLAY.md).

[Arbitrary row grid restriction](experiments/GeneralSharedGridPrune.lean), [automatic exact cascade](experiments/AutomaticCascade90.lean), [order-independent fixed point](experiments/AutomaticGridGreatestFixed.lean), [additional conditional branch](experiments/AutomaticCascade113.lean), [scope and replay](experiments/AutomaticGridGreatestFixed-REPLAY.md).

[Complementary grid modulus](experiments/ActualSharedGridNumerator.lean), [iterated exact pruning](experiments/SharedGridRowPrune.lean), [conditional branch exclusion 286–575](experiments/SharedGridCascade575.lean), [scope and replay](experiments/SharedGridCascade575-REPLAY.md).

[Unconditional analytic bridge](experiments/MatveevInteriorUnconditional.lean), [interior near-solution theorem with exceptional pair bound](experiments/MatveevInteriorDensity.lean), [scope, replay and upstream attribution](experiments/MatveevInteriorDensity-REPLAY.md). The pinned Matveev dependency was rebuilt locally from source. This theorem is about approximate mass and watched prime integrality, not exact sum one.

[Exceptional endpoint pair bound](experiments/TopEndpointPairBudget.lean), [rounding on exact residual grids](experiments/ExactGridNearTarget.lean), [watched prime residual grid](experiments/WatchedResidualGrid.lean), [growing residual grid barrier](experiments/ResidualGridLarge.lean), [scope and replay](experiments/ResidualGridLarge-REPLAY.md).

[Interior mass at growing scales](experiments/InteriorGrowingMass.lean), [explicit asymptotic power separation](experiments/GrowingTopPowerCriterion.lean), [four-base Matveev specialization](experiments/FourBaseMatveevSpecialization.lean), [conditional integration](experiments/MatveevInteriorConditional.lean), [scope and attribution](experiments/MatveevInteriorConditional-REPLAY.md).

[Explicit protected reserve budget](experiments/ProtectedBudgetFromCutoff.lean), [growing prime reserve rate](experiments/GrowingProtectedBudget.lean), [mass interpolation outside exceptions](experiments/ProtectedMassOutsideExceptions.lean), [logarithmic mass conditions](experiments/LogProtectedMass.lean), [scope and replay](experiments/ProtectedMassOutsideExceptions-REPLAY.md).

[Protected arbitrary baseline completion](experiments/BaselineProtectedPool.lean), [shared actual digit reserve](experiments/PreallocatedActualDigitPool.lean), [full-precision mass target](experiments/SievedMassTarget.lean), [scope and replay](experiments/SievedMassTarget-REPLAY.md).

[Full-precision small core](experiments/FullPrecisionSmallCore.lean), [growing-prime small core](experiments/GrowingPrimeSmallCoreRate.lean), [conditional arithmetic separation](experiments/FullPrecisionOutsideExceptions.lean), [contact menu dominance](experiments/ContactMenuDominance.lean), [scope and replay](experiments/FullPrecisionSmallCore-REPLAY.md).

[Exact isolated-row decomposition](experiments/HighCoreRowIff.lean), [indexed prime saturation](experiments/IndexedPrimeSaturation.lean), [actual digit sweep](experiments/HighValuationSweep.lean), [polynomial-size exact high-core theorem](experiments/HighSmallCoreTheorem.lean), [scope and replay](experiments/HighSmallCoreTheorem-REPLAY.md).

[Explicit growing-prime rate](experiments/JointSievedExplicitRate.lean), [PNT-based growing-prime theorem](experiments/GrowingPrimeSieveTheorem.lean), [quadratic high contact core](experiments/HighCorePowerScale.lean), [exact residue split](experiments/HighCoreResidueReduction.lean), [scope and replay](experiments/GrowingPrimeSieveTheorem-REPLAY.md).

[Actual cofactor inclusion-exclusion sieve](experiments/ActualCofactorSieve.lean), [sieved digit correction](experiments/JointActualSievedDigitStep.lean), [complete improved bounded test](experiments/JointSievedCutoff.lean), [joint affine mass grid](experiments/JointAffineMassGrid.lean), [scope and replay](experiments/ActualCofactorSieve-REPLAY.md).

[Joint sparse feasibility](experiments/JointSweepMassBudget.lean), [growing prime set budget](experiments/JointGrowingPrimeBudget.lean), [exact mass loss](experiments/JointSparseMassLoss.lean), [cofactor quotient transfer](experiments/ClearedRowQuotientTransfer.lean), [sieve reserve lower bound](experiments/JointSieveReserveBound.lean), [scope and replay](experiments/JointSparseMassLoss-REPLAY.md).

[Joint fixed-prime finite equivalence](experiments/JointFixedPrimeIff.lean), [automatic cutoff and bounded test](experiments/JointCutoffExistence.lean), [scope and replay](experiments/JointFixedPrimeIff-REPLAY.md).

[Joint high-test necessity](experiments/JointHighTestNecessity.lean), [actual simultaneous repair step](experiments/JointActualDigitStep.lean), [sorted layer count](experiments/JointSortedLayerCount.lean), [explicit integer reserve budget](experiments/JointLayerActualBudget.lean), [scope and replay](experiments/JointCRTReserve-REPLAY.md).

[Exact dyadic endpoint criterion](experiments/DyadicEndpointIff.lean), [general prime top-two criterion](experiments/PrimeTwoLayerEndpointIff.lean), [constant-size bound](experiments/PrimeTopTwoSize.lean), [scope and replay](experiments/PrimeTwoLayerEndpointIff-REPLAY.md).

[Maximal prime-power row target coverage](experiments/MaximalPrimeRowPrescribed.lean), [dyadic neighbor local limitation](experiments/DyadicNeighborLocalBarrier.lean), [second-layer endpoint exclusion](experiments/SecondDyadicEndpointExclusion.lean), [bounded-multiple contact](experiments/BoundedMultipleContact.lean), [scope and replay](experiments/TerminalTopRowCoverage-REPLAY.md).

[Full binary repair](experiments/ActualFullDyadicRepair.lean), [unconditional odd-endpoint binary feasibility](experiments/DyadicRepairOddEndpoints.lean), [dyadic neighbor factor bound](experiments/DyadicNeighborFactorBound.lean), [scope and replay](experiments/ActualFullDyadicRepair-REPLAY.md).

[Simultaneous mixed-parity ordinary-prime repair](experiments/ActualOddBackboneTargets.lean), [exact combined fixture](experiments/MixedOddRepairFixture.lean), [arithmetic-forced parity anchors](experiments/ActualParityForcedAnchors.lean), [lower dyadic-layer availability](experiments/DyadicInteriorAvailability.lean), [scope and replay](experiments/ActualOddBackboneTargets-REPLAY.md).

[Weighted distance geometry barrier](experiments/WeightedPengBarrier.lean), [mixed-parity exact repair](experiments/MixedParityRepairActual.lean), [actual odd reserve coverage](experiments/OddRowActualTarget.lean), [two-class row slicing](experiments/ParityQuotaSlice.lean), [scope and replay](experiments/WeightedDistanceBarrier-REPLAY.md).

[Cardinality-sliced certificates](experiments/CardinalitySliceRow.lean), [two actual fixtures](experiments/CardinalitySliceFixture.lean), [eventual full target coverage](experiments/EventuallyModerateCoverage.lean), [dyadic backbone obstruction](experiments/EvenBackboneBarrier.lean), [scope and replay](experiments/CardinalitySliceRow-REPLAY.md).

[Full modular target coverage](experiments/TargetCoverageBudget.lean), [simultaneous backbone repairs](experiments/TargetParityBackbone.lean), [forced row interval and quota](experiments/ForcedRowQuotaTarget.lean), [bilateral exact sum-one criterion](experiments/EndpointHalfMass.lean), [scope and replay](experiments/TargetFourierCount-REPLAY.md).

[One-sided shifted-prime criterion](experiments/OneSidedLogThreshold.lean), [distinct successor exceptions](experiments/OneSidedExceptionCount.lean), [weighted row contacts](experiments/ActualContactScoreBudget.lean), [exact row rigidity fixture](experiments/ContactDegreeRigidityFixture.lean), [Croot deletion geometry](experiments/CrootDeletionContact.lean), [scope and replay](experiments/OneSidedPrimeContact-REPLAY.md).

[Recursive entropy budget](experiments/RecursiveEntropyBudget.lean), [interval LCM reserve limitation](experiments/NarrowReserveGridBarrier.lean), [delayed terminal choices](experiments/DelayedTerminalChoice.lean), [separate-band criterion](experiments/ActualSeparateBand.lean), [exact example](experiments/SeparateBandFixture.lean), [scope and replay](experiments/RecursiveEntropyBudget-REPLAY.md).

[Terminal signed correction budget](experiments/TerminalSignedBudget.lean), [narrow cofactor entropy](experiments/TerminalNarrowEntropy.lean), [distinct-sum factorization](experiments/TerminalEntropyPrimeFactor.lean), [scope and replay](experiments/TerminalEntropyFactor-REPLAY.md).

[Endpoint-sensitive contact criterion](experiments/ActualBandContactCount.lean), [six-to-one exception fixture](experiments/TerminalEntropyImprovedFixture.lean), [terminal digit barrier](experiments/TerminalDigitBudget.lean), [scope and replay](experiments/ActualBandContactCount-REPLAY.md).

[Compact power-layer correction](experiments/UpperLayerCorrection.lean), [actual two-layer proper-power sweep](experiments/ProperSweepGapTransfer.lean), [CRT blocking budget](experiments/ContactPeriodBudget.lean), [ascending grid eligibility](experiments/AscendingLayerBudget.lean), [scope and replay](experiments/UpperLayerCorrection-REPLAY.md).

[Compact digit refinement](experiments/CompactDigitRefinement.lean), [actual 1009 prime-row compression](experiments/CompactOrdinaryFixture.lean), [alternative-site protection](experiments/SparseDigitProtection.lean), [two-site refinement](experiments/PairRefineActual.lean), [scope and replay](experiments/CompactDigitRefinement-REPLAY.md).

[Robust blocked digit refinement](experiments/BlockedGroupDigitRefine.lean), [dilation protection](experiments/DilationProtection.lean), [scaled consecutive seed](experiments/ScaledSeedFixture.lean), [240-point exact repair](experiments/CheapActualDigitFixture.lean), [scope and replay](experiments/BlockedGroupDigitRefine-REPLAY.md).

[Protected high-reserve exact correction](experiments/ProtectedHighReserveCorrection.lean), [finite reserve hierarchy](experiments/ReserveHierarchy.lean), [actual 63-point repair fixture](experiments/ActualReserveFixture.lean), [kernel numerator grid](experiments/KernelMassGrid.lean), [scope and replay](experiments/ProtectedHighReserveCorrection-REPLAY.md).

[Uniform actual high-congruence interpolation](experiments/CanonicalHighMassDensity.lean), [exact crossing criterion](experiments/ExactLatticeCrossing.lean), [resolution barrier](experiments/HighResolutionBarrier.lean), [scope and replay](experiments/CanonicalHighMassDensity-REPLAY.md).

[Actual high-test path transfer](experiments/ActualHighPathTransfer.lean), [tall ordinary row partition and budget](experiments/ActualRowClassBudget.lean), [exceptional contact count](experiments/ExceptionalContactCount.lean), [scope and replay](experiments/ActualHighPathTransfer-REPLAY.md).

[Bounded classified sink-path interpolation](experiments/ActualInterpolationTolerance.lean), [pure primitive row bound](experiments/PrimitivePureRowBudget.lean), [actual sum-one affine cut](experiments/ActualSumOneAffineCut.lean), [scope and replay](experiments/SinkStepBudget-REPLAY.md).

[Actual passing-mask support transfer](experiments/ActualOrdinaryPeeling.lean), [actual affine residual rejection](experiments/ActualAffineResidualRejection.lean), [scope and replay](experiments/ActualHighPrimeNormalization-REPLAY.md).

[Actual peeled support and mass step](experiments/ActualPeeledSparsity.lean), [affine exact cut grid](experiments/AffineCutFamily.lean), [example](experiments/AffineCutFixture.lean), [sparse target denominator budget](experiments/ResidualTargetGridBudget.lean), [scope and replay](experiments/PeeledActualHighRows-REPLAY.md).

[Fixed-tolerance high-row support theorem](experiments/FixedToleranceHighRows.lean), [actual cofactor-grid transfer](experiments/CofactorGridTransfer.lean), [gap-valid exact mass experiments](experiments/ActualRowFixtureMass.lean), [scope and replay](experiments/FixedToleranceHighRows-REPLAY.md).

[Eventual dyadic tall-row selection](experiments/ActualDyadicFourierBudget.lean), [shared grid peeling](experiments/SharedGridFamilyPeeling.lean), [three-row example](experiments/SharedGridPeelingExample.lean), [scope and replay](experiments/EventuallyDyadicBudget-REPLAY.md).

[Short prime row estimate](experiments/ActualShortPrimeRows.lean), [proper power budget](experiments/ProperPowerHeightBudget.lean), [combined support](experiments/CombinedHighSupport.lean), [smooth reservoir obstruction](experiments/SmoothReservoirCRT.lean), [scope and replay](experiments/DyadicShortRowBudget-REPLAY.md).

[Explicit elementary divisor growth](experiments/DivisorPowerBudget.lean), [aggregate high Fourier row theorem](experiments/ActualHighFourierFamily.lean), [two-sign mass bound](experiments/TallMixedMassBudget.lean), [scope and replay](experiments/TallRowBudget-REPLAY.md).

[Composite inverse rows and explicit cubic Fourier support bound](experiments/CoprimeFourierBudget.lean), [scope and replay](experiments/UnitInverseEnergy-REPLAY.md).

[Exact finite Fourier count](experiments/SubsetFourierExact.lean), [actual inverse-row energy and divisor bound](experiments/InverseFourierDivisorTransfer.lean), and [idealized sieve limitation](experiments/SieveMomentBarrier.lean). [Scope and replay](experiments/SubsetFourierExact-REPLAY.md).

[Pure neutral peeling and mixed core](experiments/SignedBlockPeelingPartition.lean), [aggregate core bound](experiments/PeeledSupportFamilies.lean), [sparse signed cofactor neutrality](experiments/SparseCofactorNeutral.lean), and [contact-degree plus isolated-site bound](experiments/RowDegreeDeficit.lean). [Scope and replay](experiments/PureZeroPeeling-REPLAY.md).

[Constructive sink-block order](experiments/SinkPathMixedActual.lean), [cyclic mixed block budget](experiments/CyclicBlockMixed.lean), [alternating difference runs](experiments/EvenRunMatching.lean), and [deficient-matching grid neutrality](experiments/DeficientRowJointNeutral.lean). [Scope and replay](experiments/SinkReachability-REPLAY.md).

[Mixed gap closure](experiments/MixedGapClosure.lean), [block implication graph](experiments/MixedBlockImplications.lean), [safe block paths](experiments/MixedBlockSafePath.lean), and [exact matched-row mass neutrality](experiments/MatchedRowJointNeutral.lean). [Scope and replay](experiments/MixedGapClosure-REPLAY.md).

[Nested primitive restoration](experiments/NestedPrimitiveChain.lean), [real row connectivity barrier](experiments/ElevenRowActual.lean), [actual S-unit support rank transfer](experiments/ActualSupportRank.lean), and [separator component budget](experiments/SeparatorRankBudget.lean). [Scope and replay](experiments/PassingMaskNested-REPLAY.md).

[Minimal high-test masks](experiments/HighMaskMinimalActual.lean), [zero-sum-free clear parity classes](experiments/MinimalClearRowBound.lean), [reciprocal mass envelope](experiments/ClearReciprocalMass.lean), and [active-site conditional bound](experiments/MinimalMassBarrier.lean). [Scope and replay](experiments/HighMaskMinimal-REPLAY.md).

[Affine contact barrier](experiments/AffineContactBarrier.lean), [automatic prime contact fiber bounds](experiments/ActualContactFibers.lean), [weighted original-list reduction](experiments/ActualWeightedContact.lean), and [exact shifted divisor correlation](experiments/WeightedContactAllScale.lean). [Scope and replay](experiments/WeightedContactReduction-REPLAY.md).

[Distinct reciprocal-sum entropy](experiments/ReciprocalEntropySmooth.lean), [smooth LCM factorization](experiments/SmoothGridFactorization.lean), [original-list prime exceptions](experiments/ActualHighPrimeExceptions.lean), and [end-to-end contact reduction](experiments/ActualEntropyContact.lean). [Scope and replay](experiments/ReciprocalEntropySplit-REPLAY.md).

[Maximal high-test mask](experiments/HighMaskDisjointActual.lean), [zero-sum-free omissions](experiments/HighMaskZeroFreeBound.lean), [distinct numerator exception budget](experiments/HighPrimeExceptionGrowth.lean), and [adjacent contact reduction](experiments/HighExceptionContact.lean). [Scope and replay](experiments/HighMaskMaximal-REPLAY.md).

[Rosa-inspired exact high-test reduction](experiments/HighRowAllScaleBridge.lean), [disjoint high-prime rows](experiments/HighPrimeDisjoint.lean), [parity-specific prime anchors](experiments/ParityPrimeAnchors.lean), and [finite discrepancy transfer](experiments/ParityAnchorExceptions.lean). [Scope and attribution](experiments/HighCongruenceReduction-REPLAY.md).

[Bounded interacting core](experiments/FrozenCoreEndToEnd.lean), [exact positive bitset](experiments/FrozenPositiveBitset.lean), and [40-site residual fixture](experiments/FrozenCoreFixture.lean). [Scope](experiments/FrozenCoreBound-REPLAY.md).

[Free-site reciprocal quantum](experiments/FrozenFreeQuantum.lean), [exact mass lattice](experiments/FrozenQuantumSum.lean), [bounded close-pair count](experiments/FrozenClosePairs.lean), and [isolated exact residual reduction](experiments/FrozenResidualExact.lean). [Scope](experiments/FrozenFreeQuantum-REPLAY.md).

[Variable-cardinality joint residue interpolation](experiments/FrozenVariableMass.lean), [modulus resolution barrier](experiments/FrozenProductResolution.lean), and [actual 210 example](experiments/FrozenVariableExample.lean). [Scope](experiments/FrozenVariableCard-REPLAY.md).

[Single-charge frozen margin](experiments/FrozenSingleChargeTransfer.lean), [weighted left envelope](experiments/FrozenGreedyWeighted.lean), [weighted right envelope](experiments/FrozenGreedyTailWeighted.lean), and [joint product support](experiments/FrozenProductSupport.lean). [Scope](experiments/FrozenSingleCharge-REPLAY.md).

[Incremental frozen envelopes](experiments/IncrementalFrozenEnvelope.lean), [span-sensitive mass bound](experiments/FrozenGreedySpan.lean), and [location-dependent prefix control](experiments/FrozenGreedyLocal.lean). [Scope](experiments/IncrementalFrozenEnvelope-REPLAY.md).

[Greedy prefix dominance](experiments/GreedyPrefixDominance.lean), [frozen maximum mass](experiments/FrozenGreedyEnvelope.lean), [frozen minimum mass](experiments/FrozenTwoSidedEnvelope.lean), [interior envelope transfer](experiments/FrozenEnvelopeInterior.lean), and [simultaneous frozen-row interpolation from the original envelope](experiments/FrozenEnvelopeSimultaneous.lean). [Scope](experiments/FrozenGreedy-REPLAY.md).

[Actual fixed-precision row support](experiments/FrozenSupportActual.lean), [frozen support and spacing](experiments/FrozenRowUnion.lean), [sharper prime-conditioned spacing](experiments/PrimeAllowed42.lean), [actual frozen modular interpolation](experiments/FrozenRowsPrimeInstantiation.lean), and [prefix reciprocal-mass margin](experiments/FrozenEnvelopeMass.lean). [Scope](experiments/FrozenRows-REPLAY.md).

[Exact residue slide components](experiments/ResidueRunComponents.lean), [canonical labels](experiments/ResidueRunLabels.lean), [cumulative occupancy](experiments/ResidueRunOccupancy.lean), [within-component mass](experiments/ResidueRunMass.lean), [collective move barrier](experiments/CollectiveMoveBarrier.lean), [reciprocal row counterexample](experiments/ReciprocalRowDisconnection.lean), and [adjacent top prime pair](experiments/TopPrimePairWindow.lean). [Scope](experiments/ResidueRunComponents-REPLAY.md).

[Conditioned hole connectivity](experiments/ConditionedHolePath.lean), [bounded-step mass](experiments/ConditionedConnectivity.lean), [actual conditioned interpolation](experiments/ActualConditionedBracket.lean), [uniform prime-conditioned spacing](experiments/PrimeAllowedSites.lean), and [joint singleton-prime-conditioned example](experiments/ConditionedRemote75.lean). [Scope](experiments/ConditionedHolePath-REPLAY.md).

[Separated phase runs](experiments/PhaseRunCount.lean), [quantitative prime run count](experiments/QuantitativePrimeRuns.lean), [actual two-sided run mass penalty](experiments/ActualRunCountMass.lean), [quantitative mass margin](experiments/PrimeRunMassMargin.lean), [nearby length exclusion](experiments/PrimeRunLengthMargin.lean), and [uniform safe residue](experiments/ForcedHoleCongruence.lean). [Scope](experiments/PhaseRunCount-REPLAY.md).

[Quantitative block exception transfer](experiments/QuantitativePhaseBlocks.lean), [actual prime grid](experiments/QuantitativePrimePhase.lean), and [reciprocal mass margin](experiments/PrimePhaseMass.lean). [Scope and analytic references](experiments/QuantitativePhaseBlocks-REPLAY.md).

[Moving hole geometry and exact step mass](experiments/HoleInterpolation.lean), [finite mass bracketing](experiments/FiniteMassBracketing.lean), [fixed-cardinality path approximation](experiments/HolePathBracket.lean), [phase defect limit](experiments/HolePhaseDefects.lean), [opposite parity omissions](experiments/ForbiddenParityPhases.lean), [ordinary PNT phase count](experiments/TailPrimePhaseCount.lean), and [two-region arithmetic exclusion](experiments/TwoPhase73.lean). [Scope](experiments/HoleInterpolation-REPLAY.md).

[Safe-site density](experiments/SafeDensity.lean), [prime alignment limitation](experiments/PrimeAlignmentBarrier.lean), [finite example](experiments/PhaseBarrierCount.lean), [high-prime incidence](experiments/PrimeIncidenceBudget.lean), [row isolation](experiments/RowIsolationBarrier.lean), [rich-row bounds](experiments/PrimeRichCounting.lean), [mass and density](experiments/MassSafeDensity.lean), [omitted mass](experiments/WeightedOccupancyLoss.lean), and [joint remote example](experiments/JointRemote58.lean). [Scope](experiments/PrimeAlignment-REPLAY.md).

[Generic remote swap geometry](experiments/IndependentGapGeometry.lean), [unconditional gap-cube size](experiments/GapNominations.lean), [remote arithmetic example](experiments/RemoteSwap78.lean), [distinct prime-row matching](experiments/HighPrimeRemotePairs.lean), [actual row geometry](experiments/HighPrimeRemoteGeometry.lean), and [matched-row modular packing](experiments/HighPrimeRemoteMasks.lean). [Scope](experiments/GapCube-REPLAY.md).

[Integer growth threshold](experiments/GreedyIntegerThreshold.lean), [disjoint zero-sum packing](experiments/ZeroFlipPacking.lean), [primitive and exponential mask bounds](experiments/GreedyPackedRows.lean), [signed inverse multiplicity transfer](experiments/ResidueMultiplicityPacking.lean), [gap-safe packing](experiments/GapSafePackedRows.lean), [two-row cube test](experiments/TwoRowCube159.lean), and [rank-conflict dual](experiments/RankConflictDual.lean). [Scope](experiments/PackedRows-REPLAY.md).

[Translation growth average](experiments/ResidueGrowthAverage.lean), [exact greedy expansion](experiments/GreedyResidueExpansion.lean), [zero-sum block guarantee](experiments/GreedyZeroSumBlock.lean), [positional flip transfer](experiments/GreedyFlipTransfer.lean), [conditional Olson transfer](experiments/OlsonCubeTransfer.lean), and [rank-window numerical certificate](experiments/SpacedLYM20.lean). [Scope and references](experiments/GreedyZeroSum-REPLAY.md).

[Primitive zero-sum cube cover](experiments/PrimitiveZeroDecomposition.lean), [non-affine cube limitation](experiments/NonAffineCube114.lean), [rank-window LYM](experiments/SpacedMenuLYM.lean), [translation growth](experiments/ResidueTranslationGrowth.lean), [coupled arithmetic flips](experiments/CoupledFlip70.lean), and [exact gap implications](experiments/GapFlipImplications.lean). [Scope](experiments/PrimitiveCubes-REPLAY.md).

[Independent zero-sum flip lower bound and mass decomposition](experiments/IndependentZeroFlips.lean), [four-mask exact compression](experiments/FourMask67.lean), [six-mask non-affine obstruction](experiments/NonAffineMenu114.lean), and [nested residue rank spacing](experiments/ResidueMenuSpacing.lean). [Scope](experiments/MultiMask-REPLAY.md).

[Transfer to exact two-mask rows](experiments/PrimitivePackingSignedTransfer.lean), [signed inverse multiplicity at most two](experiments/SignedResidueMultiplicity.lean), and [independent six-entry mod-11 multiset check](experiments/PrimitiveSix11Enumeration.lean).

[Two independent signed components](experiments/TwoComponent109List.lean), [common divisor and dominant interval tests](experiments/TwoComponentSieve.lean), [primitive translated-menu packing](experiments/PrimitiveMenuPacking.lean), [distinct triple menu](experiments/DistinctTripleMenu.lean), [triple packing](experiments/PrimitiveTriplePacking.lean), and [six-site obstruction modulo 11](experiments/PrimitiveSix11.lean). [Scope](experiments/TwoComponent109-REPLAY.md).

[Independent component signed-sum decoder](experiments/ComponentImbalanceSum.lean) and [primitive row length bound via proper prefix sums](experiments/PrimitiveRowLength.lean). A zero imbalance can be discarded from the mass equation, subject to the other constraints.

[Exact signed component](experiments/SignedComponent100List.lean), [squared imbalance decoder](experiments/SignedImbalanceDecoder.lean), [primitive signed zero-sum](experiments/PrimitiveSignedRow.lean), and [disjoint component mass neutrality](experiments/SignedComponentNeutral.lean). [Scope](experiments/SignedComponent100-REPLAY.md).

[Two exact mass choices in a signed component](experiments/SignedMaskMass.lean), [three- and four-cofactor ratio restrictions](experiments/SignedThreeCofactorRatio.lean), and [bounded-height three-row obstruction](experiments/ComplementaryRowObstruction.lean). The last result is conditional on the stated integer-height and interval-ratio hypotheses.

[Five-prime projected cycle](experiments/ProjectedFive625Gap.lean), [drop-one controls](experiments/ProjectedFive625Controls.lean), [signed mask compression and central target](experiments/SignedMaskCompression.lean), and [direct two-carrier cycle barrier](experiments/DirectSwitchCycleBarrier.lean). [Scope](experiments/ProjectedFive625-REPLAY.md).

[General projected odd-cycle contradiction](experiments/ProjectedOddCycleLift.lean): conditional private menus satisfying the exact-one criterion forbid any odd cycle.

[Exact private-witness gluing](experiments/ProjectedPrivateGluing.lean): independently chosen row-private variables can be eliminated without losing information about the shared variables.

[Projection criterion](experiments/ProjectedExactOne.lean), [high-prime row](experiments/ProjectedHighRowGap.lean), [switch projection](experiments/ProjectedSwitch13Gap.lean), and [genuine high-prime projected triangle](experiments/ProjectedTriangle240List.lean). [Scope](experiments/ProjectedTriangle240-REPLAY.md).

[Genuine three-prime exact-one triangle](experiments/ExactOneTriangle.lean), [gap-valid ordered list transfer](experiments/ExactOneTriangleGap.lean), [general odd-cycle contradiction and high-prime limitation](experiments/ExactOneRowGeometry.lean). [Scope](experiments/ExactOneTriangle-REPLAY.md).

[Joint gap and modular branch exclusion](experiments/JointGap16List.lean), [exact witnesses and three necessary gap clauses](experiments/JointGap16.lean), [weighted edge packing](experiments/WeightedCompensationEdges.lean), and [LCM row occupancy bound](experiments/RowMassCount.lean). [Scope](experiments/JointGap16-REPLAY.md).

[114-switch cascade](experiments/BlockCascade114List.lean), [pairwise witnesses](experiments/Cascade114Pairs.lean), [generic reciprocal transfer](experiments/GenericSwitchMass.lean), [rounded deficit count](experiments/RoundedCompensation.lean), [conditional strict rounding triangle](experiments/RoundedTriangle.lean), and [occupancy-to-adjacency constraints](experiments/CompensationAdjacency.lean). [Scope](experiments/BlockCascade114-REPLAY.md). [Odd-cycle rounded count](experiments/OddCycleCount.lean) and weighted edge occupancy strengthen conditional mass constraints.

[Exact block target recovery](experiments/BlockTargetRecovery.lean), [28-switch target rejection](experiments/BlockTarget28.lean), [compensation deficit bound](experiments/CompensationDeficit.lean), [adjacent pair incremental costs](experiments/CompensationPairCost.lean), and [complete small subset menus](experiments/SmallSubsetMenu.lean). [Scope](experiments/BlockTargetRecovery-REPLAY.md).

[General staged block certificate](experiments/BlockPeeling.lean), [28-switch exact injectivity](experiments/BlockPeeling28List.lean), [singleton barrier](experiments/BlockPeeling28Barrier.lean), [wrapping three-switch core](experiments/BlockPeeling7.lean), and [22-switch exact target exclusion](experiments/BlockPeeling22List.lean). [Scope](experiments/BlockPeeling-REPLAY.md). [Semiprime compensation](experiments/SemiprimeCompensation.lean) proves two distinct mandatory arithmetic partners for a selected semiprime above half the endpoint. [Scope](experiments/SemiprimeCompensation-REPLAY.md).

[Four-row junction contradiction](experiments/QuadJunction.lean), [proper-triple menu witnesses](experiments/QuadJunctionMenu.lean), [actual reciprocal-list transfer](experiments/QuadJunctionList.lean), [exact theta interfaces](experiments/ThetaInterface.lean), [triple collision classification](experiments/TripleCofactorRigidity.lean), and [background grid obstruction](experiments/ComponentGridResidual.lean). [Scope](experiments/QuadJunction-REPLAY.md). [Valuation peeling](experiments/ValuationPeeling.lean) certifies exact and modular rigidity with a fresh clearing scale at each step, provided the full clearing sum is below the modulus.

[Exact binary cycle composition](experiments/BooleanCycleExact.lean), [surjective cycle classification](experiments/CycleSurjectiveClassification.lean), [overlapping cycle geometry](experiments/ThetaContactFixture.lean), [actual residual cycle](experiments/HighCycleResidual.lean), [gap and mass transfer](experiments/HighCycleGap.lean), and [signed inverse pair rigidity](experiments/HighPrimePairRigidity.lean). [Scope](experiments/BooleanCycleExact-REPLAY.md).

[Effective prime-power switch contacts](experiments/SwitchEffectivePower.lean), [sparse contact geometry](experiments/HighRowContact.lean), and [transformed switch-pair discriminant](experiments/SwitchProductDiscriminant.lean) give exact structural limits and a new target rejection. [Scope](experiments/HighRowContact-REPLAY.md). [Single-interface gluing](experiments/SingleInterfaceGluing.lean) proves exact pruning of a leaf row when both shared bit values are extendable.

[59-switch three-row nonlinear certificate](experiments/NonlinearTripleCertificate.lean), [affine consistency](experiments/TripleAffineGlue.lean), [fractional exact-mass witness](experiments/ConvexMassBarrier42.lean), and [second-moment contradiction](experiments/ConvexMoment42.lean) demonstrate strict limitations of pairwise and first-moment methods. [Scope](experiments/NonlinearTriple59-REPLAY.md).

[42-switch nonlinear parity exclusion](experiments/NonlinearParity42.lean), [global affine consistency witness](experiments/QuadraticCertificate42.lean), [degree-two certificate](experiments/QuadraticSumCertificate.lean), and [bounded-degree sieve graph barrier](experiments/BoundedDegreeColoring.lean) distinguish linear and nonlinear checking on a real reciprocal branch. [Scope](experiments/NonlinearParity42-REPLAY.md).

[Three-row odd parity cycle](experiments/OddParityCycle34.lean), [exact pairwise compatibility](experiments/ParityPairwiseGlue.lean), [actual list transfer](experiments/OddCycleList34.lean), [general parity certificate](experiments/ParityCertificates.lean), and [pairwise-blind row](experiments/PairwiseBlindRow.lean) check an obstruction beyond pairwise feasibility. [Lift and even-carrier barriers](experiments/ParityCarrierDisjoint.lean). [Scope](experiments/OddParityCycle34-REPLAY.md).

[Projection-only conflict](experiments/ProjectionOnly18.lean), [shared interfaces](experiments/SharedProjection.lean), [actual sorted list transfer](experiments/ActualProjectionList.lean), and [gap coverage](experiments/ProjectionGapCertificate.lean) demonstrate an exact 18-switch exclusion stronger than unary propagation of the two rows. [Nonsmooth-pair packing](experiments/NonSmoothPacking.lean) and [incidence budget](experiments/LocalCRTIncidences.lean) are finite supporting lemmas. [Scope](experiments/ProjectionOnly18-REPLAY.md).

[Projected 24-switch target contradiction](experiments/ProjectedRow24.lean), [smooth correction obstruction](experiments/SmoothCorrectionBarrier.lean), and [density/omission transfer](experiments/DensityGapTransfer.lean) provide an exact coupled-row exclusion and a limitation on Croot-inspired corrections. [Scope](experiments/ProjectedRow24-REPLAY.md).

[Exact adjacent-switch collision](experiments/SwitchCollisionBarrier.lean), [sparse CRT collision criterion](experiments/ExactSparseCollision.lean), and [piecewise periodic deletion theorem](experiments/PiecewiseTemplate.lean) establish limitations of generalizing the fixture-specific injection and additive finite constraints across bands. [Scope and unformalized asymptotic direction](experiments/ExactSparseCollision-REPLAY.md).

[47-switch modular injection](experiments/CoreModularCode.lean) and [target dictionary](experiments/TargetDictionary.lean) establish a single finite residue code distinguishing every core assignment and an exact 432-list exclusion using eleven residual candidates. [Scope](experiments/CoreModularCode-REPLAY.md).

[Full 47-switch mass injection](experiments/CoreFullPeel.lean), [composable joint background menus](experiments/ComposedBackground.lean), and [periodic-template deletion bound](experiments/PeriodicTemplateObstruction.lean) prove exact uniqueness within the core, a 288-list joint exclusion, and a conditional lower bound on deviations from periodic templates. [Scope](experiments/CoreFullPeel-REPLAY.md).

[Actual switch residue transfer](experiments/CoreActualResidue.lean), [multi-background joint decoder](experiments/MultiBackgroundDecoder.lean), and [joint residue entropy bound](experiments/JointResidueEntropy.lean) connect exact reciprocal mass to the prior menus, exclude a 192-list family, and prove a finite collision bound. [Scope](experiments/CoreActualResidue-REPLAY.md).

[Reciprocal moment reconstruction](experiments/ReciprocalMomentReconstruction.lean) replaces the highest ordinary moment with reciprocal mass. [Arithmetic core peeling](experiments/ArithmeticCorePeel.lean) and [mask transfer](experiments/ArithmeticCoreTransfer.lean) verify injective menus covering 41 of the 47 core sites. [Scope](experiments/ReciprocalMomentReconstruction-REPLAY.md).

[Three-cofactor rigidity](experiments/InverseTripleRigidity.lean), [peeling budget](experiments/PeelingBarrier.lean), and [47-variable core fixture](experiments/PeelingCoreFixture.lean) sharpen small-row tests and verify a limitation of degree-two elimination. [Scope](experiments/PeelingBarrier-REPLAY.md).

[Coupled row elimination](experiments/RowPeel.lean), [small-row inverse rigidity](experiments/SmallRowRigidity.lean), and [joint switch fixture](experiments/JointSwitchFixture.lean) demonstrate exact conditional uniqueness and a joint modular exclusion despite unary survival. [Scope](experiments/RowPeel-REPLAY.md).

[Newton reconstruction](experiments/MomentNewtonReconstruction.lean) verifies exact finite-set uniqueness from sufficient moments, and [cross-neutrality budget](experiments/CrossNeutralBudget.lean) bounds how many independent large moduli can be neutral on an elementary exchange. [Scope](experiments/MomentNewtonReconstruction-REPLAY.md).

[Arbitrary-order moment extraction](experiments/ArbitraryMomentDigits.lean) and [sharp fixed-sum moment floor](experiments/SharpMomentFloor.lean) generalize target recovery and sharpen the variance test. [Scope](experiments/ArbitraryMomentDigits-REPLAY.md).

[Target moment extraction](experiments/FlipTargetMoments.lean) and [gap-two branch fixture](experiments/FlipTargetFixture37.lean) prove a direct rejection test, including the exact variance bound and a nonsquare target discriminant. [Scope](experiments/FlipTargetMoments-REPLAY.md).

[Arbitrary degree sign separation](experiments/GeneralFlipVariation.lean) extends the fixed cubic obstruction to any number of positive separating roots, under corresponding vanishing moments and exact reciprocal mass. [Scope](experiments/GeneralFlipVariation-REPLAY.md).

[Conditional stripe rigidity](experiments/FlipStripeRigidity.lean) establishes threshold structure, constant difference signs and four-block uniqueness under moment and mass equality. [Moment transfer and strict stripe mass](experiments/StripeMomentTransfer.lean). [Scope](experiments/FlipStripeRigidity-REPLAY.md).

[Signed cubic interpolation](experiments/FlipSignVariation.lean) proves a geometric obstruction to exact-mass exchanges sharing first two moments when a signed cubic separates the exchange signs. [Scope](experiments/FlipSignVariation-REPLAY.md). [Explicit four-block certificate](experiments/FlipSignVariation-BLOCKS.md). [Double-pair transition budgets](experiments/PairRunBudget.lean) prove count saturation forces exactly-one stretches outside disjoint transition intervals. [Scope](experiments/PairRunBudget-REPLAY.md).

[Three-flip moment rigidity](experiments/FlipMomentTriple.lean) proves root-set uniqueness for positive triples with fixed first two moments and exact flip mass, derives an integer square-discriminant necessity, and verifies a forbidden target. [Scope](experiments/FlipMomentTriple-REPLAY.md).

[Second-order moment digit recovery](experiments/FlipMomentDigits.lean) proves that equal reciprocal flip residues modulo p³ force equal count and first two moments under bounded-difference and coprimality hypotheses. [Scope](experiments/FlipMomentDigits-REPLAY.md). [Prime-137 anchor exclusion](experiments/AnchorRow137.lean) verifies a complete interval exclusion from 94 to 685 via arithmetic-forced anchors, within existing coverage. [Scope](experiments/AnchorRow137-REPLAY.md).

[Conditional switch interval intersection](experiments/ConditionalRunIntersection.lean) proves that fixed outside row residues with the height bound restrict switches to intervals and their endpoint intersection is exact. [Scope](experiments/ConditionalRunIntersection-REPLAY.md).

[Alternating-run row residues](experiments/AlternatingRunRow.lean) establish conditional switch-prefix injectivity under a numerator-height bound and verify an out-of-bound collision. [Scope](experiments/AlternatingRunRow-REPLAY.md). [Two-flip moment rigidity](experiments/FlipMomentPair.lean) gives conditional pair uniqueness for fixed first moment and exact flip mass. [Scope](experiments/FlipMomentPair-REPLAY.md).

[Flip-residue antichains](experiments/FlipResidueAntichain.lean) use Sperner's theorem to bound equal-mass and modular fibers of positive adjacent-switch weights. [Scope](experiments/FlipResidueAntichain-REPLAY.md). [Disjoint row quotas](experiments/QuotaPairMass.lean) give certified aggregate lower bounds on adjacent-pair increment costs. [Scope](experiments/QuotaPairMass-REPLAY.md).

[Prime-row support height](experiments/RowSupportHeight.lean) proves an exact numerator bound for the number of selected cofactors in every nonempty top prime-power layer, including a sharper bound for distinct ordered cofactors. [Replay and scope](experiments/RowSupportHeight-REPLAY.md).

[Cauchy–Davenport saturation](experiments/RowCauchySaturation.lean) verifies unconditional residue growth for independent block menus, including fixed one-choice-per-pair blocks. [Scope](experiments/RowCauchySaturation-REPLAY.md).

[Prime-row implications](experiments/PrimeRowImplication.lean) verify exact local pair clauses and logical path forcing. [Saturation barrier](experiments/RowSaturationBarrier.lean) proves that local residue saturation allows any fixed pattern, with the restricted-sumset application conditional. [Scope](experiments/RowSaturationBarrier-REPLAY.md).

[Exact pruning equivalence](experiments/SeparatorAntichain.lean) and [antichain invariant](experiments/SeparatorMaskAntichain.lean) verify both acceptance directions and the absence of comparable retained masks. [Replay](experiments/SeparatorMaskAntichain-REPLAY.md).

[Separator antichains](experiments/SeparatorAntichain.lean) verify sound redundant-mask pruning and [complete 16–62 fixture](experiments/SeparatorPrunedFixture.lean). [Width barrier](experiments/SeparatorWidthBarrier.lean) verifies shared-grid growth when both sides contain long consecutive runs; [scope](experiments/SeparatorWidthBarrier-REPLAY.md).

[Gap separator menus](experiments/GapSeparatorMenu.lean) verify exact contact-mask compatibility and arithmetic transitions, with [finite instruction regressions](experiments/GapSeparatorFixture.lean) and [scope](experiments/GapSeparatorMenu-REPLAY.md). [Transfer and certificate checker](experiments/GapSeparatorTransfer.lean) and [rational 100–280 exclusion](experiments/GapSeparatorRational.lean) now establish full soundness and a complete original-list fixture. [Replay](experiments/GapSeparatorTransfer-REPLAY.md).

[Boundary-grid carries](experiments/BoundaryGridCarry.lean) verify exact transitions for nonnested denominator grids, using a local prefix/suffix intersection grid. [Replay](experiments/BoundaryGridCarry-REPLAY.md).

[Nested-grid carry](experiments/NestedGridCarry.lean) verifies exact mixed-radix menu convolution, a depth-independent state bound, and an exact 1000-level regression. [Smooth complement barrier](experiments/SmoothComplementBarrier.lean) proves that the unrestricted interior smooth denominator grid absorbs the high-prime cofactors. [Replay](experiments/NestedGridCarry-REPLAY.md).

[Larger joint menu](experiments/ComponentMenuLarge.lean) verifies a unique two-row target decomposition contradicting the 152–153 gap contact, using a complementary menu rather than enumerating all mask pairs. [Scope](experiments/ComponentMenuLarge-REPLAY.md).

[Component gap cover](experiments/ComponentGapCover.lean) proves disjoint matching mass bounds and dyadic active-count limits. [Component menu fixture](experiments/ComponentMenuFixture.lean) verifies all attainable joint masses of two prime rows, excluding 1/4 even though separate menus admit it. [Scope](experiments/ComponentMenuFixture-REPLAY.md).

[Component mass grid](experiments/ComponentMassGrid.lean) verifies that pairwise coprime residual denominator budgets force each component onto the common mass grid, with a minimum positive quantum. [Replay and scope](experiments/ComponentMassGrid-REPLAY.md).

[Bounded arithmetic rows](experiments/RoughPartRows.lean) verify the large-prime-power invariant across overlapping divisor groups, a scalable four-triple family, and a cross-row gap obstruction forcing the middle site under exact pair-count hypotheses. [Replay and scope](experiments/RoughPartRows-REPLAY.md).

[Staged cut-count exclusion 24–65](experiments/CountCut65.lean) checks all count bins in nine independently compiled stages and joins them into a complete interval exclusion; [replay and scope](experiments/CountCut65-REPLAY.md).

[Arithmetic hyperedge integrality](experiments/HyperedgeIntegrality.lean) verifies arbitrary integer row combinations, a general coprime-multiplier certificate, and a four-triple arithmetic fixture where exact reciprocal mass removes thirds from the fractional relaxation. [Replay and scope](experiments/HyperedgeIntegrality-REPLAY.md).

[Arithmetic pair-count graph](experiments/PairCountIntegrality.lean) verifies integer-anchor propagation, alternating fractional values and odd-cycle half-integrality, with a concrete triangle of divisor groups. [Replay and scope](experiments/PairCountIntegrality-REPLAY.md).

[Cut-count envelopes](experiments/CutCountEnvelope.lean) verify a two-count DP and its transfer to the original gap-list hypothesis. [The 10-to-27 certificate](experiments/CountCut27.lean) excludes an interval using only prefix and total counts with exact mass, no prime residue tests. [Replay and scope](experiments/CutCountEnvelope-REPLAY.md).

[Divisor staircase](experiments/DivisorStaircase.lean) relates normalized carry rows to short-window divisor counts and exact integer deficit transport. [Reflection lift](experiments/ReflectionLift.lean) verifies a two-unmatched inverse relation and a second-valuation-layer quadratic obstruction for two reflected pairs. [Replay and limitations](experiments/DivisorStaircase-REPLAY.md).

[Adaptive carry exactness](experiments/AdaptiveCarry.lean) proves that carefully chosen threshold moduli force binary indicators in an exact-mass fractional relaxation. [Reflection obstruction](experiments/ReflectionObstruction.lean) excludes fully paired and one-unmatched lists at a prime reflection center. [Replay and limitations](experiments/AdaptiveCarry-REPLAY.md).

[Multi-coordinate carry](experiments/MultiCarryRound.lean) combines arbitrarily many modular remainder coordinates with exact mass in one signed gap DP. The verified 10-to-27 example passes both individual convex tests and pure joint modular reachability but fails the combined certificate. [Replay and scope](experiments/MultiCarryRound-REPLAY.md).

[Integer carry and signed path optimization](experiments/CarryRound.lean) combines exact quotient/remainder constraints with a signed two-state gap DP. Two complete small-interval exclusions pass even though separate mass and modular tests admit witnesses. [Cut alternatives](experiments/CutAlternative.lean) verifies an exact boundary-grid exclusivity criterion for adjacent swaps. [Replay and limitations](experiments/CarryRound-REPLAY.md).

[Cut support barrier](experiments/CutSupportBarrier.lean) proves that the artificial cut jump condition is precisely the redundant prime-power carrier test. Two verified fixtures, including a 133-site list with mass within 10^-6 above one, pass every jump check but do not sum to one. [Scope and replay](experiments/CutSupportBarrier-REPLAY.md).

[Growing-depth local height](experiments/LocalCarryHeightActual.lean) bounds a gap of empty valuation layers using a local common denominator, and derives the clearing factors from the original sum-one hypothesis. [Cut lifetime](experiments/CutLifetimeBudget.lean) verifies the carrier coverage, persistence and active arc budget lemmas. [Scope and related literature](experiments/LocalCarryHeight-REPLAY.md).

[Canonical ternary masks](experiments/CanonicalTernary.lean) derive all five top-two-layer masks directly from the original distinct positive denominator list with endpoint six times a power of three and exact sum one, with no supplied clearing assumptions. [Fixed-depth barrier](experiments/FixedDepthBarrier.lean) verifies compatible ternary/dyadic carrier masks and the gap property, not an exact counterexample. [Details and limitations](experiments/CanonicalTernary-REPLAY.md).

[Triadic carry constraints](experiments/TriadicCarryFixture.lean) combine full 3-adic precision with a separate prime row and gap rules, and certify five possible top-two-layer masks under explicit local clearing hypotheses. [Valuation digit lift](experiments/ValuationDigitLift.lean) verifies the inverse-residue completion step and sparse omission gap property. [Details and limitations](experiments/TriadicCarryFixture-REPLAY.md).

[Weighted contact capacities](experiments/ContactCapacity.lean) verify a reusable exact inequality for overlapping or site-disjoint contacts and row capacity bounds. A strict capacity deficit excludes the proposed configuration; unweighted counts cannot be deficient when contact edges number at most the live rows and each capacity is at least one. [Details and limitations](experiments/ContactCapacity-REPLAY.md).

[Local valuation carries](experiments/LocalValuationCarry.lean) preserve exact constraints after coprime changes to the common denominator. [Odd contact cycles](experiments/ContactOddCycle.lean) rule out bounded odd walks with exactly one even coefficient of valuation one per contact. [Two-site rows](experiments/TwoSiteRow.lean) require p²≤2M, and a [joint prime-power fixture](experiments/PrimePowerJointFixture.lean) illustrates the extra strength of full prime-power precision. [Details](experiments/LocalValuationCarry-REPLAY.md).

[Arithmetic contact cycles](experiments/ContactCycle.lean) verify exact affine balance for bounded closed contact walks, with a sharper triangle bound. [Valuation-layer carries](experiments/ValuationCarry.lean) verify the equivalence between an exact cleared sum and an integer carry chain, including an obstruction from consecutive empty valuation levels. [Details and limitations](experiments/ContactCycle-REPLAY.md).

[Normalized graph cut and row peeling](experiments/PrimeRowCut.lean) verify that reconstructing only a subset of rows suffices if crossing flows have one sign. [Small-prime connectivity](experiments/SmallPrimeCore.lean) shows a multiple of six can keep dense gap-valid patterns connected even after many deletions. [Joint row conflict](experiments/JointRowConflict.lean) verifies a minimal four-prescription contradiction in a 15-cofactor row with 11 free choices. [Details and limitations](experiments/PrimeRowCut-REPLAY.md).

[Scaled signed modular rows](experiments/PrimeRowScaled.lean) verify when modular feasibility reduces to exact integer subset sums and a cheap signed interval exclusion test. [Normalized graph coordinates](experiments/PrimeRowNormalized.lean) give a rational-coordinate flow identity and a cross-band fixture. [Separator carry](experiments/SeparatorCarry.lean) verifies arbitrary finite coprime-grid uniqueness and an exact carry obstruction for three grids 2,3,5. [Details and limitations](experiments/PrimeRowScaled-REPLAY.md).

[Actual prime-row reconstruction](experiments/PrimeRowActual.lean) derives the modular row from a cleared integer sum, permits arbitrary congruent cofactors, and proves the positive small-numerator obstruction. The graph theorem now needs multipliers only for nonzero-weight neighbors. [Moment collision](experiments/MomentCollision.lean) verifies a 24-site omission collision also matching squared denominator sums. [Details and limitations](experiments/PrimeRowActual-REPLAY.md).

[Prime-row graph balance](experiments/PrimeRowFlow.lean) joins modular constraints through an antisymmetric reciprocal flow. When bounded integer row numerators reconstruct to exact zero, the doubled edge weight equals twice the prime-weighted singleton contribution. A positive singleton-free component cannot have every numerator small. This is conditional on the row representation and bounds. [Exact mass collision](experiments/ExactMassCollision.lean) verifies two gap-valid lists with equal size, denominator sum and reciprocal mass; the omitted triples admit arbitrary positive scaling. [Details and limitations](experiments/PrimeRowFlow-REPLAY.md).


## Endpoint-specific infinite families (structural experiment)

[Lean module](experiments/EndpointRowFamily.lean) verifies a reusable maximum-denominator obstruction for all powers of a specified prime, using a required-cofactor modular bitset and no adjacent-gap hypothesis. In particular no strictly increasing positive unit sum equal to one can have maximum denominator `4 × 11^(t+1)` or `16 × 3259^(t+1)` for any natural `t`. The latter row admits a nonempty zero subset `[1,3,7,8,11,14]`, but none containing the endpoint cofactor 16. These sparse infinite families do not extend the continuous cutoff or solve the conjecture; they specialize the project's earlier modular tools. [Axiom audit](experiments/EndpointRowFamily-check.log) uses only standard axioms.

Additional Lean checks: [larger endpoint cofactor family](experiments/EndpointRowLarge.lean) excludes `25 × 90619^(t+1)` for all natural t, with a nonempty valid residue subset but no valid subset containing 25. [Three more families](experiments/EndpointAdditionalFamilies.lean) exclude `6 × p^(t+1)` for p=31,47,61. All use only standard axioms and are independent of the gap hypothesis. A small [terminal pair no-descent lemma](experiments/TerminalPairNoDescent.lean) rules out any equal-cardinality exact reciprocal replacement of two end denominators at gap ≤2 by two strictly smaller ones; a longer or cardinality-changing rewrite would be necessary.

[Endpoint prime-power recurrence](experiments/EndpointPrimeRecurrence.lean) proves that every prime-power divisor of the greatest denominator M must divide an earlier denominator d, with d+p^e≤M. Prime-power terminal denominators are thereby excluded. [Distinct recurrence](experiments/CloseEndpointRecurrence.lean) and [reciprocal mass](experiments/EndpointRecurrenceMass.lean) further show that if M=p^e q^f for distinct primes, the two factors must recur at distinct earlier sites, providing a lower bound on their combined reciprocal mass. These reusable constraints require no gap hypothesis; they do not by themselves prove the conjecture.

## Completed Lean integration of the OMA finite certificate and improved terminal endpoint

[Complete source snapshot](Erdos287-OMA10309-Source.zip): all **7,100** rows from our W108 seam (3210–10309) of [@sloan111 / Open Math Agents' external computational certificate](https://github.com/lefttosolve2/open-math-agents/pull/333331) are now joined in Lean 4.37.1, using the earlier verified prefix. The complete computational verifier was also independently replayed for all 10,309 rows and 20,580 prime witnesses. The new unconditional theorem `Erdos287.gap_at_least_three_oma_extended` excludes all counterexamples with maximum denominator at most **floor(105922 × 2^10835 / 100000) ≈ 4.8416031809812395 × 10^3261**. Only the three standard axioms, no incoming range assumption. A sharpened harmonic ratio 2.718 and larger cofactor budgets allow a small extension beyond the external published computational endpoint (floor(1059 × 2^10835 / 1000)). Credit the original huge numerical certificate to @sloan111; our contributions are the concrete Lean integration and terminal refinement. This is a checkpoint-backed result, not a clean rebuild of the whole chain nor independent formal review. The full conjecture remains open. Source SHA-256: `4e05853eff7fcbf28575065ea000697cc34f6174128fa494bffb69fa22ee0ab3`.

## Verified integration through OMA row 10049

[Full source snapshot](Erdos287-OMA10049-Source.zip): 6,840 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^10575−1 ≈ 2.4671988083115062 × 10^3183**. `gap_at_least_three_oma10049` depends only on the three standard axioms, without an incoming range assumption. The remaining 260 rows require Lean verification. An improved terminal interval through floor(105922 × 2^10835 / 100000) is Lean-verified conditional on the final dyadic prefix. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `9937b8e836cf92faf589c1c0f0522f0151be0cdb5208f2d16201942317216d50`.

## Verified integration through OMA row 9809

[Full source snapshot](Erdos287-OMA9809-Source.zip): 6,600 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^10335−1 ≈ 1.3963850394832940 × 10^3111**. `gap_at_least_three_oma9809` depends only on the three standard axioms, without an incoming range assumption. The remaining 500 rows require Lean verification. An improved terminal interval through floor(105922 × 2^10835 / 100000) is Lean-verified conditional on the final dyadic prefix; it is not yet continuous coverage. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `b941e06482ad77d2234778890765687e85ee097db81f3c208e98cf6861ec61ba`.

## Verified integration through OMA row 9549

[Full source snapshot](Erdos287-OMA9549-Source.zip): 6,340 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^10075−1 ≈ 7.5371353554937111 × 10^3032**. `gap_at_least_three_oma9549` depends only on the three standard axioms, without an incoming range assumption. The remaining 760 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `9d7dc988b638bf346dd491f30ca202ef115959e62fd78530560116d56ce9dc40`.

## Verified integration through OMA row 9269

[Full source snapshot](Erdos287-OMA9269-Source.zip): 6,060 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^9795−1 ≈ 3.8797838302019463 × 10^2948**. `gap_at_least_three_oma9269` depends only on the three standard axioms, without an incoming range assumption. The remaining 1,040 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `eee64768202e1c45f64fe3bf7b20ca0d5f2515ab363a7c62b46942688c87658f`.

## Verified integration through OMA row 9029

[Full source snapshot](Erdos287-OMA9029-Source.zip): 5,820 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^9555−1 ≈ 2.1958798288456209 × 10^2876**. `gap_at_least_three_oma9029` depends only on the three standard axioms, without an incoming range assumption. The remaining 1,280 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `9121146a894e47a53f017c66a0b6ab6e2549fdc3d7da730e576105dffc2760c3`.

## Verified integration through OMA row 8709

[Full source snapshot](Erdos287-OMA8709-Source.zip): 5,500 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^9235−1 ≈ 1.0280398672452095 × 10^2780**. `gap_at_least_three_oma8709` depends only on the three standard axioms, without an incoming range assumption. The remaining 1,600 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `d2e4f78dcf03222df4eeac1dea1e965943032250d2ca4e37cbb7de321589e76b`.

## Verified integration through OMA row 8449

[Full source snapshot](Erdos287-OMA8449-Source.zip): 5,240 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^8975−1 ≈ 5.5489534843040909 × 10^2701**. `gap_at_least_three_oma8449` depends only on the three standard axioms, without an incoming range assumption. The remaining 1,860 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `671c4127744042956663ffcf137f6af054d8b8758d6f058713d9f4ce9050ef7d`.

## Verified integration through OMA row 8129

[Full source snapshot](Erdos287-OMA8129-Source.zip): 4,920 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^8655−1 ≈ 2.5978404320753349 × 10^2605**. `gap_at_least_three_oma8129` depends only on the three standard axioms, without an incoming range assumption. The remaining 2,180 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `f9dece549e5d395e8f23e437b6faa5da4a4b828a22d78e28e21fa7ebda1bcbd3`.

## Verified integration through OMA row 7829

[Full source snapshot](Erdos287-OMA7829-Source.zip): 4,620 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^8355−1 ≈ 1.2753041488987249 × 10^2515**. `gap_at_least_three_oma7829` depends only on the three standard axioms, without an incoming range assumption. The remaining 2,480 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `e66ae30791cbf3991a1a2560edf822d1a776ad379f1c27063fadeb3ddcb5fd5d`.

## Verified integration through OMA row 7529

[Full source snapshot](Erdos287-OMA7529-Source.zip): 4,320 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^8055−1 ≈ 6.2605872636258093 × 10^2424**. `gap_at_least_three_oma7529` depends only on the three standard axioms, without an incoming range assumption. The remaining 2,780 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `f112f8f705c3f50183bf3dbad4693998d2a643600958fd4a041ed45c4a69c6ab`.

## Verified integration through OMA row 7129

[Full source snapshot](Erdos287-OMA7129-Source.zip): 3,920 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^7655−1 ≈ 2.4244699619325927 × 10^2304**. `gap_at_least_three_oma7129` depends only on the three standard axioms, without an incoming range assumption. The remaining 3,180 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `0e74721b75519f476f7e99c0e3b3759bfdccdf755bb6a88474733044355da489`.

## Verified integration through OMA row 6849

[Full source snapshot](Erdos287-OMA6849-Source.zip): 3,640 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^7375−1 ≈ 1.2480098752983380 × 10^2220**. `gap_at_least_three_oma6849` depends only on the three standard axioms, without an incoming range assumption. The remaining 3,460 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `0421f0cbf423b9cf2a8cb3a6521c18096a30cd40fa7c5ef8818b850b51daaf53`.

## Verified integration through OMA row 6329

[Full source snapshot](Erdos287-OMA6329-Source.zip): 3,120 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^6855−1 ≈ 3.6359698772959709 × 10^2063**. `gap_at_least_three_oma6329` depends only on the three standard axioms, without an incoming range assumption. The remaining 3,980 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `bd9f1c7b0f8360e489c2af07f7ef6b574052c3f77ff2c684cdb62d8769f50fbb`.

## Verified integration through OMA row 5929

[Full source snapshot](Erdos287-OMA5929-Source.zip): 2,720 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^6455−1 ≈ 1.4080627549452045 × 10^1943**. `gap_at_least_three_oma5929` depends only on the three standard axioms, without an incoming range assumption. The remaining 4,380 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `829f53e89f64b8aed11e0ac2328f09d38736a4ec3f82f9276f594ee131dd3a86`.

## Verified integration through OMA row 5529

[Full source snapshot](Erdos287-OMA5529-Source.zip): 2,320 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^6055−1 ≈ 5.4528524404012557 × 10^1822**. `gap_at_least_three_oma5529` depends only on the three standard axioms, without an incoming range assumption. The remaining 4,780 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `9840112a82f9236b0b3bd32781b3b90aab3b3309505e18c055a1d00f4806dbfc`.

## Verified integration through OMA row 5229

[Full source snapshot](Erdos287-OMA5229-Source.zip): 2,020 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^5755−1 ≈ 2.6768562282406566 × 10^1732**. `gap_at_least_three_oma5229` depends only on the three standard axioms, without an incoming range assumption. The remaining 5,080 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `366f1576f1d7a274130f67e82147f7e828eb2ee23a49f58d3782bd2577bc3f75`.

## Verified integration through OMA row 4729

[Full source snapshot](Erdos287-OMA4729-Source.zip): 1,520 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^5255−1 ≈ 8.1776254315127791 × 10^1581**. `gap_at_least_three_oma4729` depends only on the three standard axioms, without an incoming range assumption. The remaining 5,580 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `0a0271a326e8862274f552cdf6e16014c5bd0c1fe5fb7c554ac08d06b66c5e37`.

## Verified integration through OMA row 4329

[Full source snapshot](Erdos287-OMA4329-Source.zip): 1,120 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^4855−1 ≈ 3.1668606128742556 × 10^1461**. `gap_at_least_three_oma4329` depends only on the three standard axioms, without an incoming range assumption. The remaining 5,980 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `f2d7f562346d50ea794add1087d3d6b76771530475f255a0fec682bacc93affc`.

## Verified integration through OMA row 3929

[Full source snapshot](Erdos287-OMA3929-Source.zip): 720 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^4455−1 ≈ 1.2263958804871599 × 10^1341**. `gap_at_least_three_oma3929` depends only on the three standard axioms, without an incoming range assumption. The remaining 6,380 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `28c194f4612b205ecad7554f701c0a454e79b9afc27d1a2ffd5c01a383864463`.

## Verified integration through OMA row 3729

[Full source snapshot](Erdos287-OMA3729-Source.zip): 520 consecutive rows from @sloan111's computational certificate joined in Lean, reaching **2^4255−1 ≈ 7.631880300977563 × 10^1280**. `gap_at_least_three_oma3729` depends only on the three standard axioms, without an incoming range assumption. The remaining 6,580 rows require Lean verification. The complete computational certificate has already replayed successfully; this is our formal integration with attribution, not a full conjecture proof. Source SHA-256: `096a22da664755e5d7446db29939c5fbc152a842b77706af15f49742765a4778`.

## Verified integration through OMA row 3429

[Full source snapshot](Erdos287-OMA3429-Source.zip): 220 consecutive rows from @sloan111's OMA computational certificate are now joined to our previous concrete Lean theorem, reaching **2^3955−1 ≈ 3.7465613713463400 × 10^1190**. The final theorem `gap_at_least_three_oma3429` uses only standard axioms and no incoming range assumption. In addition, the final OMA enhanced interval has been Lean-verified conditional on the dyadic coverage through 2^10835−1, using a sharpened harmonic bound. The middle 6,880 rows still need formal checking; the full conjecture remains open. Archive SHA-256: `117534d754afad5218513dc19208065b2b2a2e0475f9085b64e649b6c1450328`.

## Verified integration of the OMA certificate: rows 3210–3229

Credit: [@sloan111 / Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/333331) published a 10,309-row computational certificate reaching floor(1059 × 2^10835 / 1000). We retrieved their [certificate](https://erdos-287.crispchick8192.chatgpt.site/certificate.txt), matched its SHA-256, independently checked all exact overlaps and prime cofactor budgets, and ran their complete GMP verifier successfully. The original Lean reduction is conditional on finite coverage. Our first [20-row Lean integration](experiments/OMABatch3210.lean), starting at the W108 seam, now proves a contiguous bound through **2^3755 − 1 ≈ 2.33149086533326646 × 10^1130**. The final [theorem](experiments/OMAComplete3229.lean) has no incoming range assumption and only standard axioms. The remaining 7,080 rows are not yet part of the concrete Lean proof. This is a checkpoint-backed extension and explicitly credits the external certificate; the full conjecture remains open.

## Signed-interval omission shortcut

[Lean theorem](experiments/SignedForcedRow.lean) bounds the signed, normalized sum of any subset containing prescribed cofactors. If that interval contains no multiple of the prime, the prescribed selection is impossible without subset enumeration or a large bitset. [Three checked examples](experiments/SignedForcedExamples.lean) include the actual omissions from W106 and W108 and a 24-term row at p=149939. The shortcut is not universal; several earlier windows still require the exact bitset checker. This is an alternative certificate technique, not a new bound.

A [two-modulus certificate](experiments/SignedDoubleMod.lean) extends the shortcut: a signed normalization forces the row sum to be exactly zero, then a second (much smaller) modulus can refute that zero. The actual W102 omission of cofactor 14 in the p=742289 row is verified with only a 198-bit residue check after normalization, instead of a 742289-bit check. This is a verified alternative proof of an existing link, not new coverage.

## Verified through Window 108

[Download full proof source and logs](Erdos287-Lean437-End-to-End-108.zip). Widening the new bitset certificate to allow two multiples of the neighboring prime, then four more independently found links, extends the continuous bound to **4.44162209072702371 × 10^1124**. The final theorem `Erdos287.gap_at_least_three_through_108` checks exact endpoint `16 * 1488559^182 - 1`, without an incoming range assumption and with standard axioms only. Lean 4.37.1 and pinned Mathlib; this is checkpoint-backed, not an independent clean replay. Archive SHA-256: `ed909f1611899e6cb42044ffb9814dcd72cb08e052d8665fa63fb5e743399960`. The fixed Window 81 Palomar submission remains separate; the full conjecture is open.

## Verified through Window 103

[Download full proof source and logs](Erdos287-Lean437-End-to-End-103.zip). Three independently found links from the new exact bitset omission method extend Window 100. The theorem `Erdos287.gap_at_least_three_through_103` checks endpoint `20 * 462361^198 - 1`, approximately **9.27484111912008805 × 10^1122**. The full joined theorem has no incoming range assumption and only standard axioms. The new modules were checked on top of the W100 compiled checkpoint, not an independent clean replay. Source archive SHA-256: `e5e37b99aba15a99bab45d423443e28a9afa6a4fbc7dfaed186e11a6ffeebaa4`. The separate Window 81 Palomar review remains fixed; the full conjecture is open.

## Residue-row compatibility experiment

[Lean certificate](experiments/RosaBox.lean) adapts David Rosa's three-row example in his [fixed-row reduction](https://github.com/davidautentico/erdos_problems_from_jaen/blob/2f7a842e6d495d2dbb6ba097f39c830ca757d055/problems/287/proofs/closure.md). It excludes all gap-valid unit sums whose first denominator lies in [245,283] and last denominator in [427,792], a rectangle of 14,274 possible endpoint pairs. Lean 4.37.1 checked the theorem with standard axioms only. To reproduce, use the Window 100 project's dependencies and compiled modules. This experiment is within the previously verified range and does not advance the frontier nor establish Rosa's asymptotic result.

A [second Lean certificate](experiments/RosaLargeBox.lean) excludes a larger rectangle: first denominator 557–1042, last denominator 1192–1795 (293,544 endpoint pairs). Three prime rows (397, 149, 521) propagate forced omissions through adjacent sites 1191/1192 and 1042/1043. Lean 4.37.1 checked this with standard axioms only, using the earlier experiment as a dependency. It is still within the verified range.

Two reusable lemmas now support the next experiments: [prime-power rows](experiments/PowerRowCompatibility.lean) allow the modular certificate to be applied at any prime-power level, and [omission chains](experiments/ImplicationChain.lean) formally compose an arbitrary finite number of alternating adjacency and row implications. Both passed Lean 4.37.1 with only the standard axioms. The [comparison script](experiments/power-row-search.py) found that all 1,362 sampled endpoint pairs through 6,000 were already excluded by direct omissions, so this test does not yet demonstrate stronger coverage.

The [prime-power three-row extension](experiments/RosaPowerBox.lean) now excludes **8,412,096 endpoint pairs**: minimum 2277–6828 and maximum 7397–9244. It uses the 43² row to omit 7396, forces 7397 present, then the 569 row omits 6828 alongside 6829. The exact [search script](experiments/find-power-box.py) found the box; Lean verified its certificate with standard axioms only, using Boolean enumeration for efficient kernel checking. This establishes a larger illustrative certificate, not new contiguous coverage or a full solution.

The [reverse-constructed three-row certificate](experiments/ReversePowerBox.lean) works at a much larger scale. The middle row uses 23^13 and cofactors 5–12; the adjacent rows have prime factors 196014140753070649 and 1344096965163913021, certified by complete factorizations and modular order witnesses in Lean. The theorem excludes minimum denominators 2016145447745869533–3528254533555271681 and maximum denominators 4032290895491739064–6552472705174075978, or 3810789812312243185829965281343030335 endpoint pairs. Its reusable budget lemma avoids enumerating all subsets of long rows. Lean 4.37.1 checked the theorem with only standard axioms; this remains an illustrative rectangle inside the existing frontier, not a full solution or new continuous coverage.

A [parametric Lean theorem](experiments/ReversePowerFamily.lean) now verifies the same argument for **every exponent** of 23, conditional on two neighboring prime factors and the explicit row budgets. This does not assert the required factors are prime at every exponent. A search of exponents 7,13,…,997 found only the existing simultaneous probable-prime pair at 13, so this one template alone is insufficient for all-scale coverage.

A [second conditional family](experiments/CompactReverseBox.lean) uses H = 13^e with neighbors 4H+1 and 6H+1 prime. Their primality at e=37 is certified by just four compact prime certificates, giving a fully checked 40-digit-scale rectangle with approximately 8.11 × 10^82 endpoint pairs, and a theorem valid for every positive exponent meeting the prime hypotheses. This uses the same residue-row principle, and does not advance the existing continuous frontier.

A [three-row maximum-denominator window](experiments/InitialReverseWindow.lean) removes the additional lower-endpoint restriction using the project's harmonic bound. For H = 131^e, if 6H+1 and 8H+1 are prime and the explicit harmonic inequality holds, every maximum denominator in [8H+1,10H−1] is excluded, with **no assumption on the minimum denominator** other than the original conjecture. Lean verified the conditional theorem and its concrete e=25 instance, which excludes an entire 54-digit-scale window (inside the already checked Window 100 frontier). This is a new certificate family for the project, not a proof of uniform prime availability or of the full conjecture.

## Simultaneous-request experiment

[David Rosa's December 22 certificate](https://github.com/davidautentico/erdos_problems_from_jaen/blob/f9aa56e81fe35723f3181f829b09d41d911071d8/problems/287/proofs/forbidden.md) gives a three-cycle subsystem with 180 permitted pairwise orientations but no jointly permitted triple. We independently replayed the modular arithmetic, widened its interval, and checked the complete [Lean certificate](experiments/RosaRank3BoxSplit.lean). The theorem excludes the rectangle with first denominator 14391–14913 and last denominator 39554–40291 (385,974 endpoint pairs), within the existing W100 frontier. Its [reusable simultaneous-request checker](experiments/RequestEnumerate.lean) enumerates only subsets respecting required cofactors. The full theorem has standard axioms only. This adapts Rosa's technique rather than claiming novelty for the underlying example.

[Central-row boundary witnesses](experiments/CenterBoundary.lean) show why expanding fixed rank-four and rank-five obstructions indefinitely is not automatic: their central prime 1373 forbids the required requests on cofactors 9–26, but adding cofactor 8 or 27 permits all of them. Lean verified the explicit feasible subsets and the original forbidden tests. These are local row witnesses only, not counterexamples to the full conjecture.

The [rank-four Lean certificate](experiments/RosaRank4Box.lean) adapts Rosa's four-cycle example using 123 rows and 101 pin clauses. It excludes first denominator 12200–12356 and last denominator 36429–36755 (51,339 endpoint pairs), widening the original selected certificate. Lean 4.37.1 checked the complete argument with standard axioms only.

The new [verified residue bitset](experiments/SaturationCertificate.lean) proves every set bit has a corresponding realizing subset. It certifies that after widening the central rank-four and rank-five cofactor range from 9–26 to 9–28, the optional weights can realize **every** residue modulo 1373, despite the original required sites. This establishes a limitation of the fixed obstruction and offers a much faster tool for certified saturation tests. The [general support lemma](experiments/SupportSaturation.lean) explains why a saturated optional set can compensate any required sum.

The [rank-five Lean certificate](experiments/RosaRank5Box.lean) extends the same cycle-and-path framework to 191 prime rows, 156 pin clauses, and five simultaneous requests. It excludes first denominator 12089–12356 and last denominator 36429–36596 (45,024 endpoint pairs, compared with 26,386 in Rosa's original selected rectangle). Lean 4.37.1 checked the complete proof with standard axioms only. The current continuous frontier remains Window 100.

The [required-subset bitset](experiments/RequestBitset.lean) now has an exclusion theorem and [the reverse witness theorem](experiments/RequestBitsetExact.lean). For the rank 3, 4, and 5 arithmetic certificate batches, the old list-enumeration method took 16.90, 14.67, and 30.98 seconds respectively, while bitsets took 0.45, 0.63, and 0.90 seconds in the same environment. See the [benchmark log](experiments/BitsetBenchmark.log). [Saturation growth](experiments/BitsetSaturationGrowth.lean) proves the support guarantee persists under additional optional weights. A [checked counterexample](experiments/LogThresholdCounterexample.lean) disproves the empirical guess that ceil(log₂ p)+5 consecutive optional cofactors always saturate: prime 22273 requires more than 20 on the initial row, and 22 suffice. This is a limitation of that proposed residue-density bound, not of the original conjecture.

[Exact subset symmetry](experiments/SubsetComplement.lean) proves that the reflection of a reachable residue around the total weight is also reachable. A [signed-span lemma](experiments/SignedSpan.lean) certifies a missing residue when normalized signed weights occupy an interval shorter than the modulus. Further checked examples [p = 49279](experiments/LogGrowthBarrier.lean) and [p = 108877](experiments/SignedSpanExample.lean) demonstrate that simple constant-additive logarithmic saturation guesses are unreliable; for the latter a suitable normalization leaves signed span 101837 < 108877. These are finite structural limitations, not a disproof of Erdős #287.

The [bitset zero-target window theorem](experiments/ZeroTargetWindow.lean) connects the fast exact request checker directly to the harmonic covering argument. Unlike a budget-only certificate, it can force a particular cofactor absent even when many other row subsets sum to zero modulo the prime. A [concrete verified instance](experiments/ZeroTargetInstance.lean) with p=139267, H=p^25, k=18 excludes every maximum denominator in [18H+1,25H−1], a 130-digit window. Primality is certified with compact modular order witnesses. This is inside W100, but demonstrates the new tool's use for whole windows.

## Verified through Window 100

[Download full upgraded proof source and logs](Erdos287-Lean437-End-to-End-100.zip). Ten additional independently found prime-power links extend Window 90. The theorem `Erdos287.gap_at_least_three_through_100` checks exact endpoint `1358 * ((6 * 60042066151^104) / 500)` in natural arithmetic, approximately **1.484111039605604300 × 10^1122**. All 20 new modules verified with Lean 4.37.1 and pinned Mathlib; final theorem has only standard axioms. The Window 81 external-review package remains fixed. The full conjecture remains open.

## Verified through Window 90 on Lean 4.37.1

[Download the upgraded proof source and logs](Erdos287-Lean437-End-to-End-90.zip). Five additional independently found prime-power links extend W85. The theorem `Erdos287.gap_at_least_three_through_90` checks the exact endpoint `1358 * ((6 * 43099979327^105) / 500)` in natural arithmetic, approximately **6.794734792215388152 × 10^1117**. Lean 4.37.1, pinned Mathlib v4.37.1, only standard axioms. The fixed [Window 81 external-review package](https://github.com/mmayasaurus/erdos-287-lean/tree/palomar-window81) is separate. This is a finite partial result, not a resolution of the conjecture.

## Verified extension through Window 85

[Source and verification logs](Erdos287-Lean-End-to-End-85.zip). Three additional independently found prime-power links extend Window 82. The final theorem `Erdos287.gap_at_least_three_through_85` checks exact endpoint `1358 * ((4 * 26125850197^107) / 500)` in natural arithmetic, approximately **4.597545279265940896 × 10^1115**. Lean 4.27.0, pinned Mathlib, only standard axioms; checked on top of the clean Window 81 proof. No claim of solving the full conjecture. Window 81 remains the fixed checkpoint for independent review.

## Verified extension through Window 82

[Download the full proof source and verification logs](Erdos287-Lean-End-to-End-82.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_82` without an incoming range assumption. Exact endpoint: `1358 * ((6 * 135358852877^100) / 500)` (natural-number division), approximately **2.294814241133169441 × 10^1114**. Both new modules were checked against the clean Window 81 replay. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. Window 81 remains the fixed independent-review target; that review is pending. The unrestricted conjecture remains open.

## Clean source replay and verification through window 81

[Download complete source, clean replay logs, and instructions](Erdos287-Lean-End-to-End-81.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_81` in `CompleteThrough81.lean` without an incoming range assumption. Exact endpoint: `1358 * ((4 * 4756763419^115) / 500)` using natural-number division, approximately **8.449251518645527 × 10^1113**.

Ten independently searched prime-power links extend window 71. Every concrete prime certificate and overlap has checked. All local proof modules were built from source in the same run: first the 447-module published W71 archive from a fresh workspace (no local compiled project checkpoint), then 20 new modules, giving 467 checked local modules in total. Pinned Lean and Mathlib cache were freshly downloaded; the final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. This is a same-project clean replay, not external independent replication.

Earlier chain attribution: Arifuddin, Wang and Chen (window 61). This remains a finite partial exclusion, not the full conjecture or a claim of priority.

Archive SHA-256: `256b245a5ceb5b85e477aa49fd94d5bfa6f4c86072f5bd644be9ef869d56676a`.

## Previous end-to-end Lean verification through window 71

[Download complete source and replay instructions](Erdos287-Lean-End-to-End-71.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_71` in `CompleteThrough71.lean` with no incoming range assumption. Exact endpoint: `1358 * ((6 * 57667146287^103) / 500)` with natural-number division, approximately **3.870013184212625 × 10^1109**.

Eight independently searched prime-power links extend Window 63, with multipliers 2, 4 and 6, all with concrete primality certificates and checked overlaps. Their exact parameters and search code are included. Earlier public chain credit remains with Arifuddin, Wang and Chen (see window 61). No priority or complete conjecture claim.

Restored 431 checked W63 local modules, rebuilt pinned P287.Main and foundational lemmas, checked all sixteen new modules. Mathlib cache including optional ProofWidgets release downloaded successfully. Final axioms: `propext`, `Classical.choice`, `Quot.sound`. Checkpoint-backed replay, not a fresh independent rebuild of every prior module.

Archive SHA-256: `10b62f7f395dd5e7a5d45edaf9ced09aa0ffaaf9d6c4339a366b5d11504b7ddc`.

## Previous end-to-end Lean verification through window 63

[Download complete source and replay instructions](Erdos287-Lean-End-to-End-63.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_63` in `CompleteThrough63.lean` with no incoming range assumption. Exact endpoint: `1358 * ((4 * 68252906903^102) / 500)` with natural-number division, approximately **1.3072159576621628 × 10^1106**.

Two independently found prime-power links extend the prior integrated chain. Window 62 uses (k,q,e)=(2,2060561,175); window 63 uses (4,68252906903,102). Both links, primality certificates and overlaps were verified in Lean. Earlier chain credit remains with Arifuddin, Wang and Chen, as below. This is a partial finite result only, not a proof of the complete conjecture or claim of priority.

Restored 427 checked local modules, recompiled pinned P287.Main and foundational lemmas, then checked all four new proof modules. The optional ProofWidgets cache downloaded successfully in this run. Final axioms: `propext`, `Classical.choice`, `Quot.sound`. Checkpoint-backed replay, not a full independent clean rebuild.

Archive SHA-256: `d770cf1a24973140c1278f00d92138592e69d1a9f3e84db0a590b8c3d529080a`.

## Previous end-to-end Lean integration through window 61

[Download source and replay instructions](Erdos287-Lean-End-to-End-61.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_61` in `CompleteThrough61.lean`, with no incoming range assumption. Exact endpoint: `1358 * ((4 * 59748713^142) / 500)` with natural-number division, approximately **1.8821080677618324 × 10^1105**.

The chain integrates the last 44 power-pair links from [Arifuddin's published table](https://github.com/Foundation-0/math0/blob/321577cd7484938430ff29adcd4f0e1a641c8aea/studies/erdos_317_287/pairs.json) and all 20 links from [Wang's published continuation](https://github.com/Ethan-prog-netizen/erdos-835-287-progress/blob/e85c85bb0b028beef2fc51e3d43ea3c9468c4ccd/erdos287_chain_extension.json), building on Chen's underlying construction. The elementary harmonic block bound was widened to 1358/500 using a kernel-checked finite reciprocal sum. This is a formal integration of their work and a small refinement of the endpoint, not a claim of priority or a full solution.

The checkpoint-backed run restored 407 previously checked W60 modules, recompiled foundational modules and pinned upstream P287.Main, and checked all 20 new modules, including 240 recursive seed certificates and all 64 primality/overlap links. Final axiom audit: `propext`, `Classical.choice`, `Quot.sound` only. The optional ProofWidgets JavaScript cache fetch was skipped for headless replay. This is not an independent clean rebuild of every module.

Archive SHA-256: `bf69e5a97d4f64cd7c97006c4e8f5ca0fc8f51e25910aafc9b1cb9b5fdbd0686`.

## Previous end-to-end replay through window 60

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-60.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_60` in `CompleteThrough60.lean`. The exact excluded upper endpoint is `173 * (6 * 18570715301^105 / 64)` with natural-number division, approximately **2.7354182999246087 × 10^1079**.

`PowerFamily.lean` proves a reusable prime-power exclusion window and primality criterion for arbitrary admissible cofactor budgets. The new certificate uses the multiplier 6 with cofactor cap 16 and is motivated by [Wang's complementary multi-depth engine](https://github.com/Ethan-prog-netizen/erdos-835-287-progress/blob/e85c85bb0b028beef2fc51e3d43ea3c9468c4ccd/ErdosProgress/Erdos287.lean).

Checkpoint-backed verification restored 404 previously checked local modules, rebuilt foundations and P287.Main, and checked all three new modules. As in window 59, the cache downloader skipped the ProofWidgets JavaScript fetch for headless verification; pinned mathematical sources and cache modules were unchanged. Final axioms: `propext`, `Classical.choice`, and `Quot.sound`. This is not a fresh clean rebuild or a complete proof of the conjecture.

Archive SHA-256: `5fc3ec64371077f944e88392344a04295832b9bd57a5417de6bbcf5d64b4604b`.

## Previous end-to-end replay: window 59

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-59.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_59` in `CompleteThrough59.lean`, with no incoming range assumption. The exact upper bound is `173 * (cube59Cut / 64)` with natural-number division; the exact integer cut is defined in `CubeCandidate59.lean`. The bound is approximately **1.0119564289367038 × 10^1079**.

A general cube-root primality criterion (Brillhart–Lehmer–Selfridge style) is proved in `CubePocklington.lean`. It permits independent prime-power factors in the certificates, demonstrated using the nonconsecutive cofactors 2 and 145, with factors 2^1194 and 3^753. The two primality certificates and adjacent exclusion are checked by Lean.

The checkpoint-backed verification restored 401 previously checked local modules, rebuilt foundational modules and P287.Main, then checked three new modules. A stalled ProofWidgets JavaScript download was bypassed only in the cache downloader; pinned mathematical sources and Lean cache modules were unchanged. The archive documents the headless replay workaround. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. This is not a fresh clean rebuild of all modules or a complete proof of the conjecture.

Archive SHA-256: `213d983ca75a34fce1f320eded7c99ab6fc9a67dd7bd839f65912ec9e64ef41b`.

## Previous end-to-end replay: window 58

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-58.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_58` in `CompleteThrough58.lean`, with no incoming range assumption. The exact excluded upper endpoint is `173 * ((594 * (595 * 2375644068550498 * 2^3512 + 1)) / 64)` with natural-number division, approximately **3.7436538411531240 × 10^1078**. The alternative adjacent-prime family (cofactors 594 and 595) establishes this extension independently of a new reflected-prime pair.

The checkpoint-backed replay restored 399 previously checked local modules, rebuilt foundations and pinned `P287.Main`, then checked both new modules. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. This is not a fresh clean rebuild of every module or a proof of the full conjecture. Run `bash replay-one.sh` with Lean 4.27.0 for a full source replay.

Archive SHA-256: `529011c283bf070419fb6d1d1e68223a9447fc2358d210aef751ee866d5623f4`.

## Previous end-to-end replay: window 57

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-57.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_57` in `CompleteThrough57.lean`, with no incoming range assumption. The exact excluded upper endpoint is `173 * ((2 * (303332327923495503 * 2^3521 + 1) - 1) / 64)` with natural-number division, approximately **1.3849355259488934 × 10^1078**.

The same archive includes an alternative final-window certificate using the consecutive cofactors 60 and 61. `AdjacentFamily57.lean` proves continuous coverage from 2 through `173 * (60 * (61 * 2652085925957559 * 2^3517 + 1) / 64)` with natural-number division, about 1.3849355253001036 × 10^1078. `AdjacentFamily.lean` gives the reusable theorem. Both certificates reuse the earlier verified prefix.

Unzip and run `bash replay-one.sh` with Lean 4.27.0 and Lake for a full source replay. This checkpoint-backed verification reused 394 previously checked local modules and checked five new modules after rebuilding the foundational modules and `P287.Main` against pinned Mathlib. Both final axiom audits list only `propext`, `Classical.choice`, and `Quot.sound`. This is not a fresh clean rebuild of every local module or a proof of the full conjecture.

Archive SHA-256: `485fbf569fb746bb49eff98092c69bc2788c2818a23981f58e2e47da7804f2dd`.

## Previous end-to-end replay: window 56

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-56.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_56` in `CompleteThrough56.lean`, with no incoming range assumption. The exact excluded upper endpoint is `173 * ((2 * (14026928458918473 * 2^3524 + 1) - 1) / 64)` with natural-number division, approximately **5.1234609052548737 × 10^1077**.

Unzip and run `bash replay-one.sh` with Lean 4.27.0 and Lake for a full source replay. The checkpoint-backed verification reused 391 previously checked local modules and checked all three new modules against pinned Mathlib, after rebuilding the foundational modules and `P287.Main`. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. This is not a fresh clean rebuild of every local module or a proof of the full conjecture.

Archive SHA-256: `bfe9a8ff08c5893ba45117fa63c625a3a726dde57d9f03e37c5fc1f27e7f67a6`.

## Previous end-to-end replay: window 55

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-55.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_55` in `CompleteThrough55.lean`, with no incoming range assumption. The exact excluded upper endpoint is `173 * ((2 * (648644090597667 * 2^3527 + 1) - 1) / 64)` with natural-number division, approximately **1.8953843811693531 × 10^1077**.

Unzip and run `bash replay-one.sh` with Lean 4.27.0 and Lake. The checkpointed replay reused 388 verified local modules and checked all three new modules against pinned Mathlib. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. The full conjecture remains open.

Archive SHA-256: `6b4bbe773414d09defe8963dacfca052b46385120f3884ec070080b6a5aea9ba`.

## Previous end-to-end replay: window 54

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-54.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_54` in `CompleteThrough54.lean`, with no incoming range assumption. The exact excluded upper endpoint is `173 * ((2 * (14997551258316 * 2^3531 + 1) - 1) / 64)` with natural-number division, approximately **7.0118266267362285 × 10^1076**.

Unzip and run `bash replay-one.sh` with Lean 4.27.0 and Lake. The checkpointed replay reused 385 verified local modules and checked all three new modules against pinned Mathlib. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. The full conjecture remains open.

Archive SHA-256: `45c3b050a076aea081c3b253fa81d99431fc6ba3b4157fd433545938c3860f9c`.

## Previous end-to-end replay: window 53

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-53.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_53` in `CompleteThrough53.lean`, with no incoming range assumption. The exact excluded upper endpoint is `173 * ((2 * (22192910232003 * 2^3529 + 1) - 1) / 64)` with natural-number division, approximately **2.593970779117018 × 10^1076**.

Unzip and run `bash replay-one.sh` with Lean 4.27.0 and Lake. The checkpointed replay checked 385 local modules using the pinned Mathlib cache. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. The full conjecture remains open.

Archive SHA-256: `233b4cc254b17d760f3cb21964e3f29fe386d019850717e3831bf7c90b3306de`.

## Previous end-to-end replay: window 52

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-52.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_52` in `CompleteThrough52.lean`, with no incoming range assumption. The exact excluded upper endpoint is `173 * ((2 * (32840377889862 * 2^3527 + 1) - 1) / 64)` with natural-number division, approximately **9.596193078208808 × 10^1075**.

Unzip and run `bash replay-one.sh` with Lean 4.27.0 and Lake. The checkpointed replay checked 382 local modules using the pinned Mathlib cache. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. The full conjecture remains open.

Archive SHA-256: `2a16dd25fe5194bd792838d8c31c5d0747469efeee52e7a8d2ff99415c002289`.

## Previous end-to-end replay: window 51

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-51.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_51` in `CompleteThrough51.lean`, with no incoming range assumption. The exact excluded upper endpoint is `173 * ((2 * (48596166953565 * 2^3525 + 1) - 1) / 64)` with natural-number division, approximately **3.55003680614803 × 10^1075**.

Unzip and run `bash replay-one.sh` with Lean 4.27.0 and Lake. The checkpointed replay checked 379 local modules using the pinned Mathlib cache. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. The full conjecture remains open.

Archive SHA-256: `a87de5ad7ca03a78345ebddc0f450f459bf576dc5613f21f522dc1cf3d520b77`.

## Previous end-to-end replay: window 50

[Download the complete source and replay instructions](Erdos287-Lean-End-to-End-50.zip). Lean 4.27.0 checked `Erdos287.gap_at_least_three_through_50` in `CompleteThrough50.lean`, with no earlier range assumed. Every counterexample must have a largest denominator greater than the exact bound `173 * ((2 * (143822182550169 * 2^3522 + 1) - 1) / 64)`, with natural-number division, approximately **1.31330841916377 × 10^1075**.

Unzip and run `bash replay-one.sh` with Lean 4.27.0 and Lake. The replay rebuilt 376 local modules in checkpoints using the pinned Mathlib cache. The final axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. The complete conjecture remains open.

Archive SHA-256: `ab2d8dab7c5c59a9aab950e3365d8f7cd412be987afbeb322c9735fa2e89dff0`.

## Historical staged checkpoint: 50 overlapping windows

[Download the window 50 addendum](Erdos287-Lean-Window50-Verified.zip). Lean 4.27.0 checked the new exclusion window and its overlap. The staged bound on the largest denominator is now approximately **1.31330841916377 × 10^1075**. This addendum uses the window 49 sources below; the complete replay above supersedes this addendum.

Archive SHA-256: `7cde4a826726c127766f73f6c1470d61c769cb7352c38a045ac2077926b2c212`.

## Previous checkpoint: 49 overlapping windows

[Download the window 47–49 addendum](Erdos287-Lean-Fortynine-Joined-Windows.zip). The staged Lean 4.27.0 checks extend the covered range through approximately **4.85848203004735 × 10^1074**, measured by the largest denominator. This is an incremental checkpoint, not a standalone replay. Its final theorem takes the coverage through window 46 as a premise. The complete replay above supersedes this addendum.

Archive SHA-256: `a58ece729226f599bc7e491f8508c2a440b689f687aad13feacb49718dcf4195`.

## Earlier archive

[Continuous bound through approximately 2.589 × 10^1051](Erdos287-Lean-Continuous-2-589e1051.zip).
