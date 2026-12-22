# Window 81 — clean source replay and new links
Final theorem: Erdos287.gap_at_least_three_through_81.
Endpoint `1358 * floor((4 * 4756763419^115) / 500)`
(approximately 8.449251518645527 × 10^1113).
A continuous finite exclusion only, not the full conjecture.

| Window | k | q | e |
|---:|---:|---:|---:|
|72|6|7944842453|112|
|73|4|12179584693|110|
|74|4|1054869559|123|
|75|6|126215548637|100|
|76|6|60533024663|103|
|77|6|24153643531|107|
|78|4|355373497|130|
|79|4|102359594443|101|
|80|2|25096140341|107|
|81|4|4756763419|115|

All ten links use witness 2 and recursively certified seed primes, with exact
overlap checks. The numerical search and verification build on the previous
project and cited public work by Arifuddin, Wang and Chen (REPLAY-61.md).
No priority claim.

Clean replay: extracted the published W71 source archive (SHA-256
10b62f7f395dd5e7a5d45edaf9ced09aa0ffaaf9d6c4339a366b5d11504b7ddc)
into a fresh directory, with no preexisting project oleans. Installed pinned
Lean 4.27.0 and downloaded pinned Mathlib cache, including ProofWidgets.
Compiled upstream P287 sources directly, then all 447 local proof modules
with build-dag.py, four workers. Exit 0, CLEAN_REPLAY_OK. Subsequently verified
20 new modules for W72–81 from that clean base. Final theorem checked, 467 local
modules from source. Axiom audit: propext, Classical.choice, Quot.sound only.
This is an independently started clean build by the same project, NOT external
independent replication. See clean71.log, build81.log and the scripts.
To reproduce all modules from source, use clean-replay71.sh (the updated
.complete-order includes all modules), with pinned version and mathlib cache.
