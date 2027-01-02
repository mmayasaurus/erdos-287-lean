# Joined local replay

Our W1778 prefix has now been replayed; SloanJoinOur360.lean joins it to the first 360 separately checked Sloan rows using the exact overlap. Lean 4.37.1 confirms `intervalExcluded 2 (2^12253-1)` with only standard axioms, approximately 3.3154071578262472e3688. This extends our independently joined proof, and credits Sloan's arithmetic certificate. The remaining rows to Sloan's endpoint beyond this cutoff are not yet locally checked.

The Wandy high interval and our further extension are separately verified; the continuous high-end join remains conditional on the intervening certificate.
