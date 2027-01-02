import SloanJoin0160
import SloanSuffix2040
import SloanSuffix2052
import SloanSuffix2064
import SloanSuffix2076
import SloanSuffix2088
import SloanSuffix2100
import SloanSuffix2112
import SloanSuffix2124
import SloanSuffix2136
import SloanSuffix2148
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0170 : Chain (2^11893) (2^14053-1) :=
(Chain.join (2^13981-1)
 (Chain.join (2^13945-1)
 (Chain.join (2^13933-1)
 SloanJoin0160
 SloanSuffix2040)
 (Chain.join (2^13957-1)
 SloanSuffix2052
 (Chain.join (2^13969-1)
 SloanSuffix2064
 SloanSuffix2076)))
 (Chain.join (2^14017-1)
 (Chain.join (2^13993-1)
 SloanSuffix2088
 (Chain.join (2^14005-1)
 SloanSuffix2100
 SloanSuffix2112))
 (Chain.join (2^14029-1)
 SloanSuffix2124
 (Chain.join (2^14041-1)
 SloanSuffix2136
 SloanSuffix2148))))
#print axioms SloanJoin0170
