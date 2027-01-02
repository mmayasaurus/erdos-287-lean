import SloanJoin0410
import SloanSuffix5040
import SloanSuffix5052
import SloanSuffix5064
import SloanSuffix5076
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0420 : Chain (2^11893) (2^16970-1) :=
(Chain.join (2^16945-1)
 (Chain.join (2^16933-1)
 SloanJoin0410
 SloanSuffix5040)
 (Chain.join (2^16957-1)
 SloanSuffix5052
 (Chain.join (2^16969-1)
 SloanSuffix5064
 SloanSuffix5076)))
#print axioms SloanJoin0420
