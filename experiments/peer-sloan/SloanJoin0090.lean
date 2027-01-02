import SloanJoin0080
import SloanSuffix1080
import SloanSuffix1092
import SloanSuffix1104
import SloanSuffix1116
import SloanSuffix1128
import SloanSuffix1140
import SloanSuffix1152
import SloanSuffix1164
import SloanSuffix1176
import SloanSuffix1188
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0090 : Chain (2^11893) (2^13093-1) :=
(Chain.join (2^13021-1)
 (Chain.join (2^12985-1)
 (Chain.join (2^12973-1)
 SloanJoin0080
 SloanSuffix1080)
 (Chain.join (2^12997-1)
 SloanSuffix1092
 (Chain.join (2^13009-1)
 SloanSuffix1104
 SloanSuffix1116)))
 (Chain.join (2^13057-1)
 (Chain.join (2^13033-1)
 SloanSuffix1128
 (Chain.join (2^13045-1)
 SloanSuffix1140
 SloanSuffix1152))
 (Chain.join (2^13069-1)
 SloanSuffix1164
 (Chain.join (2^13081-1)
 SloanSuffix1176
 SloanSuffix1188))))
#print axioms SloanJoin0090
