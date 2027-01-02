import SloanJoin0260
import SloanSuffix3240
import SloanSuffix3252
import SloanSuffix3264
import SloanSuffix3276
import SloanSuffix3288
import SloanSuffix3300
import SloanSuffix3312
import SloanSuffix3324
import SloanSuffix3336
import SloanSuffix3348
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0270 : Chain (2^11893) (2^15253-1) :=
(Chain.join (2^15181-1)
 (Chain.join (2^15145-1)
 (Chain.join (2^15133-1)
 SloanJoin0260
 SloanSuffix3240)
 (Chain.join (2^15157-1)
 SloanSuffix3252
 (Chain.join (2^15169-1)
 SloanSuffix3264
 SloanSuffix3276)))
 (Chain.join (2^15217-1)
 (Chain.join (2^15193-1)
 SloanSuffix3288
 (Chain.join (2^15205-1)
 SloanSuffix3300
 SloanSuffix3312))
 (Chain.join (2^15229-1)
 SloanSuffix3324
 (Chain.join (2^15241-1)
 SloanSuffix3336
 SloanSuffix3348))))
#print axioms SloanJoin0270
