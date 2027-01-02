import SloanJoin0270
import SloanSuffix3360
import SloanSuffix3372
import SloanSuffix3384
import SloanSuffix3396
import SloanSuffix3408
import SloanSuffix3420
import SloanSuffix3432
import SloanSuffix3444
import SloanSuffix3456
import SloanSuffix3468
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0280 : Chain (2^11893) (2^15373-1) :=
(Chain.join (2^15301-1)
 (Chain.join (2^15265-1)
 (Chain.join (2^15253-1)
 SloanJoin0270
 SloanSuffix3360)
 (Chain.join (2^15277-1)
 SloanSuffix3372
 (Chain.join (2^15289-1)
 SloanSuffix3384
 SloanSuffix3396)))
 (Chain.join (2^15337-1)
 (Chain.join (2^15313-1)
 SloanSuffix3408
 (Chain.join (2^15325-1)
 SloanSuffix3420
 SloanSuffix3432))
 (Chain.join (2^15349-1)
 SloanSuffix3444
 (Chain.join (2^15361-1)
 SloanSuffix3456
 SloanSuffix3468))))
#print axioms SloanJoin0280
