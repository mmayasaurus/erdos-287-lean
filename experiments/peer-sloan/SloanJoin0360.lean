import SloanJoin0350
import SloanSuffix4320
import SloanSuffix4332
import SloanSuffix4344
import SloanSuffix4356
import SloanSuffix4368
import SloanSuffix4380
import SloanSuffix4392
import SloanSuffix4404
import SloanSuffix4416
import SloanSuffix4428
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0360 : Chain (2^11893) (2^16333-1) :=
(Chain.join (2^16261-1)
 (Chain.join (2^16225-1)
 (Chain.join (2^16213-1)
 SloanJoin0350
 SloanSuffix4320)
 (Chain.join (2^16237-1)
 SloanSuffix4332
 (Chain.join (2^16249-1)
 SloanSuffix4344
 SloanSuffix4356)))
 (Chain.join (2^16297-1)
 (Chain.join (2^16273-1)
 SloanSuffix4368
 (Chain.join (2^16285-1)
 SloanSuffix4380
 SloanSuffix4392))
 (Chain.join (2^16309-1)
 SloanSuffix4404
 (Chain.join (2^16321-1)
 SloanSuffix4416
 SloanSuffix4428))))
#print axioms SloanJoin0360
