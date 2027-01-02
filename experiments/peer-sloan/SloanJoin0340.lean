import SloanJoin0330
import SloanSuffix4080
import SloanSuffix4092
import SloanSuffix4104
import SloanSuffix4116
import SloanSuffix4128
import SloanSuffix4140
import SloanSuffix4152
import SloanSuffix4164
import SloanSuffix4176
import SloanSuffix4188
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0340 : Chain (2^11893) (2^16093-1) :=
(Chain.join (2^16021-1)
 (Chain.join (2^15985-1)
 (Chain.join (2^15973-1)
 SloanJoin0330
 SloanSuffix4080)
 (Chain.join (2^15997-1)
 SloanSuffix4092
 (Chain.join (2^16009-1)
 SloanSuffix4104
 SloanSuffix4116)))
 (Chain.join (2^16057-1)
 (Chain.join (2^16033-1)
 SloanSuffix4128
 (Chain.join (2^16045-1)
 SloanSuffix4140
 SloanSuffix4152))
 (Chain.join (2^16069-1)
 SloanSuffix4164
 (Chain.join (2^16081-1)
 SloanSuffix4176
 SloanSuffix4188))))
#print axioms SloanJoin0340
