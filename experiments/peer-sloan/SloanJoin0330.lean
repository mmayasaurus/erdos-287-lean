import SloanJoin0320
import SloanSuffix3960
import SloanSuffix3972
import SloanSuffix3984
import SloanSuffix3996
import SloanSuffix4008
import SloanSuffix4020
import SloanSuffix4032
import SloanSuffix4044
import SloanSuffix4056
import SloanSuffix4068
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0330 : Chain (2^11893) (2^15973-1) :=
(Chain.join (2^15901-1)
 (Chain.join (2^15865-1)
 (Chain.join (2^15853-1)
 SloanJoin0320
 SloanSuffix3960)
 (Chain.join (2^15877-1)
 SloanSuffix3972
 (Chain.join (2^15889-1)
 SloanSuffix3984
 SloanSuffix3996)))
 (Chain.join (2^15937-1)
 (Chain.join (2^15913-1)
 SloanSuffix4008
 (Chain.join (2^15925-1)
 SloanSuffix4020
 SloanSuffix4032))
 (Chain.join (2^15949-1)
 SloanSuffix4044
 (Chain.join (2^15961-1)
 SloanSuffix4056
 SloanSuffix4068))))
#print axioms SloanJoin0330
