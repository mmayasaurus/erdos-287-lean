import SloanJoin0240
import SloanSuffix3000
import SloanSuffix3012
import SloanSuffix3024
import SloanSuffix3036
import SloanSuffix3048
import SloanSuffix3060
import SloanSuffix3072
import SloanSuffix3084
import SloanSuffix3096
import SloanSuffix3108
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0250 : Chain (2^11893) (2^15013-1) :=
(Chain.join (2^14941-1)
 (Chain.join (2^14905-1)
 (Chain.join (2^14893-1)
 SloanJoin0240
 SloanSuffix3000)
 (Chain.join (2^14917-1)
 SloanSuffix3012
 (Chain.join (2^14929-1)
 SloanSuffix3024
 SloanSuffix3036)))
 (Chain.join (2^14977-1)
 (Chain.join (2^14953-1)
 SloanSuffix3048
 (Chain.join (2^14965-1)
 SloanSuffix3060
 SloanSuffix3072))
 (Chain.join (2^14989-1)
 SloanSuffix3084
 (Chain.join (2^15001-1)
 SloanSuffix3096
 SloanSuffix3108))))
#print axioms SloanJoin0250
