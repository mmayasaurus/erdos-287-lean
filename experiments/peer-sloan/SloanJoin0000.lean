import SloanSuffix0000
import SloanSuffix0012
import SloanSuffix0024
import SloanSuffix0036
import SloanSuffix0048
import SloanSuffix0060
import SloanSuffix0072
import SloanSuffix0084
import SloanSuffix0096
import SloanSuffix0108
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0000 : Chain (2^11893) (2^12013-1) :=
(Chain.join (2^11953-1)
 (Chain.join (2^11917-1)
 (Chain.join (2^11905-1)
 SloanSuffix0000
 SloanSuffix0012)
 (Chain.join (2^11929-1)
 SloanSuffix0024
 (Chain.join (2^11941-1)
 SloanSuffix0036
 SloanSuffix0048)))
 (Chain.join (2^11977-1)
 (Chain.join (2^11965-1)
 SloanSuffix0060
 SloanSuffix0072)
 (Chain.join (2^11989-1)
 SloanSuffix0084
 (Chain.join (2^12001-1)
 SloanSuffix0096
 SloanSuffix0108))))
#print axioms SloanJoin0000
