import SloanJoin0380
import SloanSuffix4680
import SloanSuffix4692
import SloanSuffix4704
import SloanSuffix4716
import SloanSuffix4728
import SloanSuffix4740
import SloanSuffix4752
import SloanSuffix4764
import SloanSuffix4776
import SloanSuffix4788
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0390 : Chain (2^11893) (2^16693-1) :=
(Chain.join (2^16621-1)
 (Chain.join (2^16585-1)
 (Chain.join (2^16573-1)
 SloanJoin0380
 SloanSuffix4680)
 (Chain.join (2^16597-1)
 SloanSuffix4692
 (Chain.join (2^16609-1)
 SloanSuffix4704
 SloanSuffix4716)))
 (Chain.join (2^16657-1)
 (Chain.join (2^16633-1)
 SloanSuffix4728
 (Chain.join (2^16645-1)
 SloanSuffix4740
 SloanSuffix4752))
 (Chain.join (2^16669-1)
 SloanSuffix4764
 (Chain.join (2^16681-1)
 SloanSuffix4776
 SloanSuffix4788))))
#print axioms SloanJoin0390
