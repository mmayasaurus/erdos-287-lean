import SloanJoin0310
import SloanSuffix3840
import SloanSuffix3852
import SloanSuffix3864
import SloanSuffix3876
import SloanSuffix3888
import SloanSuffix3900
import SloanSuffix3912
import SloanSuffix3924
import SloanSuffix3936
import SloanSuffix3948
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0320 : Chain (2^11893) (2^15853-1) :=
(Chain.join (2^15781-1)
 (Chain.join (2^15745-1)
 (Chain.join (2^15733-1)
 SloanJoin0310
 SloanSuffix3840)
 (Chain.join (2^15757-1)
 SloanSuffix3852
 (Chain.join (2^15769-1)
 SloanSuffix3864
 SloanSuffix3876)))
 (Chain.join (2^15817-1)
 (Chain.join (2^15793-1)
 SloanSuffix3888
 (Chain.join (2^15805-1)
 SloanSuffix3900
 SloanSuffix3912))
 (Chain.join (2^15829-1)
 SloanSuffix3924
 (Chain.join (2^15841-1)
 SloanSuffix3936
 SloanSuffix3948))))
#print axioms SloanJoin0320
