import SloanJoin0210
import SloanSuffix2640
import SloanSuffix2652
import SloanSuffix2664
import SloanSuffix2676
import SloanSuffix2688
import SloanSuffix2700
import SloanSuffix2712
import SloanSuffix2724
import SloanSuffix2736
import SloanSuffix2748
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0220 : Chain (2^11893) (2^14653-1) :=
(Chain.join (2^14581-1)
 (Chain.join (2^14545-1)
 (Chain.join (2^14533-1)
 SloanJoin0210
 SloanSuffix2640)
 (Chain.join (2^14557-1)
 SloanSuffix2652
 (Chain.join (2^14569-1)
 SloanSuffix2664
 SloanSuffix2676)))
 (Chain.join (2^14617-1)
 (Chain.join (2^14593-1)
 SloanSuffix2688
 (Chain.join (2^14605-1)
 SloanSuffix2700
 SloanSuffix2712))
 (Chain.join (2^14629-1)
 SloanSuffix2724
 (Chain.join (2^14641-1)
 SloanSuffix2736
 SloanSuffix2748))))
#print axioms SloanJoin0220
