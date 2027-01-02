import SloanJoin0030
import SloanSuffix0480
import SloanSuffix0492
import SloanSuffix0504
import SloanSuffix0516
import SloanSuffix0528
import SloanSuffix0540
import SloanSuffix0552
import SloanSuffix0564
import SloanSuffix0576
import SloanSuffix0588
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0040 : Chain (2^11893) (2^12493-1) :=
(Chain.join (2^12421-1)
 (Chain.join (2^12385-1)
 (Chain.join (2^12373-1)
 SloanJoin0030
 SloanSuffix0480)
 (Chain.join (2^12397-1)
 SloanSuffix0492
 (Chain.join (2^12409-1)
 SloanSuffix0504
 SloanSuffix0516)))
 (Chain.join (2^12457-1)
 (Chain.join (2^12433-1)
 SloanSuffix0528
 (Chain.join (2^12445-1)
 SloanSuffix0540
 SloanSuffix0552))
 (Chain.join (2^12469-1)
 SloanSuffix0564
 (Chain.join (2^12481-1)
 SloanSuffix0576
 SloanSuffix0588))))
#print axioms SloanJoin0040
