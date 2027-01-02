import SloanJoin0280
import SloanSuffix3480
import SloanSuffix3492
import SloanSuffix3504
import SloanSuffix3516
import SloanSuffix3528
import SloanSuffix3540
import SloanSuffix3552
import SloanSuffix3564
import SloanSuffix3576
import SloanSuffix3588
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0290 : Chain (2^11893) (2^15493-1) :=
(Chain.join (2^15421-1)
 (Chain.join (2^15385-1)
 (Chain.join (2^15373-1)
 SloanJoin0280
 SloanSuffix3480)
 (Chain.join (2^15397-1)
 SloanSuffix3492
 (Chain.join (2^15409-1)
 SloanSuffix3504
 SloanSuffix3516)))
 (Chain.join (2^15457-1)
 (Chain.join (2^15433-1)
 SloanSuffix3528
 (Chain.join (2^15445-1)
 SloanSuffix3540
 SloanSuffix3552))
 (Chain.join (2^15469-1)
 SloanSuffix3564
 (Chain.join (2^15481-1)
 SloanSuffix3576
 SloanSuffix3588))))
#print axioms SloanJoin0290
