import SloanEarlier0000
import SloanEarlier0012
import SloanEarlier0024
import SloanEarlier0036
import SloanEarlier0048
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanEarlierJoin0000 : Chain (2^11836) (2^11893-1) :=
(Chain.join (2^11860-1)
 (Chain.join (2^11848-1)
 SloanEarlier0000
 SloanEarlier0012)
 (Chain.join (2^11872-1)
 SloanEarlier0024
 (Chain.join (2^11884-1)
 SloanEarlier0036
 SloanEarlier0048)))
#print axioms SloanEarlierJoin0000
