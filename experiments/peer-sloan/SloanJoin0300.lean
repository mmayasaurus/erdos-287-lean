import SloanJoin0290
import SloanSuffix3600
import SloanSuffix3612
import SloanSuffix3624
import SloanSuffix3636
import SloanSuffix3648
import SloanSuffix3660
import SloanSuffix3672
import SloanSuffix3684
import SloanSuffix3696
import SloanSuffix3708
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0300 : Chain (2^11893) (2^15613-1) :=
(Chain.join (2^15541-1)
 (Chain.join (2^15505-1)
 (Chain.join (2^15493-1)
 SloanJoin0290
 SloanSuffix3600)
 (Chain.join (2^15517-1)
 SloanSuffix3612
 (Chain.join (2^15529-1)
 SloanSuffix3624
 SloanSuffix3636)))
 (Chain.join (2^15577-1)
 (Chain.join (2^15553-1)
 SloanSuffix3648
 (Chain.join (2^15565-1)
 SloanSuffix3660
 SloanSuffix3672))
 (Chain.join (2^15589-1)
 SloanSuffix3684
 (Chain.join (2^15601-1)
 SloanSuffix3696
 SloanSuffix3708))))
#print axioms SloanJoin0300
