import SloanJoin0300
import SloanSuffix3720
import SloanSuffix3732
import SloanSuffix3744
import SloanSuffix3756
import SloanSuffix3768
import SloanSuffix3780
import SloanSuffix3792
import SloanSuffix3804
import SloanSuffix3816
import SloanSuffix3828
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0310 : Chain (2^11893) (2^15733-1) :=
(Chain.join (2^15661-1)
 (Chain.join (2^15625-1)
 (Chain.join (2^15613-1)
 SloanJoin0300
 SloanSuffix3720)
 (Chain.join (2^15637-1)
 SloanSuffix3732
 (Chain.join (2^15649-1)
 SloanSuffix3744
 SloanSuffix3756)))
 (Chain.join (2^15697-1)
 (Chain.join (2^15673-1)
 SloanSuffix3768
 (Chain.join (2^15685-1)
 SloanSuffix3780
 SloanSuffix3792))
 (Chain.join (2^15709-1)
 SloanSuffix3804
 (Chain.join (2^15721-1)
 SloanSuffix3816
 SloanSuffix3828))))
#print axioms SloanJoin0310
