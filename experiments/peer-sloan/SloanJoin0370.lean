import SloanJoin0360
import SloanSuffix4440
import SloanSuffix4452
import SloanSuffix4464
import SloanSuffix4476
import SloanSuffix4488
import SloanSuffix4500
import SloanSuffix4512
import SloanSuffix4524
import SloanSuffix4536
import SloanSuffix4548
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0370 : Chain (2^11893) (2^16453-1) :=
(Chain.join (2^16381-1)
 (Chain.join (2^16345-1)
 (Chain.join (2^16333-1)
 SloanJoin0360
 SloanSuffix4440)
 (Chain.join (2^16357-1)
 SloanSuffix4452
 (Chain.join (2^16369-1)
 SloanSuffix4464
 SloanSuffix4476)))
 (Chain.join (2^16417-1)
 (Chain.join (2^16393-1)
 SloanSuffix4488
 (Chain.join (2^16405-1)
 SloanSuffix4500
 SloanSuffix4512))
 (Chain.join (2^16429-1)
 SloanSuffix4524
 (Chain.join (2^16441-1)
 SloanSuffix4536
 SloanSuffix4548))))
#print axioms SloanJoin0370
