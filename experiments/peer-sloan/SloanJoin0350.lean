import SloanJoin0340
import SloanSuffix4200
import SloanSuffix4212
import SloanSuffix4224
import SloanSuffix4236
import SloanSuffix4248
import SloanSuffix4260
import SloanSuffix4272
import SloanSuffix4284
import SloanSuffix4296
import SloanSuffix4308
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0350 : Chain (2^11893) (2^16213-1) :=
(Chain.join (2^16141-1)
 (Chain.join (2^16105-1)
 (Chain.join (2^16093-1)
 SloanJoin0340
 SloanSuffix4200)
 (Chain.join (2^16117-1)
 SloanSuffix4212
 (Chain.join (2^16129-1)
 SloanSuffix4224
 SloanSuffix4236)))
 (Chain.join (2^16177-1)
 (Chain.join (2^16153-1)
 SloanSuffix4248
 (Chain.join (2^16165-1)
 SloanSuffix4260
 SloanSuffix4272))
 (Chain.join (2^16189-1)
 SloanSuffix4284
 (Chain.join (2^16201-1)
 SloanSuffix4296
 SloanSuffix4308))))
#print axioms SloanJoin0350
