import SloanJoin0250
import SloanSuffix3120
import SloanSuffix3132
import SloanSuffix3144
import SloanSuffix3156
import SloanSuffix3168
import SloanSuffix3180
import SloanSuffix3192
import SloanSuffix3204
import SloanSuffix3216
import SloanSuffix3228
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0260 : Chain (2^11893) (2^15133-1) :=
(Chain.join (2^15061-1)
 (Chain.join (2^15025-1)
 (Chain.join (2^15013-1)
 SloanJoin0250
 SloanSuffix3120)
 (Chain.join (2^15037-1)
 SloanSuffix3132
 (Chain.join (2^15049-1)
 SloanSuffix3144
 SloanSuffix3156)))
 (Chain.join (2^15097-1)
 (Chain.join (2^15073-1)
 SloanSuffix3168
 (Chain.join (2^15085-1)
 SloanSuffix3180
 SloanSuffix3192))
 (Chain.join (2^15109-1)
 SloanSuffix3204
 (Chain.join (2^15121-1)
 SloanSuffix3216
 SloanSuffix3228))))
#print axioms SloanJoin0260
