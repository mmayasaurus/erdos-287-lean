import SloanJoin0000
import SloanSuffix0120
import SloanSuffix0132
import SloanSuffix0144
import SloanSuffix0156
import SloanSuffix0168
import SloanSuffix0180
import SloanSuffix0192
import SloanSuffix0204
import SloanSuffix0216
import SloanSuffix0228
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0010 : Chain (2^11893) (2^12133-1) :=
(Chain.join (2^12061-1)
 (Chain.join (2^12025-1)
 (Chain.join (2^12013-1)
 SloanJoin0000
 SloanSuffix0120)
 (Chain.join (2^12037-1)
 SloanSuffix0132
 (Chain.join (2^12049-1)
 SloanSuffix0144
 SloanSuffix0156)))
 (Chain.join (2^12097-1)
 (Chain.join (2^12073-1)
 SloanSuffix0168
 (Chain.join (2^12085-1)
 SloanSuffix0180
 SloanSuffix0192))
 (Chain.join (2^12109-1)
 SloanSuffix0204
 (Chain.join (2^12121-1)
 SloanSuffix0216
 SloanSuffix0228))))
#print axioms SloanJoin0010
