import SloanJoin0090
import SloanSuffix1200
import SloanSuffix1212
import SloanSuffix1224
import SloanSuffix1236
import SloanSuffix1248
import SloanSuffix1260
import SloanSuffix1272
import SloanSuffix1284
import SloanSuffix1296
import SloanSuffix1308
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0100 : Chain (2^11893) (2^13213-1) :=
(Chain.join (2^13141-1)
 (Chain.join (2^13105-1)
 (Chain.join (2^13093-1)
 SloanJoin0090
 SloanSuffix1200)
 (Chain.join (2^13117-1)
 SloanSuffix1212
 (Chain.join (2^13129-1)
 SloanSuffix1224
 SloanSuffix1236)))
 (Chain.join (2^13177-1)
 (Chain.join (2^13153-1)
 SloanSuffix1248
 (Chain.join (2^13165-1)
 SloanSuffix1260
 SloanSuffix1272))
 (Chain.join (2^13189-1)
 SloanSuffix1284
 (Chain.join (2^13201-1)
 SloanSuffix1296
 SloanSuffix1308))))
#print axioms SloanJoin0100
