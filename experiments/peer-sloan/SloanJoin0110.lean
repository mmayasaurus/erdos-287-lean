import SloanJoin0100
import SloanSuffix1320
import SloanSuffix1332
import SloanSuffix1344
import SloanSuffix1356
import SloanSuffix1368
import SloanSuffix1380
import SloanSuffix1392
import SloanSuffix1404
import SloanSuffix1416
import SloanSuffix1428
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0110 : Chain (2^11893) (2^13333-1) :=
(Chain.join (2^13261-1)
 (Chain.join (2^13225-1)
 (Chain.join (2^13213-1)
 SloanJoin0100
 SloanSuffix1320)
 (Chain.join (2^13237-1)
 SloanSuffix1332
 (Chain.join (2^13249-1)
 SloanSuffix1344
 SloanSuffix1356)))
 (Chain.join (2^13297-1)
 (Chain.join (2^13273-1)
 SloanSuffix1368
 (Chain.join (2^13285-1)
 SloanSuffix1380
 SloanSuffix1392))
 (Chain.join (2^13309-1)
 SloanSuffix1404
 (Chain.join (2^13321-1)
 SloanSuffix1416
 SloanSuffix1428))))
#print axioms SloanJoin0110
