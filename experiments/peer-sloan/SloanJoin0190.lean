import SloanJoin0180
import SloanSuffix2280
import SloanSuffix2292
import SloanSuffix2304
import SloanSuffix2316
import SloanSuffix2328
import SloanSuffix2340
import SloanSuffix2352
import SloanSuffix2364
import SloanSuffix2376
import SloanSuffix2388
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0190 : Chain (2^11893) (2^14293-1) :=
(Chain.join (2^14221-1)
 (Chain.join (2^14185-1)
 (Chain.join (2^14173-1)
 SloanJoin0180
 SloanSuffix2280)
 (Chain.join (2^14197-1)
 SloanSuffix2292
 (Chain.join (2^14209-1)
 SloanSuffix2304
 SloanSuffix2316)))
 (Chain.join (2^14257-1)
 (Chain.join (2^14233-1)
 SloanSuffix2328
 (Chain.join (2^14245-1)
 SloanSuffix2340
 SloanSuffix2352))
 (Chain.join (2^14269-1)
 SloanSuffix2364
 (Chain.join (2^14281-1)
 SloanSuffix2376
 SloanSuffix2388))))
#print axioms SloanJoin0190
