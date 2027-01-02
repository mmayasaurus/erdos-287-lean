import SloanJoin0190
import SloanSuffix2400
import SloanSuffix2412
import SloanSuffix2424
import SloanSuffix2436
import SloanSuffix2448
import SloanSuffix2460
import SloanSuffix2472
import SloanSuffix2484
import SloanSuffix2496
import SloanSuffix2508
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0200 : Chain (2^11893) (2^14413-1) :=
(Chain.join (2^14341-1)
 (Chain.join (2^14305-1)
 (Chain.join (2^14293-1)
 SloanJoin0190
 SloanSuffix2400)
 (Chain.join (2^14317-1)
 SloanSuffix2412
 (Chain.join (2^14329-1)
 SloanSuffix2424
 SloanSuffix2436)))
 (Chain.join (2^14377-1)
 (Chain.join (2^14353-1)
 SloanSuffix2448
 (Chain.join (2^14365-1)
 SloanSuffix2460
 SloanSuffix2472))
 (Chain.join (2^14389-1)
 SloanSuffix2484
 (Chain.join (2^14401-1)
 SloanSuffix2496
 SloanSuffix2508))))
#print axioms SloanJoin0200
