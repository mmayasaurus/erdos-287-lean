import SloanJoin0200
import SloanSuffix2520
import SloanSuffix2532
import SloanSuffix2544
import SloanSuffix2556
import SloanSuffix2568
import SloanSuffix2580
import SloanSuffix2592
import SloanSuffix2604
import SloanSuffix2616
import SloanSuffix2628
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0210 : Chain (2^11893) (2^14533-1) :=
(Chain.join (2^14461-1)
 (Chain.join (2^14425-1)
 (Chain.join (2^14413-1)
 SloanJoin0200
 SloanSuffix2520)
 (Chain.join (2^14437-1)
 SloanSuffix2532
 (Chain.join (2^14449-1)
 SloanSuffix2544
 SloanSuffix2556)))
 (Chain.join (2^14497-1)
 (Chain.join (2^14473-1)
 SloanSuffix2568
 (Chain.join (2^14485-1)
 SloanSuffix2580
 SloanSuffix2592))
 (Chain.join (2^14509-1)
 SloanSuffix2604
 (Chain.join (2^14521-1)
 SloanSuffix2616
 SloanSuffix2628))))
#print axioms SloanJoin0210
