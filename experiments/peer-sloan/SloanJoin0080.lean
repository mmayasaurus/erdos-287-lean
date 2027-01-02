import SloanJoin0070
import SloanSuffix0960
import SloanSuffix0972
import SloanSuffix0984
import SloanSuffix0996
import SloanSuffix1008
import SloanSuffix1020
import SloanSuffix1032
import SloanSuffix1044
import SloanSuffix1056
import SloanSuffix1068
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0080 : Chain (2^11893) (2^12973-1) :=
(Chain.join (2^12901-1)
 (Chain.join (2^12865-1)
 (Chain.join (2^12853-1)
 SloanJoin0070
 SloanSuffix0960)
 (Chain.join (2^12877-1)
 SloanSuffix0972
 (Chain.join (2^12889-1)
 SloanSuffix0984
 SloanSuffix0996)))
 (Chain.join (2^12937-1)
 (Chain.join (2^12913-1)
 SloanSuffix1008
 (Chain.join (2^12925-1)
 SloanSuffix1020
 SloanSuffix1032))
 (Chain.join (2^12949-1)
 SloanSuffix1044
 (Chain.join (2^12961-1)
 SloanSuffix1056
 SloanSuffix1068))))
#print axioms SloanJoin0080
