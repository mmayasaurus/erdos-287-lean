import SloanJoin0230
import SloanSuffix2880
import SloanSuffix2892
import SloanSuffix2904
import SloanSuffix2916
import SloanSuffix2928
import SloanSuffix2940
import SloanSuffix2952
import SloanSuffix2964
import SloanSuffix2976
import SloanSuffix2988
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0240 : Chain (2^11893) (2^14893-1) :=
(Chain.join (2^14821-1)
 (Chain.join (2^14785-1)
 (Chain.join (2^14773-1)
 SloanJoin0230
 SloanSuffix2880)
 (Chain.join (2^14797-1)
 SloanSuffix2892
 (Chain.join (2^14809-1)
 SloanSuffix2904
 SloanSuffix2916)))
 (Chain.join (2^14857-1)
 (Chain.join (2^14833-1)
 SloanSuffix2928
 (Chain.join (2^14845-1)
 SloanSuffix2940
 SloanSuffix2952))
 (Chain.join (2^14869-1)
 SloanSuffix2964
 (Chain.join (2^14881-1)
 SloanSuffix2976
 SloanSuffix2988))))
#print axioms SloanJoin0240
