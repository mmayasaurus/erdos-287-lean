import SloanJoin0390
import SloanSuffix4800
import SloanSuffix4812
import SloanSuffix4824
import SloanSuffix4836
import SloanSuffix4848
import SloanSuffix4860
import SloanSuffix4872
import SloanSuffix4884
import SloanSuffix4896
import SloanSuffix4908
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0400 : Chain (2^11893) (2^16813-1) :=
(Chain.join (2^16741-1)
 (Chain.join (2^16705-1)
 (Chain.join (2^16693-1)
 SloanJoin0390
 SloanSuffix4800)
 (Chain.join (2^16717-1)
 SloanSuffix4812
 (Chain.join (2^16729-1)
 SloanSuffix4824
 SloanSuffix4836)))
 (Chain.join (2^16777-1)
 (Chain.join (2^16753-1)
 SloanSuffix4848
 (Chain.join (2^16765-1)
 SloanSuffix4860
 SloanSuffix4872))
 (Chain.join (2^16789-1)
 SloanSuffix4884
 (Chain.join (2^16801-1)
 SloanSuffix4896
 SloanSuffix4908))))
#print axioms SloanJoin0400
