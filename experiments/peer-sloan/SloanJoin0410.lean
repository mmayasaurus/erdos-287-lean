import SloanJoin0400
import SloanSuffix4920
import SloanSuffix4932
import SloanSuffix4944
import SloanSuffix4956
import SloanSuffix4968
import SloanSuffix4980
import SloanSuffix4992
import SloanSuffix5004
import SloanSuffix5016
import SloanSuffix5028
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0410 : Chain (2^11893) (2^16933-1) :=
(Chain.join (2^16861-1)
 (Chain.join (2^16825-1)
 (Chain.join (2^16813-1)
 SloanJoin0400
 SloanSuffix4920)
 (Chain.join (2^16837-1)
 SloanSuffix4932
 (Chain.join (2^16849-1)
 SloanSuffix4944
 SloanSuffix4956)))
 (Chain.join (2^16897-1)
 (Chain.join (2^16873-1)
 SloanSuffix4968
 (Chain.join (2^16885-1)
 SloanSuffix4980
 SloanSuffix4992))
 (Chain.join (2^16909-1)
 SloanSuffix5004
 (Chain.join (2^16921-1)
 SloanSuffix5016
 SloanSuffix5028))))
#print axioms SloanJoin0410
