import SloanJoin0020
import SloanSuffix0360
import SloanSuffix0372
import SloanSuffix0384
import SloanSuffix0396
import SloanSuffix0408
import SloanSuffix0420
import SloanSuffix0432
import SloanSuffix0444
import SloanSuffix0456
import SloanSuffix0468
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0030 : Chain (2^11893) (2^12373-1) :=
(Chain.join (2^12301-1)
 (Chain.join (2^12265-1)
 (Chain.join (2^12253-1)
 SloanJoin0020
 SloanSuffix0360)
 (Chain.join (2^12277-1)
 SloanSuffix0372
 (Chain.join (2^12289-1)
 SloanSuffix0384
 SloanSuffix0396)))
 (Chain.join (2^12337-1)
 (Chain.join (2^12313-1)
 SloanSuffix0408
 (Chain.join (2^12325-1)
 SloanSuffix0420
 SloanSuffix0432))
 (Chain.join (2^12349-1)
 SloanSuffix0444
 (Chain.join (2^12361-1)
 SloanSuffix0456
 SloanSuffix0468))))
#print axioms SloanJoin0030
