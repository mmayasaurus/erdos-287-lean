import SloanJoin0370
import SloanSuffix4560
import SloanSuffix4572
import SloanSuffix4584
import SloanSuffix4596
import SloanSuffix4608
import SloanSuffix4620
import SloanSuffix4632
import SloanSuffix4644
import SloanSuffix4656
import SloanSuffix4668
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0380 : Chain (2^11893) (2^16573-1) :=
(Chain.join (2^16501-1)
 (Chain.join (2^16465-1)
 (Chain.join (2^16453-1)
 SloanJoin0370
 SloanSuffix4560)
 (Chain.join (2^16477-1)
 SloanSuffix4572
 (Chain.join (2^16489-1)
 SloanSuffix4584
 SloanSuffix4596)))
 (Chain.join (2^16537-1)
 (Chain.join (2^16513-1)
 SloanSuffix4608
 (Chain.join (2^16525-1)
 SloanSuffix4620
 SloanSuffix4632))
 (Chain.join (2^16549-1)
 SloanSuffix4644
 (Chain.join (2^16561-1)
 SloanSuffix4656
 SloanSuffix4668))))
#print axioms SloanJoin0380
