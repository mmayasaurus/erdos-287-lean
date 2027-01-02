import SloanJoin0060
import SloanSuffix0840
import SloanSuffix0852
import SloanSuffix0864
import SloanSuffix0876
import SloanSuffix0888
import SloanSuffix0900
import SloanSuffix0912
import SloanSuffix0924
import SloanSuffix0936
import SloanSuffix0948
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0070 : Chain (2^11893) (2^12853-1) :=
(Chain.join (2^12781-1)
 (Chain.join (2^12745-1)
 (Chain.join (2^12733-1)
 SloanJoin0060
 SloanSuffix0840)
 (Chain.join (2^12757-1)
 SloanSuffix0852
 (Chain.join (2^12769-1)
 SloanSuffix0864
 SloanSuffix0876)))
 (Chain.join (2^12817-1)
 (Chain.join (2^12793-1)
 SloanSuffix0888
 (Chain.join (2^12805-1)
 SloanSuffix0900
 SloanSuffix0912))
 (Chain.join (2^12829-1)
 SloanSuffix0924
 (Chain.join (2^12841-1)
 SloanSuffix0936
 SloanSuffix0948))))
#print axioms SloanJoin0070
