import SloanJoin0170
import SloanSuffix2160
import SloanSuffix2172
import SloanSuffix2184
import SloanSuffix2196
import SloanSuffix2208
import SloanSuffix2220
import SloanSuffix2232
import SloanSuffix2244
import SloanSuffix2256
import SloanSuffix2268
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0180 : Chain (2^11893) (2^14173-1) :=
(Chain.join (2^14101-1)
 (Chain.join (2^14065-1)
 (Chain.join (2^14053-1)
 SloanJoin0170
 SloanSuffix2160)
 (Chain.join (2^14077-1)
 SloanSuffix2172
 (Chain.join (2^14089-1)
 SloanSuffix2184
 SloanSuffix2196)))
 (Chain.join (2^14137-1)
 (Chain.join (2^14113-1)
 SloanSuffix2208
 (Chain.join (2^14125-1)
 SloanSuffix2220
 SloanSuffix2232))
 (Chain.join (2^14149-1)
 SloanSuffix2244
 (Chain.join (2^14161-1)
 SloanSuffix2256
 SloanSuffix2268))))
#print axioms SloanJoin0180
