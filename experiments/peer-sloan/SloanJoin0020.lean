import SloanJoin0010
import SloanSuffix0240
import SloanSuffix0252
import SloanSuffix0264
import SloanSuffix0276
import SloanSuffix0288
import SloanSuffix0300
import SloanSuffix0312
import SloanSuffix0324
import SloanSuffix0336
import SloanSuffix0348
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0020 : Chain (2^11893) (2^12253-1) :=
(Chain.join (2^12181-1)
 (Chain.join (2^12145-1)
 (Chain.join (2^12133-1)
 SloanJoin0010
 SloanSuffix0240)
 (Chain.join (2^12157-1)
 SloanSuffix0252
 (Chain.join (2^12169-1)
 SloanSuffix0264
 SloanSuffix0276)))
 (Chain.join (2^12217-1)
 (Chain.join (2^12193-1)
 SloanSuffix0288
 (Chain.join (2^12205-1)
 SloanSuffix0300
 SloanSuffix0312))
 (Chain.join (2^12229-1)
 SloanSuffix0324
 (Chain.join (2^12241-1)
 SloanSuffix0336
 SloanSuffix0348))))
#print axioms SloanJoin0020
