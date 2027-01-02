import SloanJoin0110
import SloanSuffix1440
import SloanSuffix1452
import SloanSuffix1464
import SloanSuffix1476
import SloanSuffix1488
import SloanSuffix1500
import SloanSuffix1512
import SloanSuffix1524
import SloanSuffix1536
import SloanSuffix1548
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0120 : Chain (2^11893) (2^13453-1) :=
(Chain.join (2^13381-1)
 (Chain.join (2^13345-1)
 (Chain.join (2^13333-1)
 SloanJoin0110
 SloanSuffix1440)
 (Chain.join (2^13357-1)
 SloanSuffix1452
 (Chain.join (2^13369-1)
 SloanSuffix1464
 SloanSuffix1476)))
 (Chain.join (2^13417-1)
 (Chain.join (2^13393-1)
 SloanSuffix1488
 (Chain.join (2^13405-1)
 SloanSuffix1500
 SloanSuffix1512))
 (Chain.join (2^13429-1)
 SloanSuffix1524
 (Chain.join (2^13441-1)
 SloanSuffix1536
 SloanSuffix1548))))
#print axioms SloanJoin0120
