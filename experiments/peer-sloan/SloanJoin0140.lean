import SloanJoin0130
import SloanSuffix1680
import SloanSuffix1692
import SloanSuffix1704
import SloanSuffix1716
import SloanSuffix1728
import SloanSuffix1740
import SloanSuffix1752
import SloanSuffix1764
import SloanSuffix1776
import SloanSuffix1788
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0140 : Chain (2^11893) (2^13693-1) :=
(Chain.join (2^13621-1)
 (Chain.join (2^13585-1)
 (Chain.join (2^13573-1)
 SloanJoin0130
 SloanSuffix1680)
 (Chain.join (2^13597-1)
 SloanSuffix1692
 (Chain.join (2^13609-1)
 SloanSuffix1704
 SloanSuffix1716)))
 (Chain.join (2^13657-1)
 (Chain.join (2^13633-1)
 SloanSuffix1728
 (Chain.join (2^13645-1)
 SloanSuffix1740
 SloanSuffix1752))
 (Chain.join (2^13669-1)
 SloanSuffix1764
 (Chain.join (2^13681-1)
 SloanSuffix1776
 SloanSuffix1788))))
#print axioms SloanJoin0140
