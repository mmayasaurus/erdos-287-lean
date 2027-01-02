import SloanJoin0140
import SloanSuffix1800
import SloanSuffix1812
import SloanSuffix1824
import SloanSuffix1836
import SloanSuffix1848
import SloanSuffix1860
import SloanSuffix1872
import SloanSuffix1884
import SloanSuffix1896
import SloanSuffix1908
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0150 : Chain (2^11893) (2^13813-1) :=
(Chain.join (2^13741-1)
 (Chain.join (2^13705-1)
 (Chain.join (2^13693-1)
 SloanJoin0140
 SloanSuffix1800)
 (Chain.join (2^13717-1)
 SloanSuffix1812
 (Chain.join (2^13729-1)
 SloanSuffix1824
 SloanSuffix1836)))
 (Chain.join (2^13777-1)
 (Chain.join (2^13753-1)
 SloanSuffix1848
 (Chain.join (2^13765-1)
 SloanSuffix1860
 SloanSuffix1872))
 (Chain.join (2^13789-1)
 SloanSuffix1884
 (Chain.join (2^13801-1)
 SloanSuffix1896
 SloanSuffix1908))))
#print axioms SloanJoin0150
