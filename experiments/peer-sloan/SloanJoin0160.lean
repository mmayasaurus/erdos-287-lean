import SloanJoin0150
import SloanSuffix1920
import SloanSuffix1932
import SloanSuffix1944
import SloanSuffix1956
import SloanSuffix1968
import SloanSuffix1980
import SloanSuffix1992
import SloanSuffix2004
import SloanSuffix2016
import SloanSuffix2028
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0160 : Chain (2^11893) (2^13933-1) :=
(Chain.join (2^13861-1)
 (Chain.join (2^13825-1)
 (Chain.join (2^13813-1)
 SloanJoin0150
 SloanSuffix1920)
 (Chain.join (2^13837-1)
 SloanSuffix1932
 (Chain.join (2^13849-1)
 SloanSuffix1944
 SloanSuffix1956)))
 (Chain.join (2^13897-1)
 (Chain.join (2^13873-1)
 SloanSuffix1968
 (Chain.join (2^13885-1)
 SloanSuffix1980
 SloanSuffix1992))
 (Chain.join (2^13909-1)
 SloanSuffix2004
 (Chain.join (2^13921-1)
 SloanSuffix2016
 SloanSuffix2028))))
#print axioms SloanJoin0160
