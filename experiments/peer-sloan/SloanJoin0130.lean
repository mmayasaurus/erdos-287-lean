import SloanJoin0120
import SloanSuffix1560
import SloanSuffix1572
import SloanSuffix1584
import SloanSuffix1596
import SloanSuffix1608
import SloanSuffix1620
import SloanSuffix1632
import SloanSuffix1644
import SloanSuffix1656
import SloanSuffix1668
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0130 : Chain (2^11893) (2^13573-1) :=
(Chain.join (2^13501-1)
 (Chain.join (2^13465-1)
 (Chain.join (2^13453-1)
 SloanJoin0120
 SloanSuffix1560)
 (Chain.join (2^13477-1)
 SloanSuffix1572
 (Chain.join (2^13489-1)
 SloanSuffix1584
 SloanSuffix1596)))
 (Chain.join (2^13537-1)
 (Chain.join (2^13513-1)
 SloanSuffix1608
 (Chain.join (2^13525-1)
 SloanSuffix1620
 SloanSuffix1632))
 (Chain.join (2^13549-1)
 SloanSuffix1644
 (Chain.join (2^13561-1)
 SloanSuffix1656
 SloanSuffix1668))))
#print axioms SloanJoin0130
