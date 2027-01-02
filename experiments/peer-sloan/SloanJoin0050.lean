import SloanJoin0040
import SloanSuffix0600
import SloanSuffix0612
import SloanSuffix0624
import SloanSuffix0636
import SloanSuffix0648
import SloanSuffix0660
import SloanSuffix0672
import SloanSuffix0684
import SloanSuffix0696
import SloanSuffix0708
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0050 : Chain (2^11893) (2^12613-1) :=
(Chain.join (2^12541-1)
 (Chain.join (2^12505-1)
 (Chain.join (2^12493-1)
 SloanJoin0040
 SloanSuffix0600)
 (Chain.join (2^12517-1)
 SloanSuffix0612
 (Chain.join (2^12529-1)
 SloanSuffix0624
 SloanSuffix0636)))
 (Chain.join (2^12577-1)
 (Chain.join (2^12553-1)
 SloanSuffix0648
 (Chain.join (2^12565-1)
 SloanSuffix0660
 SloanSuffix0672))
 (Chain.join (2^12589-1)
 SloanSuffix0684
 (Chain.join (2^12601-1)
 SloanSuffix0696
 SloanSuffix0708))))
#print axioms SloanJoin0050
