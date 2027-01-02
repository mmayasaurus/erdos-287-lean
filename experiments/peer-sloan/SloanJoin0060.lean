import SloanJoin0050
import SloanSuffix0720
import SloanSuffix0732
import SloanSuffix0744
import SloanSuffix0756
import SloanSuffix0768
import SloanSuffix0780
import SloanSuffix0792
import SloanSuffix0804
import SloanSuffix0816
import SloanSuffix0828
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0060 : Chain (2^11893) (2^12733-1) :=
(Chain.join (2^12661-1)
 (Chain.join (2^12625-1)
 (Chain.join (2^12613-1)
 SloanJoin0050
 SloanSuffix0720)
 (Chain.join (2^12637-1)
 SloanSuffix0732
 (Chain.join (2^12649-1)
 SloanSuffix0744
 SloanSuffix0756)))
 (Chain.join (2^12697-1)
 (Chain.join (2^12673-1)
 SloanSuffix0768
 (Chain.join (2^12685-1)
 SloanSuffix0780
 SloanSuffix0792))
 (Chain.join (2^12709-1)
 SloanSuffix0804
 (Chain.join (2^12721-1)
 SloanSuffix0816
 SloanSuffix0828))))
#print axioms SloanJoin0060
