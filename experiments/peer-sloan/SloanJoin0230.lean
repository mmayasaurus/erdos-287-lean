import SloanJoin0220
import SloanSuffix2760
import SloanSuffix2772
import SloanSuffix2784
import SloanSuffix2796
import SloanSuffix2808
import SloanSuffix2820
import SloanSuffix2832
import SloanSuffix2844
import SloanSuffix2856
import SloanSuffix2868
open Windows
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 50000
theorem SloanJoin0230 : Chain (2^11893) (2^14773-1) :=
(Chain.join (2^14701-1)
 (Chain.join (2^14665-1)
 (Chain.join (2^14653-1)
 SloanJoin0220
 SloanSuffix2760)
 (Chain.join (2^14677-1)
 SloanSuffix2772
 (Chain.join (2^14689-1)
 SloanSuffix2784
 SloanSuffix2796)))
 (Chain.join (2^14737-1)
 (Chain.join (2^14713-1)
 SloanSuffix2808
 (Chain.join (2^14725-1)
 SloanSuffix2820
 SloanSuffix2832))
 (Chain.join (2^14749-1)
 SloanSuffix2844
 (Chain.join (2^14761-1)
 SloanSuffix2856
 SloanSuffix2868))))
#print axioms SloanJoin0230
