import XingUpperLayerPropagation
open scoped BigOperators
namespace Erdos287
#eval xingUpperRejectBool {4,9} (Finset.Icc 4 9) 3 9 1 10 100
#eval xingUpperRejectBool {4,9} (Finset.Icc 4 9) 3 9 2 10 100
#eval (xingUpperIterate {12,68} (Finset.Icc 12 68) 12 3 68 3 60 5000 2).2.card
#eval (xingUpperIterate {100,280} (Finset.Icc 100 280) 100 3 280 3 60 5000 2).2.card
end Erdos287
