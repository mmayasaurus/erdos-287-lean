import XingExecIteration
open scoped BigOperators
namespace Erdos287
#eval xingModRejectBool {5,15} (Finset.Icc 5 15) 3 15 3
#eval (xingExecIterate {108,112} (Finset.Icc 108 112) 108 3 112 10 1).1.card
#eval (xingExecIterate {108,112} (Finset.Icc 108 112) 108 3 112 10 1).2.card
#eval (xingExecIterate {12,68} (Finset.Icc 12 68) 12 3 68 20 2).1.card
#eval (xingExecIterate {12,68} (Finset.Icc 12 68) 12 3 68 20 2).2.card
end Erdos287
