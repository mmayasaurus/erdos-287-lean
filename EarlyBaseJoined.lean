module

public import UpstreamBase
public import EarlyReplay51
public import LowerAssembly

@[expose] public section

namespace Erdos287

theorem verifiedBaseThroughEarlyLadder : intervalExcluded 2 earlyLadderUpper :=
  intervalExcluded_join _ _ _ _ initial_interval earlyreplayChain50 earlyBaseSeam

#print axioms verifiedBaseThroughEarlyLadder
end Erdos287
