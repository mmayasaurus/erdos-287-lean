# Small-prime power to odd-prime packet propagation
PacketChainGeneral.lean proves the other orientation of the gap trigger and the all-off rule if a member of a two-pattern row is missing. PacketChainFixture.lean proves an actual-list implication in [4422,10171]: 6561 is forbidden by the maximal 3-power; 8748 is then forbidden at the next remaining level; crossing 8748/8749 forces the latter and activates the 673 row, giving 4711,8076,8749,10095. Checked under stated hypotheses with only standard axioms.

Exact finite experiments: 748 intervals, with all prime-power uniqueness constraints 740 already excluded, eight others excluded by binary row information. Restrict uniqueness to primes 2,3,5,7: 187 conflicts, 561 surviving, but disabling ties while retaining the pre-forbidden row sites gives exactly the same 187 conflicts. Thus no incremental contradiction attributable solely to packet ties in that comparison. There were 819 surviving intervals in a broader search; longest explicitly tracked small-prime unique omission → gap → packet activation has three nodes, illustrated above. The method does not extend W203.

Replay with Lean 4.37.1:
lake env lean -R . PacketChainGeneral.lean
lake env lean -R . PacketChainFixture.lean
python PacketChain.py
python PacketChainSmall.py
python PacketChainDeep.py
python PacketChainTieControl.py
