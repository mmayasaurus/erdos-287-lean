# Combining cut debt and gap mass without double-counting
A checked lower bound adds the exact reciprocal mass of mandatory future sites to the minimum reciprocal mass of disjoint adjacent-pair edges that avoid those sites. The actual chosen denominators bound that sum from above. Unlike simply adding independent lower bounds, the disjointness prevents counting a site twice.

A concrete dense prefix [5,6,8,9], with terminal 22 selected, leaves 143/360. The 2^3 and 3^2 levels of the prefix force 16 and18 in the tail (each is its unique future carrier). These and terminal22 cost 259/1584, while the simple gap-only bound is 636256/1616615; each alone fits. The combined gap edges avoiding these selected sites (10,11),(12,13),(14,15),(19,20) plus mandatory sites require mass at least 46127/102960, exceeding the residual. Lean verifies the actual prefix exclusion under the explicit endpoint, interval and crossing assumptions. This is a small conditional mechanism test; other ordinary modular restrictions can also exclude it. W203 unchanged.

Replay Lean 4.37.1: lake env lean -R . CutGapJoint.lean; python CutGapJointSearch.py; python CutGapJointComposite.py.
