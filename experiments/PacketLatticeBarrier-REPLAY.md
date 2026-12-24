# Smooth-denominator packet lattice barrier
The previous exact scan found 354 duplicate unit-mass packet groups, each with spacing one in its count lattice. A follow-up exact scan confirmed that every group had denominator d below the interval start and a free multiple of d in the interval. PacketLatticeBarrier.lean proves an all-scale explanation under explicit hypotheses: if 0<d≤b, b≥2a, d has no prime factor above P≥2, and B includes every denominator in [a,b] lacking prime factors above P, then d divides B. Indeed, the first dyadic multiple d*2^j at least a lies in [a,b] and remains free of prime factors above P. Hence the count lattice d/gcd(d,B) is trivial. This explains why simply coalescing small smooth packets while leaving all small-prime sites unrestricted cannot improve this lattice test.

The result does not apply if the complement excludes a needed multiple or if the packet denominator exceeds b. One next direction is to constrain the free dyadic multiples jointly instead of treating them as independently available.

Lean 4.37.1 verified all three theorems, standard axioms only. Replay in the pinned project:
```
lake env lean -R . PacketLatticeBarrier.lean
python PacketCountLatticeBarrier.py
```
