module

public import CompactPrime

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
theorem extSeed3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed11 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed89393 : IsPrimeNat 89393 :=
  primeNatOfCompact 89393 3 17 [2, 2, 2, 2, 37, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed37 (PrimeFactors.cons extSeed151 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed8224157 : IsPrimeNat 8224157 :=
  primeNatOfCompact 8224157 2 23 [2, 2, 23, 89393] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed23 (PrimeFactors.cons extSeed89393 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed312517967 : IsPrimeNat 312517967 :=
  primeNatOfCompact 312517967 5 29 [2, 19, 8224157] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed8224157 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2, 2, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed13 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed53 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2, 2, 2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed41 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2, 3, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed210157 : IsPrimeNat 210157 :=
  primeNatOfCompact 210157 2 18 [2, 2, 3, 83, 211] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed83 (PrimeFactors.cons extSeed211 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed314815187 : IsPrimeNat 314815187 :=
  primeNatOfCompact 314815187 5 29 [2, 7, 107, 210157] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed107 (PrimeFactors.cons extSeed210157 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed3851 : IsPrimeNat 3851 :=
  primeNatOfCompact 3851 2 12 [2, 5, 5, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed11 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed161743 : IsPrimeNat 161743 :=
  primeNatOfCompact 161743 5 18 [2, 3, 7, 3851] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed3851 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed317016281 : IsPrimeNat 317016281 :=
  primeNatOfCompact 317016281 3 29 [2, 2, 2, 5, 7, 7, 161743] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed161743 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed29 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1181 : IsPrimeNat 1181 :=
  primeNatOfCompact 1181 7 11 [2, 2, 5, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed59 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed15967121 : IsPrimeNat 15967121 :=
  primeNatOfCompact 15967121 3 24 [2, 2, 2, 2, 5, 13, 13, 1181] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed1181 (PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed319342421 : IsPrimeNat 319342421 :=
  primeNatOfCompact 319342421 2 29 [2, 2, 5, 15967121] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed15967121 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2, 3, 3, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed11 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1597 : IsPrimeNat 1597 :=
  primeNatOfCompact 1597 11 11 [2, 2, 3, 7, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed19 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed321616637 : IsPrimeNat 321616637 :=
  primeNatOfCompact 321616637 2 29 [2, 2, 11, 23, 199, 1597] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed23 (PrimeFactors.cons extSeed199 (PrimeFactors.cons extSeed1597 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2, 5, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed13 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed787 : IsPrimeNat 787 :=
  primeNatOfCompact 787 2 10 [2, 3, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed131 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed231379 : IsPrimeNat 231379 :=
  primeNatOfCompact 231379 2 18 [2, 3, 7, 7, 787] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed787 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed925517 : IsPrimeNat 925517 :=
  primeNatOfCompact 925517 2 20 [2, 2, 231379] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed231379 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed323930951 : IsPrimeNat 323930951 :=
  primeNatOfCompact 323930951 7 29 [2, 5, 5, 7, 925517] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed925517 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2, 2, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1524697 : IsPrimeNat 1524697 :=
  primeNatOfCompact 1524697 5 21 [2, 2, 2, 3, 17, 37, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed17 (PrimeFactors.cons extSeed37 (PrimeFactors.cons extSeed101 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed326285159 : IsPrimeNat 326285159 :=
  primeNatOfCompact 326285159 7 29 [2, 107, 1524697] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed107 (PrimeFactors.cons extSeed1524697 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2, 2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed23 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed8461 : IsPrimeNat 8461 :=
  primeNatOfCompact 8461 6 14 [2, 2, 3, 3, 5, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed47 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed328591397 : IsPrimeNat 328591397 :=
  primeNatOfCompact 328591397 5 29 [2, 2, 7, 19, 73, 8461] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed73 (PrimeFactors.cons extSeed8461 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2, 2, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed10247 : IsPrimeNat 10247 :=
  primeNatOfCompact 10247 5 14 [2, 47, 109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed47 (PrimeFactors.cons extSeed109 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed330978101 : IsPrimeNat 330978101 :=
  primeNatOfCompact 330978101 3 29 [2, 2, 5, 5, 17, 19, 10247] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed17 (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed10247 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed997 : IsPrimeNat 997 :=
  primeNatOfCompact 997 7 10 [2, 2, 3, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed83 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed3989 : IsPrimeNat 3989 :=
  primeNatOfCompact 3989 2 12 [2, 2, 997] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed997 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed33340063 : IsPrimeNat 33340063 :=
  primeNatOfCompact 33340063 5 25 [2, 3, 7, 199, 3989] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed199 (PrimeFactors.cons extSeed3989 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed333400631 : IsPrimeNat 333400631 :=
  primeNatOfCompact 333400631 7 29 [2, 5, 33340063] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed33340063 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2417 : IsPrimeNat 2417 :=
  primeNatOfCompact 2417 3 12 [2, 2, 2, 2, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed151 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2, 2, 2, 2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1447 : IsPrimeNat 1447 :=
  primeNatOfCompact 1447 3 11 [2, 3, 241] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed241 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed69457 : IsPrimeNat 69457 :=
  primeNatOfCompact 69457 5 17 [2, 2, 2, 2, 3, 1447] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed1447 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed335755139 : IsPrimeNat 335755139 :=
  primeNatOfCompact 335755139 2 29 [2, 2417, 69457] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed2417 (PrimeFactors.cons extSeed69457 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2, 2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1931 : IsPrimeNat 1931 :=
  primeNatOfCompact 1931 2 11 [2, 5, 193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed193 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed3863 : IsPrimeNat 3863 :=
  primeNatOfCompact 3863 5 12 [2, 1931] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed1931 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed338244281 : IsPrimeNat 338244281 :=
  primeNatOfCompact 338244281 3 29 [2, 2, 2, 5, 11, 199, 3863] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed199 (PrimeFactors.cons extSeed3863 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2, 2, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed37 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed40231 : IsPrimeNat 40231 :=
  primeNatOfCompact 40231 3 16 [2, 3, 3, 3, 5, 149] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed149 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed340756571 : IsPrimeNat 340756571 :=
  primeNatOfCompact 340756571 7 29 [2, 5, 7, 11, 11, 40231] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed40231 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed4019 : IsPrimeNat 4019 :=
  primeNatOfCompact 4019 2 12 [2, 7, 7, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed41 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed8039 : IsPrimeNat 8039 :=
  primeNatOfCompact 8039 11 13 [2, 4019] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed4019 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed257249 : IsPrimeNat 257249 :=
  primeNatOfCompact 257249 3 18 [2, 2, 2, 2, 2, 8039] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed8039 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed343170167 : IsPrimeNat 343170167 :=
  primeNatOfCompact 343170167 5 29 [2, 23, 29, 257249] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed23 (PrimeFactors.cons extSeed29 (PrimeFactors.cons extSeed257249 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2, 2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed631 : IsPrimeNat 631 :=
  primeNatOfCompact 631 3 10 [2, 3, 3, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed13883 : IsPrimeNat 13883 :=
  primeNatOfCompact 13883 2 14 [2, 11, 631] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed631 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed166597 : IsPrimeNat 166597 :=
  primeNatOfCompact 166597 2 18 [2, 2, 3, 13883] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13883 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed345522179 : IsPrimeNat 345522179 :=
  primeNatOfCompact 345522179 2 29 [2, 17, 61, 166597] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed17 (PrimeFactors.cons extSeed61 (PrimeFactors.cons extSeed166597 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed43201 : IsPrimeNat 43201 :=
  primeNatOfCompact 43201 23 16 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed348027257 : IsPrimeNat 348027257 :=
  primeNatOfCompact 348027257 3 29 [2, 2, 2, 19, 53, 43201] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed53 (PrimeFactors.cons extSeed43201 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed3761 : IsPrimeNat 3761 :=
  primeNatOfCompact 3761 3 12 [2, 2, 2, 2, 5, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed47 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed7523 : IsPrimeNat 7523 :=
  primeNatOfCompact 7523 2 13 [2, 3761] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3761 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed782393 : IsPrimeNat 782393 :=
  primeNatOfCompact 782393 3 20 [2, 2, 2, 13, 7523] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed7523 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed25036577 : IsPrimeNat 25036577 :=
  primeNatOfCompact 25036577 3 25 [2, 2, 2, 2, 2, 782393] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed782393 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed350512079 : IsPrimeNat 350512079 :=
  primeNatOfCompact 350512079 7 29 [2, 7, 25036577] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed25036577 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2, 2, 2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed21019 : IsPrimeNat 21019 :=
  primeNatOfCompact 21019 2 15 [2, 3, 31, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed31 (PrimeFactors.cons extSeed113 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed5044561 : IsPrimeNat 5044561 :=
  primeNatOfCompact 5044561 39 23 [2, 2, 2, 2, 3, 5, 21019] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed21019 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed353119271 : IsPrimeNat 353119271 :=
  primeNatOfCompact 353119271 7 29 [2, 5, 7, 5044561] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed5044561 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed941 : IsPrimeNat 941 :=
  primeNatOfCompact 941 2 10 [2, 2, 5, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed47 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed92219 : IsPrimeNat 92219 :=
  primeNatOfCompact 92219 2 17 [2, 7, 7, 941] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed941 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed737753 : IsPrimeNat 737753 :=
  primeNatOfCompact 737753 3 20 [2, 2, 2, 92219] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed92219 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed355596947 : IsPrimeNat 355596947 :=
  primeNatOfCompact 355596947 2 29 [2, 241, 737753] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed241 (PrimeFactors.cons extSeed737753 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed797 : IsPrimeNat 797 :=
  primeNatOfCompact 797 2 10 [2, 2, 199] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed199 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2341 : IsPrimeNat 2341 :=
  primeNatOfCompact 2341 7 12 [2, 2, 3, 3, 5, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed13 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed224737 : IsPrimeNat 224737 :=
  primeNatOfCompact 224737 11 18 [2, 2, 2, 2, 2, 3, 2341] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed2341 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed358230779 : IsPrimeNat 358230779 :=
  primeNatOfCompact 358230779 2 29 [2, 797, 224737] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed797 (PrimeFactors.cons extSeed224737 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed937 : IsPrimeNat 937 :=
  primeNatOfCompact 937 5 10 [2, 2, 2, 3, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed31859 : IsPrimeNat 31859 :=
  primeNatOfCompact 31859 2 15 [2, 17, 937] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed17 (PrimeFactors.cons extSeed937 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed360771317 : IsPrimeNat 360771317 :=
  primeNatOfCompact 360771317 2 29 [2, 2, 19, 149, 31859] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed149 (PrimeFactors.cons extSeed31859 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed17 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed599 : IsPrimeNat 599 :=
  primeNatOfCompact 599 7 10 [2, 13, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed23 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed4793 : IsPrimeNat 4793 :=
  primeNatOfCompact 4793 3 13 [2, 2, 2, 599] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed599 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed45418469 : IsPrimeNat 45418469 :=
  primeNatOfCompact 45418469 2 26 [2, 2, 23, 103, 4793] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed23 (PrimeFactors.cons extSeed103 (PrimeFactors.cons extSeed4793 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed90836939 : IsPrimeNat 90836939 :=
  primeNatOfCompact 90836939 2 27 [2, 45418469] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed45418469 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed181673879 : IsPrimeNat 181673879 :=
  primeNatOfCompact 181673879 7 28 [2, 90836939] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed90836939 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed363347759 : IsPrimeNat 363347759 :=
  primeNatOfCompact 363347759 11 29 [2, 181673879] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed181673879 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed116243 : IsPrimeNat 116243 :=
  primeNatOfCompact 116243 6 17 [2, 7, 19, 19, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed23 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed232487 : IsPrimeNat 232487 :=
  primeNatOfCompact 232487 5 18 [2, 116243] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed116243 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed365934539 : IsPrimeNat 365934539 :=
  primeNatOfCompact 365934539 2 29 [2, 787, 232487] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed787 (PrimeFactors.cons extSeed232487 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed337 : IsPrimeNat 337 :=
  primeNatOfCompact 337 10 9 [2, 2, 2, 2, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1316323 : IsPrimeNat 1316323 :=
  primeNatOfCompact 1316323 2 21 [2, 3, 3, 7, 31, 337] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed31 (PrimeFactors.cons extSeed337 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed368570441 : IsPrimeNat 368570441 :=
  primeNatOfCompact 368570441 3 29 [2, 2, 2, 5, 7, 1316323] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed1316323 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2, 3, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed11 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2, 2, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed67 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2, 2, 3, 3, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed11 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed371212469 : IsPrimeNat 371212469 :=
  primeNatOfCompact 371212469 2 29 [2, 2, 11, 79, 269, 397] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed79 (PrimeFactors.cons extSeed269 (PrimeFactors.cons extSeed397 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed338141 : IsPrimeNat 338141 :=
  primeNatOfCompact 338141 2 19 [2, 2, 5, 11, 29, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed29 (PrimeFactors.cons extSeed53 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed373983947 : IsPrimeNat 373983947 :=
  primeNatOfCompact 373983947 2 29 [2, 7, 79, 338141] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed79 (PrimeFactors.cons extSeed338141 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2, 2, 2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed11 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed89 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1451 : IsPrimeNat 1451 :=
  primeNatOfCompact 1451 2 11 [2, 5, 5, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed29 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed376607051 : IsPrimeNat 376607051 :=
  primeNatOfCompact 376607051 2 29 [2, 5, 5, 29, 179, 1451] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed29 (PrimeFactors.cons extSeed179 (PrimeFactors.cons extSeed1451 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1123 : IsPrimeNat 1123 :=
  primeNatOfCompact 1123 2 11 [2, 3, 11, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed17 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed19 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed4967 : IsPrimeNat 4967 :=
  primeNatOfCompact 4967 5 13 [2, 13, 191] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed191 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed379299989 : IsPrimeNat 379299989 :=
  primeNatOfCompact 379299989 2 29 [2, 2, 17, 1123, 4967] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed17 (PrimeFactors.cons extSeed1123 (PrimeFactors.cons extSeed4967 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2, 2, 2, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed17 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed694591 : IsPrimeNat 694591 :=
  primeNatOfCompact 694591 6 20 [2, 3, 5, 13, 13, 137] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed137 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed382025051 : IsPrimeNat 382025051 :=
  primeNatOfCompact 382025051 2 29 [2, 5, 5, 11, 694591] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed694591 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2, 3, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed23 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed329431 : IsPrimeNat 329431 :=
  primeNatOfCompact 329431 6 19 [2, 3, 5, 79, 139] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed79 (PrimeFactors.cons extSeed139 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed384775409 : IsPrimeNat 384775409 :=
  primeNatOfCompact 384775409 3 29 [2, 2, 2, 2, 73, 329431] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed73 (PrimeFactors.cons extSeed329431 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed449 : IsPrimeNat 449 :=
  primeNatOfCompact 449 3 9 [2, 2, 2, 2, 2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed61651 : IsPrimeNat 61651 :=
  primeNatOfCompact 61651 2 16 [2, 3, 3, 5, 5, 137] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed137 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed387538187 : IsPrimeNat 387538187 :=
  primeNatOfCompact 387538187 2 29 [2, 7, 449, 61651] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed449 (PrimeFactors.cons extSeed61651 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed24395821 : IsPrimeNat 24395821 :=
  primeNatOfCompact 24395821 10 25 [2, 2, 3, 5, 41, 47, 211] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed41 (PrimeFactors.cons extSeed47 (PrimeFactors.cons extSeed211 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed390333137 : IsPrimeNat 390333137 :=
  primeNatOfCompact 390333137 3 29 [2, 2, 2, 2, 24395821] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed24395821 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed19081 : IsPrimeNat 19081 :=
  primeNatOfCompact 19081 17 15 [2, 2, 2, 3, 3, 5, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed53 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed393221249 : IsPrimeNat 393221249 :=
  primeNatOfCompact 393221249 6 29 [2, 2, 2, 2, 2, 2, 2, 7, 23, 19081] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed23 (PrimeFactors.cons extSeed19081 (PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2, 2, 3, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed23 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1109 : IsPrimeNat 1109 :=
  primeNatOfCompact 1109 2 11 [2, 2, 277] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed277 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed179659 : IsPrimeNat 179659 :=
  primeNatOfCompact 179659 2 18 [2, 3, 3, 3, 3, 1109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed1109 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed197984219 : IsPrimeNat 197984219 :=
  primeNatOfCompact 197984219 2 28 [2, 19, 29, 179659] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed29 (PrimeFactors.cons extSeed179659 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed395968439 : IsPrimeNat 395968439 :=
  primeNatOfCompact 395968439 11 29 [2, 197984219] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed197984219 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2389 : IsPrimeNat 2389 :=
  primeNatOfCompact 2389 2 12 [2, 2, 3, 199] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed199 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed28669 : IsPrimeNat 28669 :=
  primeNatOfCompact 28669 6 15 [2, 2, 3, 2389] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed2389 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed398843129 : IsPrimeNat 398843129 :=
  primeNatOfCompact 398843129 3 29 [2, 2, 2, 37, 47, 28669] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed37 (PrimeFactors.cons extSeed47 (PrimeFactors.cons extSeed28669 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed821 : IsPrimeNat 821 :=
  primeNatOfCompact 821 2 10 [2, 2, 5, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed41 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed13591 : IsPrimeNat 13591 :=
  primeNatOfCompact 13591 3 14 [2, 3, 3, 5, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed151 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed244639 : IsPrimeNat 244639 :=
  primeNatOfCompact 244639 3 18 [2, 3, 3, 13591] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13591 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed401697239 : IsPrimeNat 401697239 :=
  primeNatOfCompact 401697239 11 29 [2, 821, 244639] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed821 (PrimeFactors.cons extSeed244639 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2719 : IsPrimeNat 2719 :=
  primeNatOfCompact 2719 3 12 [2, 3, 3, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed151 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed27191 : IsPrimeNat 27191 :=
  primeNatOfCompact 27191 26 15 [2, 5, 2719] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed2719 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed5057527 : IsPrimeNat 5057527 :=
  primeNatOfCompact 5057527 3 23 [2, 3, 31, 27191] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed31 (PrimeFactors.cons extSeed27191 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed20230109 : IsPrimeNat 20230109 :=
  primeNatOfCompact 20230109 2 25 [2, 2, 5057527] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5057527 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed404602181 : IsPrimeNat 404602181 :=
  primeNatOfCompact 404602181 2 29 [2, 2, 5, 20230109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed20230109 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed353 : IsPrimeNat 353 :=
  primeNatOfCompact 353 3 9 [2, 2, 2, 2, 2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed11 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1031 : IsPrimeNat 1031 :=
  primeNatOfCompact 1031 14 11 [2, 5, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed103 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed144341 : IsPrimeNat 144341 :=
  primeNatOfCompact 144341 2 18 [2, 2, 5, 7, 1031] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed1031 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed288683 : IsPrimeNat 288683 :=
  primeNatOfCompact 288683 2 19 [2, 144341] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed144341 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed407620397 : IsPrimeNat 407620397 :=
  primeNatOfCompact 407620397 2 29 [2, 2, 353, 288683] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed353 (PrimeFactors.cons extSeed288683 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2711 : IsPrimeNat 2711 :=
  primeNatOfCompact 2711 7 12 [2, 5, 271] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed271 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed16267 : IsPrimeNat 16267 :=
  primeNatOfCompact 16267 3 14 [2, 3, 2711] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed2711 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2700323 : IsPrimeNat 2700323 :=
  primeNatOfCompact 2700323 2 22 [2, 83, 16267] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed83 (PrimeFactors.cons extSeed16267 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed410449097 : IsPrimeNat 410449097 :=
  primeNatOfCompact 410449097 3 29 [2, 2, 2, 19, 2700323] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed2700323 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1327 : IsPrimeNat 1327 :=
  primeNatOfCompact 1327 3 11 [2, 3, 13, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed17 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed10334677 : IsPrimeNat 10334677 :=
  primeNatOfCompact 10334677 7 24 [2, 2, 3, 11, 59, 1327] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed59 (PrimeFactors.cons extSeed1327 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed413387081 : IsPrimeNat 413387081 :=
  primeNatOfCompact 413387081 3 29 [2, 2, 2, 5, 10334677] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed10334677 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2, 5, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed16927 : IsPrimeNat 16927 :=
  primeNatOfCompact 16927 6 15 [2, 3, 7, 13, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed31 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed416370347 : IsPrimeNat 416370347 :=
  primeNatOfCompact 416370347 2 29 [2, 7, 7, 251, 16927] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed251 (PrimeFactors.cons extSeed16927 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1213 : IsPrimeNat 1213 :=
  primeNatOfCompact 1213 2 11 [2, 2, 3, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed101 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2, 2, 2, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1879 : IsPrimeNat 1879 :=
  primeNatOfCompact 1879 6 11 [2, 3, 313] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed313 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed419377769 : IsPrimeNat 419377769 :=
  primeNatOfCompact 419377769 3 29 [2, 2, 2, 23, 1213, 1879] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed23 (PrimeFactors.cons extSeed1213 (PrimeFactors.cons extSeed1879 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed8123 : IsPrimeNat 8123 :=
  primeNatOfCompact 8123 2 13 [2, 31, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed31 (PrimeFactors.cons extSeed131 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed211199 : IsPrimeNat 211199 :=
  primeNatOfCompact 211199 7 18 [2, 13, 8123] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed8123 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed422398001 : IsPrimeNat 422398001 :=
  primeNatOfCompact 422398001 3 29 [2, 2, 2, 2, 5, 5, 5, 211199] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed211199 (PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1289 : IsPrimeNat 1289 :=
  primeNatOfCompact 1289 6 11 [2, 2, 2, 7, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed23 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2579 : IsPrimeNat 2579 :=
  primeNatOfCompact 2579 2 12 [2, 1289] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed1289 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed4255351 : IsPrimeNat 4255351 :=
  primeNatOfCompact 4255351 3 23 [2, 3, 5, 5, 11, 2579] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed2579 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed425535101 : IsPrimeNat 425535101 :=
  primeNatOfCompact 425535101 3 29 [2, 2, 5, 5, 4255351] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed4255351 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed455989 : IsPrimeNat 455989 :=
  primeNatOfCompact 455989 2 19 [2, 2, 3, 13, 37, 79] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed37 (PrimeFactors.cons extSeed79 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1823957 : IsPrimeNat 1823957 :=
  primeNatOfCompact 1823957 2 21 [2, 2, 455989] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed455989 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed14591657 : IsPrimeNat 14591657 :=
  primeNatOfCompact 14591657 3 24 [2, 2, 2, 1823957] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed1823957 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed963049363 : IsPrimeNat 963049363 :=
  primeNatOfCompact 963049363 2 30 [2, 3, 11, 14591657] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed14591657 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2001553 : IsPrimeNat 2001553 :=
  primeNatOfCompact 2001553 5 21 [2, 2, 2, 2, 3, 7, 7, 23, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed23 (PrimeFactors.cons extSeed37 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2, 2, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed5653 : IsPrimeNat 5653 :=
  primeNatOfCompact 5653 5 13 [2, 2, 3, 3, 157] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed157 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed29090339 : IsPrimeNat 29090339 :=
  primeNatOfCompact 29090339 2 25 [2, 31, 83, 5653] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed31 (PrimeFactors.cons extSeed83 (PrimeFactors.cons extSeed5653 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1499 : IsPrimeNat 1499 :=
  primeNatOfCompact 1499 2 11 [2, 7, 107] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed107 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2999 : IsPrimeNat 2999 :=
  primeNatOfCompact 2999 17 12 [2, 1499] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed1499 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed44773 : IsPrimeNat 44773 :=
  primeNatOfCompact 44773 5 16 [2, 2, 3, 7, 13, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed41 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed985007 : IsPrimeNat 985007 :=
  primeNatOfCompact 985007 7 20 [2, 11, 44773] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed44773 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed206782519511 : IsPrimeNat 206782519511 :=
  primeNatOfCompact 206782519511 7 38 [2, 5, 7, 2999, 985007] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed2999 (PrimeFactors.cons extSeed985007 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed601 : IsPrimeNat 601 :=
  primeNatOfCompact 601 7 10 [2, 2, 2, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed6011 : IsPrimeNat 6011 :=
  primeNatOfCompact 6011 2 13 [2, 5, 601] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed601 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed216397 : IsPrimeNat 216397 :=
  primeNatOfCompact 216397 2 18 [2, 2, 3, 3, 6011] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed6011 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed440151499 : IsPrimeNat 440151499 :=
  primeNatOfCompact 440151499 2 29 [2, 3, 3, 113, 216397] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed113 (PrimeFactors.cons extSeed216397 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2, 2, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed73 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed5861 : IsPrimeNat 5861 :=
  primeNatOfCompact 5861 3 13 [2, 2, 5, 293] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed293 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed46889 : IsPrimeNat 46889 :=
  primeNatOfCompact 46889 3 16 [2, 2, 2, 5861] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5861 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed847659343 : IsPrimeNat 847659343 :=
  primeNatOfCompact 847659343 6 30 [2, 3, 23, 131, 46889] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed23 (PrimeFactors.cons extSeed131 (PrimeFactors.cons extSeed46889 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed881 : IsPrimeNat 881 :=
  primeNatOfCompact 881 3 10 [2, 2, 2, 2, 5, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed11 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed21087617 : IsPrimeNat 21087617 :=
  primeNatOfCompact 21087617 3 25 [2, 2, 2, 2, 2, 2, 2, 11, 17, 881] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed17 (PrimeFactors.cons extSeed881 (PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2, 2, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed5801 : IsPrimeNat 5801 :=
  primeNatOfCompact 5801 3 13 [2, 2, 2, 5, 5, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed29 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2060062723 : IsPrimeNat 2060062723 :=
  primeNatOfCompact 2060062723 3 31 [2, 3, 3, 109, 181, 5801] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed109 (PrimeFactors.cons extSeed181 (PrimeFactors.cons extSeed5801 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed704546069 : IsPrimeNat 704546069 :=
  primeNatOfCompact 704546069 2 30 [2, 2, 19, 29, 29, 73, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed29 (PrimeFactors.cons extSeed29 (PrimeFactors.cons extSeed73 (PrimeFactors.cons extSeed151 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed29590934899 : IsPrimeNat 29590934899 :=
  primeNatOfCompact 29590934899 2 35 [2, 3, 7, 704546069] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed704546069 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1297 : IsPrimeNat 1297 :=
  primeNatOfCompact 1297 10 11 [2, 2, 2, 2, 3, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1783 : IsPrimeNat 1783 :=
  primeNatOfCompact 1783 10 11 [2, 3, 3, 3, 3, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed11 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed13875307 : IsPrimeNat 13875307 :=
  primeNatOfCompact 13875307 2 24 [2, 3, 1297, 1783] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed1297 (PrimeFactors.cons extSeed1783 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed52511 : IsPrimeNat 52511 :=
  primeNatOfCompact 52511 7 16 [2, 5, 59, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed59 (PrimeFactors.cons extSeed89 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed3255683 : IsPrimeNat 3255683 :=
  primeNatOfCompact 3255683 2 22 [2, 31, 52511] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed31 (PrimeFactors.cons extSeed52511 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed8681 : IsPrimeNat 8681 :=
  primeNatOfCompact 8681 15 14 [2, 2, 2, 5, 7, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed31 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed14219479 : IsPrimeNat 14219479 :=
  primeNatOfCompact 14219479 7 24 [2, 3, 3, 7, 13, 8681] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed8681 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed341267497 : IsPrimeNat 341267497 :=
  primeNatOfCompact 341267497 11 29 [2, 2, 2, 3, 14219479] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed14219479 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed81547 : IsPrimeNat 81547 :=
  primeNatOfCompact 81547 3 17 [2, 3, 13591] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13591 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed12721333 : IsPrimeNat 12721333 :=
  primeNatOfCompact 12721333 2 24 [2, 2, 3, 13, 81547] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed81547 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed4159 : IsPrimeNat 4159 :=
  primeNatOfCompact 4159 3 13 [2, 3, 3, 3, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed11 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1339199 : IsPrimeNat 1339199 :=
  primeNatOfCompact 1339199 7 21 [2, 7, 23, 4159] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed23 (PrimeFactors.cons extSeed4159 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed144633493 : IsPrimeNat 144633493 :=
  primeNatOfCompact 144633493 2 28 [2, 2, 3, 3, 3, 1339199] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed1339199 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2, 3, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed103669 : IsPrimeNat 103669 :=
  primeNatOfCompact 103669 6 17 [2, 2, 3, 53, 163] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed53 (PrimeFactors.cons extSeed163 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed6012803 : IsPrimeNat 6012803 :=
  primeNatOfCompact 6012803 2 23 [2, 29, 103669] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed29 (PrimeFactors.cons extSeed103669 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed231553043531 : IsPrimeNat 231553043531 :=
  primeNatOfCompact 231553043531 2 38 [2, 5, 3851, 6012803] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed3851 (PrimeFactors.cons extSeed6012803 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed619 : IsPrimeNat 619 :=
  primeNatOfCompact 619 2 10 [2, 3, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed103 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed2137 : IsPrimeNat 2137 :=
  primeNatOfCompact 2137 10 12 [2, 2, 2, 3, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed89 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed25175586697 : IsPrimeNat 25175586697 :=
  primeNatOfCompact 25175586697 5 35 [2, 2, 2, 3, 13, 61, 619, 2137] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed13 (PrimeFactors.cons extSeed61 (PrimeFactors.cons extSeed619 (PrimeFactors.cons extSeed2137 (PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed331 : IsPrimeNat 331 :=
  primeNatOfCompact 331 3 9 [2, 3, 5, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed11 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed509741 : IsPrimeNat 509741 :=
  primeNatOfCompact 509741 2 19 [2, 2, 5, 7, 11, 331] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed11 (PrimeFactors.cons extSeed331 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed10634216743 : IsPrimeNat 10634216743 :=
  primeNatOfCompact 10634216743 3 34 [2, 3, 3, 19, 61, 509741] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed19 (PrimeFactors.cons extSeed61 (PrimeFactors.cons extSeed509741 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed6133 : IsPrimeNat 6133 :=
  primeNatOfCompact 6133 5 13 [2, 2, 3, 7, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed73 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed24533 : IsPrimeNat 24533 :=
  primeNatOfCompact 24533 2 15 [2, 2, 6133] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed6133 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed10319659253 : IsPrimeNat 10319659253 :=
  primeNatOfCompact 10319659253 2 34 [2, 2, 7, 83, 181, 24533] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed83 (PrimeFactors.cons extSeed181 (PrimeFactors.cons extSeed24533 (PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed20639318507 : IsPrimeNat 20639318507 :=
  primeNatOfCompact 20639318507 2 35 [2, 10319659253] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed10319659253 (PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed1433 : IsPrimeNat 1433 :=
  primeNatOfCompact 1433 3 11 [2, 2, 2, 179] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed179 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed55681 : IsPrimeNat 55681 :=
  primeNatOfCompact 55681 11 16 [2, 2, 2, 2, 2, 2, 2, 3, 5, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed29 (PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed3989543651 : IsPrimeNat 3989543651 :=
  primeNatOfCompact 3989543651 2 32 [2, 5, 5, 1433, 55681] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed5 (PrimeFactors.cons extSeed1433 (PrimeFactors.cons extSeed55681 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed4999 : IsPrimeNat 4999 :=
  primeNatOfCompact 4999 3 13 [2, 3, 7, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed7 (PrimeFactors.cons extSeed17 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed89983 : IsPrimeNat 89983 :=
  primeNatOfCompact 89983 3 17 [2, 3, 3, 4999] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed3 (PrimeFactors.cons extSeed4999 (PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem extSeed59748713 : IsPrimeNat 59748713 :=
  primeNatOfCompact 59748713 3 26 [2, 2, 2, 83, 89983] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons extSeed83 (PrimeFactors.cons extSeed89983 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Erdos287
