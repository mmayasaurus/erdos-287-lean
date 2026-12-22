module
public import RosaBox
public import RequestEnumerate
public import CompactPrime
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

private theorem rank5Prime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime953 : IsPrimeNat 953 :=
  primeNatOfCompact 953 3 10 [2, 2, 2, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1907 : IsPrimeNat 1907 :=
  primeNatOfCompact 1907 2 11 [2, 953] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime953 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1801 : IsPrimeNat 1801 :=
  primeNatOfCompact 1801 11 11 [2, 2, 2, 3, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1621 : IsPrimeNat 1621 :=
  primeNatOfCompact 1621 2 11 [2, 2, 3, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1373 : IsPrimeNat 1373 :=
  primeNatOfCompact 1373 2 11 [2, 2, 7, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1249 : IsPrimeNat 1249 :=
  primeNatOfCompact 1249 7 11 [2, 2, 2, 2, 2, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime13 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1301 : IsPrimeNat 1301 :=
  primeNatOfCompact 1301 2 11 [2, 2, 5, 5, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime13 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1201 : IsPrimeNat 1201 :=
  primeNatOfCompact 1201 11 11 [2, 2, 2, 2, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1297 : IsPrimeNat 1297 :=
  primeNatOfCompact 1297 10 11 [2, 2, 2, 2, 3, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2, 5, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime131 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1579 : IsPrimeNat 1579 :=
  primeNatOfCompact 1579 3 11 [2, 3, 263] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime263 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2, 2, 2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime89 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2, 179] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime179 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime719 : IsPrimeNat 719 :=
  primeNatOfCompact 719 11 10 [2, 359] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime359 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1439 : IsPrimeNat 1439 :=
  primeNatOfCompact 1439 7 11 [2, 719] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime719 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime659 : IsPrimeNat 659 :=
  primeNatOfCompact 659 2 10 [2, 7, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime47 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1319 : IsPrimeNat 1319 :=
  primeNatOfCompact 1319 13 11 [2, 659] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime659 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1451 : IsPrimeNat 1451 :=
  primeNatOfCompact 1451 2 11 [2, 5, 5, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2, 2, 2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1583 : IsPrimeNat 1583 :=
  primeNatOfCompact 1583 5 11 [2, 7, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime113 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1693 : IsPrimeNat 1693 :=
  primeNatOfCompact 1693 2 11 [2, 2, 3, 3, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime47 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1787 : IsPrimeNat 1787 :=
  primeNatOfCompact 1787 2 11 [2, 19, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime19 ((PrimeFactors.cons rank5Prime47 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2, 2, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1061 : IsPrimeNat 1061 :=
  primeNatOfCompact 1061 2 11 [2, 2, 5, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime53 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1741 : IsPrimeNat 1741 :=
  primeNatOfCompact 1741 2 11 [2, 2, 3, 5, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2, 2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1607 : IsPrimeNat 1607 :=
  primeNatOfCompact 1607 5 11 [2, 11, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime73 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1033 : IsPrimeNat 1033 :=
  primeNatOfCompact 1033 5 11 [2, 2, 2, 3, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime43 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1279 : IsPrimeNat 1279 :=
  primeNatOfCompact 1279 3 11 [2, 3, 3, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime71 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1481 : IsPrimeNat 1481 :=
  primeNatOfCompact 1481 3 11 [2, 2, 2, 5, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime37 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1051 : IsPrimeNat 1051 :=
  primeNatOfCompact 1051 7 11 [2, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1489 : IsPrimeNat 1489 :=
  primeNatOfCompact 1489 14 11 [2, 2, 2, 2, 3, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime31 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1613 : IsPrimeNat 1613 :=
  primeNatOfCompact 1613 3 11 [2, 2, 13, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime31 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime307 : IsPrimeNat 307 :=
  primeNatOfCompact 307 5 9 [2, 3, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1229 : IsPrimeNat 1229 :=
  primeNatOfCompact 1229 2 11 [2, 2, 307] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime307 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime593 : IsPrimeNat 593 :=
  primeNatOfCompact 593 3 10 [2, 2, 2, 2, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime37 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1187 : IsPrimeNat 1187 :=
  primeNatOfCompact 1187 2 11 [2, 593] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime593 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2, 2, 2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1231 : IsPrimeNat 1231 :=
  primeNatOfCompact 1231 3 11 [2, 3, 5, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime41 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2, 2, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime809 : IsPrimeNat 809 :=
  primeNatOfCompact 809 3 10 [2, 2, 2, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime101 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1619 : IsPrimeNat 1619 :=
  primeNatOfCompact 1619 2 11 [2, 809] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime809 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1511 : IsPrimeNat 1511 :=
  primeNatOfCompact 1511 11 11 [2, 5, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime151 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime409 : IsPrimeNat 409 :=
  primeNatOfCompact 409 21 9 [2, 2, 2, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1637 : IsPrimeNat 1637 :=
  primeNatOfCompact 1637 2 11 [2, 2, 409] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime409 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1559 : IsPrimeNat 1559 :=
  primeNatOfCompact 1559 19 11 [2, 19, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime19 ((PrimeFactors.cons rank5Prime41 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2, 2, 3, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1663 : IsPrimeNat 1663 :=
  primeNatOfCompact 1663 3 11 [2, 3, 277] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime277 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1069 : IsPrimeNat 1069 :=
  primeNatOfCompact 1069 6 11 [2, 2, 3, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime89 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1657 : IsPrimeNat 1657 :=
  primeNatOfCompact 1657 11 11 [2, 2, 2, 3, 3, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2, 2, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime37 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1193 : IsPrimeNat 1193 :=
  primeNatOfCompact 1193 3 11 [2, 2, 2, 149] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime149 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2, 2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1709 : IsPrimeNat 1709 :=
  primeNatOfCompact 1709 3 11 [2, 2, 7, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime61 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime911 : IsPrimeNat 911 :=
  primeNatOfCompact 911 17 10 [2, 5, 7, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime13 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1823 : IsPrimeNat 1823 :=
  primeNatOfCompact 1823 5 11 [2, 911] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime911 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1237 : IsPrimeNat 1237 :=
  primeNatOfCompact 1237 2 11 [2, 2, 3, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime103 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1109 : IsPrimeNat 1109 :=
  primeNatOfCompact 1109 2 11 [2, 2, 277] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime277 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime16529 : IsPrimeNat 16529 :=
  primeNatOfCompact 16529 3 15 [2, 2, 2, 2, 1033] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime1033 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2927 : IsPrimeNat 2927 :=
  primeNatOfCompact 2927 5 12 [2, 7, 11, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime41 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime18593 : IsPrimeNat 18593 :=
  primeNatOfCompact 18593 3 15 [2, 2, 2, 2, 2, 7, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime83 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2, 2, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3271 : IsPrimeNat 3271 :=
  primeNatOfCompact 3271 3 12 [2, 3, 5, 109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime109 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime10847 : IsPrimeNat 10847 :=
  primeNatOfCompact 10847 5 14 [2, 11, 17, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime17 ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime24793 : IsPrimeNat 24793 :=
  primeNatOfCompact 24793 5 15 [2, 2, 2, 3, 1033] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1033 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2789 : IsPrimeNat 2789 :=
  primeNatOfCompact 2789 2 12 [2, 2, 17, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime17 ((PrimeFactors.cons rank5Prime41 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4003 : IsPrimeNat 4003 :=
  primeNatOfCompact 4003 2 12 [2, 3, 23, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime23 ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3673 : IsPrimeNat 3673 :=
  primeNatOfCompact 3673 5 12 [2, 2, 2, 3, 3, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4261 : IsPrimeNat 4261 :=
  primeNatOfCompact 4261 2 13 [2, 2, 3, 5, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime71 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2, 5, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4519 : IsPrimeNat 4519 :=
  primeNatOfCompact 4519 3 13 [2, 3, 3, 251] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime251 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime18077 : IsPrimeNat 18077 :=
  primeNatOfCompact 18077 2 15 [2, 2, 4519] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime4519 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime613 : IsPrimeNat 613 :=
  primeNatOfCompact 613 2 10 [2, 2, 3, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime14713 : IsPrimeNat 14713 :=
  primeNatOfCompact 14713 5 14 [2, 2, 2, 3, 613] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime613 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime21019 : IsPrimeNat 21019 :=
  primeNatOfCompact 21019 2 15 [2, 3, 31, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime31 ((PrimeFactors.cons rank5Prime113 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1103 : IsPrimeNat 1103 :=
  primeNatOfCompact 1103 5 11 [2, 19, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime19 ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2207 : IsPrimeNat 2207 :=
  primeNatOfCompact 2207 5 12 [2, 1103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime1103 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime6043 : IsPrimeNat 6043 :=
  primeNatOfCompact 6043 5 13 [2, 3, 19, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime19 ((PrimeFactors.cons rank5Prime53 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2293 : IsPrimeNat 2293 :=
  primeNatOfCompact 2293 2 12 [2, 2, 3, 191] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime191 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime9109 : IsPrimeNat 9109 :=
  primeNatOfCompact 9109 10 14 [2, 2, 3, 3, 11, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2, 2, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3547 : IsPrimeNat 3547 :=
  primeNatOfCompact 3547 2 12 [2, 3, 3, 197] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime197 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime29429 : IsPrimeNat 29429 :=
  primeNatOfCompact 29429 2 15 [2, 2, 7, 1051] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime1051 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime31531 : IsPrimeNat 31531 :=
  primeNatOfCompact 31531 2 15 [2, 3, 5, 1051] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime1051 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime17341 : IsPrimeNat 17341 :=
  primeNatOfCompact 17341 6 15 [2, 2, 3, 5, 17, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime17 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5659 : IsPrimeNat 5659 :=
  primeNatOfCompact 5659 2 13 [2, 3, 23, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime23 ((PrimeFactors.cons rank5Prime41 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2, 2, 3, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5039 : IsPrimeNat 5039 :=
  primeNatOfCompact 5039 11 13 [2, 11, 229] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime229 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime10079 : IsPrimeNat 10079 :=
  primeNatOfCompact 10079 11 14 [2, 5039] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5039 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime6101 : IsPrimeNat 6101 :=
  primeNatOfCompact 6101 2 13 [2, 2, 5, 5, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime61 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime439 : IsPrimeNat 439 :=
  primeNatOfCompact 439 15 9 [2, 3, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime73 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime25463 : IsPrimeNat 25463 :=
  primeNatOfCompact 25463 5 15 [2, 29, 439] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime29 ((PrimeFactors.cons rank5Prime439 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4421 : IsPrimeNat 4421 :=
  primeNatOfCompact 4421 3 13 [2, 2, 5, 13, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime14323 : IsPrimeNat 14323 :=
  primeNatOfCompact 14323 5 14 [2, 3, 7, 11, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime31 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2273 : IsPrimeNat 2273 :=
  primeNatOfCompact 2273 3 12 [2, 2, 2, 2, 2, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime71 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4547 : IsPrimeNat 4547 :=
  primeNatOfCompact 4547 2 13 [2, 2273] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime2273 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2, 2, 2, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2741 : IsPrimeNat 2741 :=
  primeNatOfCompact 2741 2 12 [2, 2, 5, 137] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime137 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime83 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime36073 : IsPrimeNat 36073 :=
  primeNatOfCompact 36073 5 16 [2, 2, 2, 3, 3, 3, 167] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime167 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime12829 : IsPrimeNat 12829 :=
  primeNatOfCompact 12829 2 14 [2, 2, 3, 1069] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1069 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5701 : IsPrimeNat 5701 :=
  primeNatOfCompact 5701 2 13 [2, 2, 3, 5, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2749 : IsPrimeNat 2749 :=
  primeNatOfCompact 2749 6 12 [2, 2, 3, 229] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime229 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2539 : IsPrimeNat 2539 :=
  primeNatOfCompact 2539 2 12 [2, 3, 3, 3, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime47 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime25657 : IsPrimeNat 25657 :=
  primeNatOfCompact 25657 5 15 [2, 2, 2, 3, 1069] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1069 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2, 2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime27793 : IsPrimeNat 27793 :=
  primeNatOfCompact 27793 5 15 [2, 2, 2, 2, 3, 3, 193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime193 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime14431 : IsPrimeNat 14431 :=
  primeNatOfCompact 14431 3 14 [2, 3, 5, 13, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime37 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5167 : IsPrimeNat 5167 :=
  primeNatOfCompact 5167 6 13 [2, 3, 3, 7, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime41 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime8017 : IsPrimeNat 8017 :=
  primeNatOfCompact 8017 5 13 [2, 2, 2, 2, 3, 167] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime167 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime32069 : IsPrimeNat 32069 :=
  primeNatOfCompact 32069 2 15 [2, 2, 8017] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime8017 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2, 2, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime43 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2423 : IsPrimeNat 2423 :=
  primeNatOfCompact 2423 5 12 [2, 7, 173] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime173 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime13309 : IsPrimeNat 13309 :=
  primeNatOfCompact 13309 6 14 [2, 2, 3, 1109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1109 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime8317 : IsPrimeNat 8317 :=
  primeNatOfCompact 8317 6 14 [2, 2, 3, 3, 3, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime11 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime7393 : IsPrimeNat 7393 :=
  primeNatOfCompact 7393 5 13 [2, 2, 2, 2, 2, 3, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime11 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2711 : IsPrimeNat 2711 :=
  primeNatOfCompact 2711 7 12 [2, 5, 271] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime271 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime443 : IsPrimeNat 443 :=
  primeNatOfCompact 443 2 9 [2, 13, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime887 : IsPrimeNat 887 :=
  primeNatOfCompact 887 5 10 [2, 443] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime443 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5323 : IsPrimeNat 5323 :=
  primeNatOfCompact 5323 5 13 [2, 3, 887] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime887 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4621 : IsPrimeNat 4621 :=
  primeNatOfCompact 4621 2 13 [2, 2, 3, 5, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime11 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime31051 : IsPrimeNat 31051 :=
  primeNatOfCompact 31051 11 15 [2, 3, 3, 3, 5, 5, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4297 : IsPrimeNat 4297 :=
  primeNatOfCompact 4297 5 13 [2, 2, 2, 3, 179] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime179 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime17189 : IsPrimeNat 17189 :=
  primeNatOfCompact 17189 2 15 [2, 2, 4297] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime4297 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4273 : IsPrimeNat 4273 :=
  primeNatOfCompact 4273 5 13 [2, 2, 2, 2, 3, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime89 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1409 : IsPrimeNat 1409 :=
  primeNatOfCompact 1409 3 11 [2, 2, 2, 2, 2, 2, 2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2819 : IsPrimeNat 2819 :=
  primeNatOfCompact 2819 2 12 [2, 1409] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime1409 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime23741 : IsPrimeNat 23741 :=
  primeNatOfCompact 23741 2 15 [2, 2, 5, 1187] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime1187 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2473 : IsPrimeNat 2473 :=
  primeNatOfCompact 2473 5 12 [2, 2, 2, 3, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime103 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4409 : IsPrimeNat 4409 :=
  primeNatOfCompact 4409 3 13 [2, 2, 2, 19, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime19 ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3877 : IsPrimeNat 3877 :=
  primeNatOfCompact 3877 2 12 [2, 2, 3, 17, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime17 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime16703 : IsPrimeNat 16703 :=
  primeNatOfCompact 16703 5 15 [2, 7, 1193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime1193 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime10141 : IsPrimeNat 10141 :=
  primeNatOfCompact 10141 2 14 [2, 2, 3, 5, 13, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime13 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime6263 : IsPrimeNat 6263 :=
  primeNatOfCompact 6263 5 13 [2, 31, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime31 ((PrimeFactors.cons rank5Prime101 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime28631 : IsPrimeNat 28631 :=
  primeNatOfCompact 28631 11 15 [2, 5, 7, 409] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime409 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2, 2, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime73 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime33403 : IsPrimeNat 33403 :=
  primeNatOfCompact 33403 3 16 [2, 3, 19, 293] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime19 ((PrimeFactors.cons rank5Prime293 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime14411 : IsPrimeNat 14411 :=
  primeNatOfCompact 14411 2 14 [2, 5, 11, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime131 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime9007 : IsPrimeNat 9007 :=
  primeNatOfCompact 9007 3 14 [2, 3, 19, 79] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime19 ((PrimeFactors.cons rank5Prime79 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime21617 : IsPrimeNat 21617 :=
  primeNatOfCompact 21617 3 15 [2, 2, 2, 2, 7, 193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime193 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime8807 : IsPrimeNat 8807 :=
  primeNatOfCompact 8807 5 14 [2, 7, 17, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime17 ((PrimeFactors.cons rank5Prime37 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1973 : IsPrimeNat 1973 :=
  primeNatOfCompact 1973 2 11 [2, 2, 17, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime17 ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime33629 : IsPrimeNat 33629 :=
  primeNatOfCompact 33629 2 16 [2, 2, 7, 1201] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime1201 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5147 : IsPrimeNat 5147 :=
  primeNatOfCompact 5147 2 13 [2, 31, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime31 ((PrimeFactors.cons rank5Prime83 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime14747 : IsPrimeNat 14747 :=
  primeNatOfCompact 14747 2 14 [2, 73, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime73 ((PrimeFactors.cons rank5Prime101 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime499 : IsPrimeNat 499 :=
  primeNatOfCompact 499 7 9 [2, 3, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime83 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1997 : IsPrimeNat 1997 :=
  primeNatOfCompact 1997 2 11 [2, 2, 499] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime499 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime22123 : IsPrimeNat 22123 :=
  primeNatOfCompact 22123 2 15 [2, 3, 3, 1229] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1229 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime751 : IsPrimeNat 751 :=
  primeNatOfCompact 751 3 10 [2, 3, 5, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime9013 : IsPrimeNat 9013 :=
  primeNatOfCompact 9013 5 14 [2, 2, 3, 751] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime751 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime7681 : IsPrimeNat 7681 :=
  primeNatOfCompact 7681 17 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime10651 : IsPrimeNat 10651 :=
  primeNatOfCompact 10651 7 14 [2, 3, 5, 5, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime71 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2647 : IsPrimeNat 2647 :=
  primeNatOfCompact 2647 3 12 [2, 3, 3, 3, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4001 : IsPrimeNat 4001 :=
  primeNatOfCompact 4001 3 12 [2, 2, 2, 2, 2, 5, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime19697 : IsPrimeNat 19697 :=
  primeNatOfCompact 19697 3 15 [2, 2, 2, 2, 1231] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime1231 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime523 : IsPrimeNat 523 :=
  primeNatOfCompact 523 2 10 [2, 3, 3, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5231 : IsPrimeNat 5231 :=
  primeNatOfCompact 5231 7 13 [2, 5, 523] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime523 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime10463 : IsPrimeNat 10463 :=
  primeNatOfCompact 10463 5 14 [2, 5231] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5231 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3539 : IsPrimeNat 3539 :=
  primeNatOfCompact 3539 2 12 [2, 29, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime29 ((PrimeFactors.cons rank5Prime61 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime641 : IsPrimeNat 641 :=
  primeNatOfCompact 641 3 10 [2, 2, 2, 2, 2, 2, 2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3847 : IsPrimeNat 3847 :=
  primeNatOfCompact 3847 5 12 [2, 3, 641] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime641 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime11489 : IsPrimeNat 11489 :=
  primeNatOfCompact 11489 3 14 [2, 2, 2, 2, 2, 359] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime359 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2, 2, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime14843 : IsPrimeNat 14843 :=
  primeNatOfCompact 14843 2 14 [2, 41, 181] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime41 ((PrimeFactors.cons rank5Prime181 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime17317 : IsPrimeNat 17317 :=
  primeNatOfCompact 17317 2 15 [2, 2, 3, 3, 13, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime37 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime773 : IsPrimeNat 773 :=
  primeNatOfCompact 773 2 10 [2, 2, 193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime193 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime9277 : IsPrimeNat 9277 :=
  primeNatOfCompact 9277 5 14 [2, 2, 3, 773] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime773 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3181 : IsPrimeNat 3181 :=
  primeNatOfCompact 3181 7 12 [2, 2, 3, 5, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime53 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4241 : IsPrimeNat 4241 :=
  primeNatOfCompact 4241 3 13 [2, 2, 2, 2, 5, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime53 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime16699 : IsPrimeNat 16699 :=
  primeNatOfCompact 16699 3 15 [2, 3, 11, 11, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime12491 : IsPrimeNat 12491 :=
  primeNatOfCompact 12491 2 14 [2, 5, 1249] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime1249 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime281 : IsPrimeNat 281 :=
  primeNatOfCompact 281 3 9 [2, 2, 2, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime22481 : IsPrimeNat 22481 :=
  primeNatOfCompact 22481 3 15 [2, 2, 2, 2, 5, 281] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime281 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime24979 : IsPrimeNat 24979 :=
  primeNatOfCompact 24979 2 15 [2, 3, 23, 181] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime23 ((PrimeFactors.cons rank5Prime181 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime27479 : IsPrimeNat 27479 :=
  primeNatOfCompact 27479 7 15 [2, 11, 1249] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime1249 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4639 : IsPrimeNat 4639 :=
  primeNatOfCompact 4639 3 13 [2, 3, 773] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime773 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime11657 : IsPrimeNat 11657 :=
  primeNatOfCompact 11657 3 14 [2, 2, 2, 31, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime31 ((PrimeFactors.cons rank5Prime47 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2, 251] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime251 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime6037 : IsPrimeNat 6037 :=
  primeNatOfCompact 6037 5 13 [2, 2, 3, 503] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime503 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3517 : IsPrimeNat 3517 :=
  primeNatOfCompact 3517 2 12 [2, 2, 3, 293] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime293 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime15349 : IsPrimeNat 15349 :=
  primeNatOfCompact 15349 2 14 [2, 2, 3, 1279] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1279 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1039 : IsPrimeNat 1039 :=
  primeNatOfCompact 1039 3 11 [2, 3, 173] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime173 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4157 : IsPrimeNat 4157 :=
  primeNatOfCompact 4157 2 13 [2, 2, 1039] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime1039 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3581 : IsPrimeNat 3581 :=
  primeNatOfCompact 3581 2 12 [2, 2, 5, 179] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime179 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3023 : IsPrimeNat 3023 :=
  primeNatOfCompact 3023 5 12 [2, 1511] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime1511 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime8431 : IsPrimeNat 8431 :=
  primeNatOfCompact 8431 3 14 [2, 3, 5, 281] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime281 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime6917 : IsPrimeNat 6917 :=
  primeNatOfCompact 6917 2 13 [2, 2, 7, 13, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime25939 : IsPrimeNat 25939 :=
  primeNatOfCompact 25939 3 15 [2, 3, 3, 11, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime131 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime619 : IsPrimeNat 619 :=
  primeNatOfCompact 619 2 10 [2, 3, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime103 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime13619 : IsPrimeNat 13619 :=
  primeNatOfCompact 13619 2 14 [2, 11, 619] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime619 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime317 : IsPrimeNat 317 :=
  primeNatOfCompact 317 2 9 [2, 2, 79] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime79 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime9511 : IsPrimeNat 9511 :=
  primeNatOfCompact 9511 3 14 [2, 3, 5, 317] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime317 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4447 : IsPrimeNat 4447 :=
  primeNatOfCompact 4447 3 13 [2, 3, 3, 13, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime13009 : IsPrimeNat 13009 :=
  primeNatOfCompact 13009 7 14 [2, 2, 2, 2, 3, 271] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime271 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime607 : IsPrimeNat 607 :=
  primeNatOfCompact 607 3 10 [2, 3, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime101 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3643 : IsPrimeNat 3643 :=
  primeNatOfCompact 3643 2 12 [2, 3, 607] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime607 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime23417 : IsPrimeNat 23417 :=
  primeNatOfCompact 23417 3 15 [2, 2, 2, 2927] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime2927 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime26021 : IsPrimeNat 26021 :=
  primeNatOfCompact 26021 2 15 [2, 2, 5, 1301] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime1301 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4391 : IsPrimeNat 4391 :=
  primeNatOfCompact 4391 14 13 [2, 5, 439] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime439 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2, 2, 2, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime467 : IsPrimeNat 467 :=
  primeNatOfCompact 467 2 9 [2, 233] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime233 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime12143 : IsPrimeNat 12143 :=
  primeNatOfCompact 12143 10 14 [2, 13, 467] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime467 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2143 : IsPrimeNat 2143 :=
  primeNatOfCompact 2143 3 12 [2, 3, 3, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime8573 : IsPrimeNat 8573 :=
  primeNatOfCompact 8573 2 14 [2, 2, 2143] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime2143 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4177 : IsPrimeNat 4177 :=
  primeNatOfCompact 4177 5 13 [2, 2, 2, 2, 3, 3, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime29 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime29017 : IsPrimeNat 29017 :=
  primeNatOfCompact 29017 5 15 [2, 2, 2, 3, 3, 13, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime31 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime17807 : IsPrimeNat 17807 :=
  primeNatOfCompact 17807 5 15 [2, 29, 307] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime29 ((PrimeFactors.cons rank5Prime307 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3089 : IsPrimeNat 3089 :=
  primeNatOfCompact 3089 3 12 [2, 2, 2, 2, 193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime193 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2, 3, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime6521 : IsPrimeNat 6521 :=
  primeNatOfCompact 6521 6 13 [2, 2, 2, 5, 163] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime163 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime13043 : IsPrimeNat 13043 :=
  primeNatOfCompact 13043 2 14 [2, 6521] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime6521 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime14389 : IsPrimeNat 14389 :=
  primeNatOfCompact 14389 2 14 [2, 2, 3, 11, 109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime109 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime20147 : IsPrimeNat 20147 :=
  primeNatOfCompact 20147 6 15 [2, 7, 1439] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime1439 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime25903 : IsPrimeNat 25903 :=
  primeNatOfCompact 25903 5 15 [2, 3, 3, 1439] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1439 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1151 : IsPrimeNat 1151 :=
  primeNatOfCompact 1151 17 11 [2, 5, 5, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime6907 : IsPrimeNat 6907 :=
  primeNatOfCompact 6907 2 13 [2, 3, 1151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1151 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5441 : IsPrimeNat 5441 :=
  primeNatOfCompact 5441 3 13 [2, 2, 2, 2, 2, 2, 5, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2, 3, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4643 : IsPrimeNat 4643 :=
  primeNatOfCompact 4643 5 13 [2, 11, 211] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime211 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime29021 : IsPrimeNat 29021 :=
  primeNatOfCompact 29021 2 15 [2, 2, 5, 1451] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime1451 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime691 : IsPrimeNat 691 :=
  primeNatOfCompact 691 3 10 [2, 3, 5, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime6911 : IsPrimeNat 6911 :=
  primeNatOfCompact 6911 7 13 [2, 5, 691] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime691 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime311 : IsPrimeNat 311 :=
  primeNatOfCompact 311 17 9 [2, 5, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime31 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime15551 : IsPrimeNat 15551 :=
  primeNatOfCompact 15551 7 14 [2, 5, 5, 311] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime311 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2, 3, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime11 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime6701 : IsPrimeNat 6701 :=
  primeNatOfCompact 6701 2 13 [2, 2, 5, 5, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime67 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime26801 : IsPrimeNat 26801 :=
  primeNatOfCompact 26801 3 15 [2, 2, 2, 2, 5, 5, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime67 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime18131 : IsPrimeNat 18131 :=
  primeNatOfCompact 18131 7 15 [2, 5, 7, 7, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime37 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime27197 : IsPrimeNat 27197 :=
  primeNatOfCompact 27197 2 15 [2, 2, 13, 523] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime13 ((PrimeFactors.cons rank5Prime523 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2557 : IsPrimeNat 2557 :=
  primeNatOfCompact 2557 2 12 [2, 2, 3, 3, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime71 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1429 : IsPrimeNat 1429 :=
  primeNatOfCompact 1429 6 11 [2, 2, 3, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime34297 : IsPrimeNat 34297 :=
  primeNatOfCompact 34297 5 16 [2, 2, 2, 3, 1429] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1429 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime421 : IsPrimeNat 421 :=
  primeNatOfCompact 421 2 9 [2, 2, 3, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4211 : IsPrimeNat 4211 :=
  primeNatOfCompact 4211 6 13 [2, 5, 421] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime421 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime9473 : IsPrimeNat 9473 :=
  primeNatOfCompact 9473 3 14 [2, 2, 2, 2, 2, 2, 2, 2, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime37 (PrimeFactors.nil)))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime18947 : IsPrimeNat 18947 :=
  primeNatOfCompact 18947 2 15 [2, 9473] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime9473 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime8443 : IsPrimeNat 8443 :=
  primeNatOfCompact 8443 2 14 [2, 3, 3, 7, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime67 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime4523 : IsPrimeNat 4523 :=
  primeNatOfCompact 4523 5 13 [2, 7, 17, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime17 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime8311 : IsPrimeNat 8311 :=
  primeNatOfCompact 8311 3 14 [2, 3, 5, 277] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime277 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime491 : IsPrimeNat 491 :=
  primeNatOfCompact 491 2 9 [2, 5, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime7 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime8839 : IsPrimeNat 8839 :=
  primeNatOfCompact 8839 3 14 [2, 3, 3, 491] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime491 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime457 : IsPrimeNat 457 :=
  primeNatOfCompact 457 13 9 [2, 2, 2, 3, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime13711 : IsPrimeNat 13711 :=
  primeNatOfCompact 13711 6 14 [2, 3, 5, 457] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime457 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime16937 : IsPrimeNat 16937 :=
  primeNatOfCompact 16937 3 15 [2, 2, 2, 29, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime29 ((PrimeFactors.cons rank5Prime73 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3943 : IsPrimeNat 3943 :=
  primeNatOfCompact 3943 3 12 [2, 3, 3, 3, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime73 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime16189 : IsPrimeNat 16189 :=
  primeNatOfCompact 16189 2 14 [2, 2, 3, 19, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime19 ((PrimeFactors.cons rank5Prime71 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime2161 : IsPrimeNat 2161 :=
  primeNatOfCompact 2161 23 12 [2, 2, 2, 2, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime12967 : IsPrimeNat 12967 :=
  primeNatOfCompact 12967 3 14 [2, 3, 2161] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime2161 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime12277 : IsPrimeNat 12277 :=
  primeNatOfCompact 12277 2 14 [2, 2, 3, 3, 11, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime31 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime1933 : IsPrimeNat 1933 :=
  primeNatOfCompact 1933 5 11 [2, 2, 3, 7, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime23197 : IsPrimeNat 23197 :=
  primeNatOfCompact 23197 2 15 [2, 2, 3, 1933] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime1933 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime5987 : IsPrimeNat 5987 :=
  primeNatOfCompact 5987 2 13 [2, 41, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime41 ((PrimeFactors.cons rank5Prime73 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime9311 : IsPrimeNat 9311 :=
  primeNatOfCompact 9311 7 14 [2, 5, 7, 7, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime9029 : IsPrimeNat 9029 :=
  primeNatOfCompact 9029 2 14 [2, 2, 37, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime37 ((PrimeFactors.cons rank5Prime61 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime10253 : IsPrimeNat 10253 :=
  primeNatOfCompact 10253 2 14 [2, 2, 11, 233] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime233 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime20507 : IsPrimeNat 20507 :=
  primeNatOfCompact 20507 2 15 [2, 10253] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime10253 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime3917 : IsPrimeNat 3917 :=
  primeNatOfCompact 3917 2 12 [2, 2, 11, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime11 ((PrimeFactors.cons rank5Prime89 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime829 : IsPrimeNat 829 :=
  primeNatOfCompact 829 2 10 [2, 2, 3, 3, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime34819 : IsPrimeNat 34819 :=
  primeNatOfCompact 34819 2 16 [2, 3, 7, 829] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime829 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime28591 : IsPrimeNat 28591 :=
  primeNatOfCompact 28591 3 15 [2, 3, 5, 953] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime5 ((PrimeFactors.cons rank5Prime953 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime18229 : IsPrimeNat 18229 :=
  primeNatOfCompact 18229 2 15 [2, 2, 3, 7, 7, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime3 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime31 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank5Prime26699 : IsPrimeNat 26699 :=
  primeNatOfCompact 26699 2 15 [2, 7, 1907] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank5Prime7 ((PrimeFactors.cons rank5Prime1907 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ck26699_1 : (requestSums 26699 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck12967_1 : (requestSums 12967 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck3089_4 : (requestSums 3089 27720 [4] (List.range' 4 8)).contains 0 = false := by decide +kernel
private theorem ck13043_2 : (requestSums 13043 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck12491_1 : (requestSums 12491 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck22481_1 : (requestSums 22481 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck24979_1 : (requestSums 24979 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck27479_1 : (requestSums 27479 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck4639_7 : (requestSums 4639 420 [7] (List.range' 3 5)).contains 0 = false := by decide +kernel
private theorem ck11657_3 : (requestSums 11657 6 [3] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck6037_6 : (requestSums 6037 60 [6] (List.range' 3 4)).contains 0 = false := by decide +kernel
private theorem ck13009_1 : (requestSums 13009 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck3643_5 : (requestSums 3643 2520 [5] (List.range' 4 7)).contains 0 = false := by decide +kernel
private theorem ck23417_1 : (requestSums 23417 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck26021_1 : (requestSums 26021 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck4391_8 : (requestSums 4391 840 [8] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck12143_3 : (requestSums 12143 6 [3] (List.range' 1 3)).contains 0 = false := by decide +kernel
private theorem ck14411_1 : (requestSums 14411 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck9007_2 : (requestSums 9007 12 [2] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck21617_1 : (requestSums 21617 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck8807_3 : (requestSums 8807 12 [3] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck1973_14 : (requestSums 1973 12252240 [14] (List.range' 7 12)).contains 0 = false := by decide +kernel
private theorem ck33629_1 : (requestSums 33629 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck5147_7 : (requestSums 5147 420 [7] (List.range' 3 5)).contains 0 = false := by decide +kernel
private theorem ck8431_2 : (requestSums 8431 12 [2] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck6917_3 : (requestSums 6917 60 [3] (List.range' 2 4)).contains 0 = false := by decide +kernel
private theorem ck25939_1 : (requestSums 25939 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck13619_2 : (requestSums 13619 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck9511_3 : (requestSums 9511 6 [3] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck4447_7 : (requestSums 4447 840 [7] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck4211_3 : (requestSums 4211 840 [3] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck18947_1 : (requestSums 18947 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck14389_1 : (requestSums 14389 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck20147_1 : (requestSums 20147 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck25903_1 : (requestSums 25903 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck6907_5 : (requestSums 6907 60 [5] (List.range' 2 4)).contains 0 = false := by decide +kernel
private theorem ck8573_2 : (requestSums 8573 12 [2] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck23741_1 : (requestSums 23741 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck4177_6 : (requestSums 4177 840 [6] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck29017_1 : (requestSums 29017 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck17807_2 : (requestSums 17807 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck5441_4 : (requestSums 5441 60 [4] (List.range' 3 4)).contains 0 = false := by decide +kernel
private theorem ck4643_5 : (requestSums 4643 420 [5] (List.range' 3 5)).contains 0 = false := by decide +kernel
private theorem ck29021_1 : (requestSums 29021 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck8443_3 : (requestSums 8443 12 [3] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck4523_7 : (requestSums 4523 840 [7] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck8311_4 : (requestSums 8311 12 [4] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck9311_2 : (requestSums 9311 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck9029_3 : (requestSums 9029 12 [3] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck28591_1 : (requestSums 28591 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck5659_3 : (requestSums 5659 60 [3] (List.range' 3 4)).contains 0 = false := by decide +kernel
private theorem ck10079_2 : (requestSums 10079 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck6101_4 : (requestSums 6101 60 [4] (List.range' 2 4)).contains 0 = false := by decide +kernel
private theorem ck25463_1 : (requestSums 25463 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck4421_6 : (requestSums 4421 840 [6] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck14323_2 : (requestSums 14323 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck4547_7 : (requestSums 4547 840 [7] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck2741_12 : (requestSums 2741 360360 [12] (List.range' 5 9)).contains 0 = false := by decide +kernel
private theorem ck36073_1 : (requestSums 36073 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck3917_4 : (requestSums 3917 2520 [4] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck34819_1 : (requestSums 34819 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck8839_2 : (requestSums 8839 12 [2] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck16529_1 : (requestSums 16529 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck2927_6 : (requestSums 2927 27720 [6] (List.range' 5 8)).contains 0 = false := by decide +kernel
private theorem ck18593_1 : (requestSums 18593 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck3271_6 : (requestSums 3271 27720 [6] (List.range' 4 8)).contains 0 = false := by decide +kernel
private theorem ck10847_2 : (requestSums 10847 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck24793_1 : (requestSums 24793 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck2789_10 : (requestSums 2789 360360 [10] (List.range' 5 9)).contains 0 = false := by decide +kernel
private theorem ck4003_8 : (requestSums 4003 2520 [8] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck3673_9 : (requestSums 3673 2520 [9] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck4261_8 : (requestSums 4261 840 [8] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck18077_2 : (requestSums 18077 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck3517_4 : (requestSums 3517 2520 [4] (List.range' 4 7)).contains 0 = false := by decide +kernel
private theorem ck15349_1 : (requestSums 15349 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck4157_4 : (requestSums 4157 840 [4] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck3581_5 : (requestSums 3581 2520 [5] (List.range' 4 7)).contains 0 = false := by decide +kernel
private theorem ck3023_11 : (requestSums 3023 27720 [11] (List.range' 4 9)).contains 0 = false := by decide +kernel
private theorem ck6911_3 : (requestSums 6911 60 [3] (List.range' 2 4)).contains 0 = false := by decide +kernel
private theorem ck15551_2 : (requestSums 15551 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck14713_1 : (requestSums 14713 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck21019_1 : (requestSums 21019 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck2207_10 : (requestSums 2207 720720 [10] (List.range' 6 11)).contains 0 = false := by decide +kernel
private theorem ck6043_4 : (requestSums 6043 60 [4] (List.range' 3 4)).contains 0 = false := by decide +kernel
private theorem ck2293_11 : (requestSums 2293 360360 [11] (List.range' 6 10)).contains 0 = false := by decide +kernel
private theorem ck9109_3 : (requestSums 9109 12 [3] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck3547_8 : (requestSums 3547 2520 [8] (List.range' 4 7)).contains 0 = false := by decide +kernel
private theorem ck29429_1 : (requestSums 29429 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck31531_1 : (requestSums 31531 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck17341_2 : (requestSums 17341 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck6701_2 : (requestSums 6701 60 [2] (List.range' 2 4)).contains 0 = false := by decide +kernel
private theorem ck26801_1 : (requestSums 26801 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck13711_2 : (requestSums 13711 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck16937_2 : (requestSums 16937 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck3943_9 : (requestSums 3943 2520 [9] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck14747_1 : (requestSums 14747 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck1997_8 : (requestSums 1997 12252240 [8] (List.range' 7 12)).contains 0 = false := by decide +kernel
private theorem ck22123_1 : (requestSums 22123 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck9013_3 : (requestSums 9013 12 [3] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck7681_4 : (requestSums 7681 12 [4] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck10651_3 : (requestSums 10651 6 [3] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck2647_13 : (requestSums 2647 360360 [13] (List.range' 5 9)).contains 0 = false := by decide +kernel
private theorem ck4273_5 : (requestSums 4273 840 [5] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck2819_8 : (requestSums 2819 27720 [8] (List.range' 5 8)).contains 0 = false := by decide +kernel
private theorem ck2473_12 : (requestSums 2473 360360 [12] (List.range' 5 10)).contains 0 = false := by decide +kernel
private theorem ck4409_7 : (requestSums 4409 840 [7] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck4001_4 : (requestSums 4001 2520 [4] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck19697_1 : (requestSums 19697 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck10463_2 : (requestSums 10463 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck3539_8 : (requestSums 3539 2520 [8] (List.range' 4 7)).contains 0 = false := by decide +kernel
private theorem ck3847_8 : (requestSums 3847 2520 [8] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck11489_3 : (requestSums 11489 6 [3] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck16189_1 : (requestSums 16189 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck18131_1 : (requestSums 18131 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck27197_1 : (requestSums 27197 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck2557_13 : (requestSums 2557 360360 [13] (List.range' 5 10)).contains 0 = false := by decide +kernel
private theorem ck12277_2 : (requestSums 12277 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck4157_3 : (requestSums 4157 840 [3] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck34297_1 : (requestSums 34297 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck5987_5 : (requestSums 5987 60 [5] (List.range' 3 4)).contains 0 = false := by decide +kernel
private theorem ck12829_1 : (requestSums 12829 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck5701_3 : (requestSums 5701 60 [3] (List.range' 3 4)).contains 0 = false := by decide +kernel
private theorem ck2749_7 : (requestSums 2749 360360 [7] (List.range' 5 9)).contains 0 = false := by decide +kernel
private theorem ck2539_8 : (requestSums 2539 360360 [8] (List.range' 5 10)).contains 0 = false := by decide +kernel
private theorem ck25657_1 : (requestSums 25657 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck27793_1 : (requestSums 27793 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck14431_2 : (requestSums 14431 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck5167_6 : (requestSums 5167 420 [6] (List.range' 3 5)).contains 0 = false := by decide +kernel
private theorem ck32069_1 : (requestSums 32069 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck2423_15 : (requestSums 2423 360360 [15] (List.range' 5 11)).contains 0 = false := by decide +kernel
private theorem ck23197_1 : (requestSums 23197 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck3877_4 : (requestSums 3877 2520 [4] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck16703_1 : (requestSums 16703 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck10141_2 : (requestSums 10141 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck6263_4 : (requestSums 6263 60 [4] (List.range' 2 4)).contains 0 = false := by decide +kernel
private theorem ck28631_1 : (requestSums 28631 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck33403_1 : (requestSums 33403 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck20507_1 : (requestSums 20507 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck18229_1 : (requestSums 18229 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck14843_1 : (requestSums 14843 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck17317_1 : (requestSums 17317 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck9277_2 : (requestSums 9277 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck3181_7 : (requestSums 3181 27720 [7] (List.range' 4 8)).contains 0 = false := by decide +kernel
private theorem ck4241_7 : (requestSums 4241 840 [7] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck16699_2 : (requestSums 16699 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck13309_1 : (requestSums 13309 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck8317_2 : (requestSums 8317 12 [2] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck7393_3 : (requestSums 7393 12 [3] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck2711_9 : (requestSums 2711 360360 [9] (List.range' 5 9)).contains 0 = false := by decide +kernel
private theorem ck5323_5 : (requestSums 5323 60 [5] (List.range' 3 4)).contains 0 = false := by decide +kernel
private theorem ck4621_6 : (requestSums 4621 420 [6] (List.range' 3 5)).contains 0 = false := by decide +kernel
private theorem ck31051_1 : (requestSums 31051 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck17189_2 : (requestSums 17189 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck_clash1907 : (requestSums 1907 232792560 [14, 17, 18] (List.range' 7 13)).contains 0 = false := by decide +kernel
private theorem ck_clash1801 : (requestSums 1801 232792560 [18, 9] (List.range' 7 14)).contains 0 = false := by decide +kernel
private theorem ck_clash1621 : (requestSums 1621 232792560 [8, 10, 20] (List.range' 8 15)).contains 0 = false := by decide +kernel
private theorem ck_clash1249 : (requestSums 1249 2329089562800 [10, 18, 20, 22, 26, 28, 29, 25, 27] (List.range' 10 20)).contains 0 = false := by decide +kernel
private theorem ck_clash1301 : (requestSums 1301 80313433200 [10, 14, 18, 20, 27, 28, 24, 12] (List.range' 10 19)).contains 0 = false := by decide +kernel
private theorem ck_clash1201 : (requestSums 1201 2329089562800 [12, 15, 18, 22, 23, 28, 30, 13, 26] (List.range' 11 20)).contains 0 = false := by decide +kernel
private theorem ck_clash1297 : (requestSums 1297 80313433200 [13, 16, 20, 21, 22, 24, 26, 28] (List.range' 10 19)).contains 0 = false := by decide +kernel
private theorem ck_clash1579 : (requestSums 1579 5354228880 [8, 12, 23, 20] (List.range' 8 16)).contains 0 = false := by decide +kernel
private theorem ck_clash1439 : (requestSums 1439 26771144400 [10, 14, 18, 24, 11, 20] (List.range' 9 17)).contains 0 = false := by decide +kernel
private theorem ck_clash1319 : (requestSums 1319 80313433200 [13, 18, 19, 22, 27, 12, 11] (List.range' 10 18)).contains 0 = false := by decide +kernel
private theorem ck_clash1451 : (requestSums 1451 26771144400 [15, 16, 20, 10, 12] (List.range' 9 17)).contains 0 = false := by decide +kernel
private theorem ck_clash1583 : (requestSums 1583 5354228880 [16, 20, 21, 11, 10] (List.range' 8 16)).contains 0 = false := by decide +kernel
private theorem ck_clash1693 : (requestSums 1693 232792560 [11, 16, 17, 19] (List.range' 8 14)).contains 0 = false := by decide +kernel
private theorem ck_clash1787 : (requestSums 1787 232792560 [16, 18, 19] (List.range' 7 14)).contains 0 = false := by decide +kernel
private theorem ck_clash1061 : (requestSums 1061 144403552893600 [16, 19, 23, 24, 25, 27, 30, 31, 34, 32, 22] (List.range' 12 23)).contains 0 = false := by decide +kernel
private theorem ck_clash1741 : (requestSums 1741 232792560 [9, 20, 12, 15] (List.range' 7 15)).contains 0 = false := by decide +kernel
private theorem ck_clash1607 : (requestSums 1607 232792560 [11, 13, 9] (List.range' 8 15)).contains 0 = false := by decide +kernel
private theorem ck_clash1033 : (requestSums 1033 144403552893600 [16, 17, 18, 19, 21, 24, 27, 31, 32, 33, 35, 14, 26] (List.range' 12 24)).contains 0 = false := by decide +kernel
private theorem ck_clash1279 : (requestSums 1279 80313433200 [11, 12, 13, 14, 26, 21, 22] (List.range' 10 19)).contains 0 = false := by decide +kernel
private theorem ck_clash1481 : (requestSums 1481 5354228880 [14, 21, 19, 22] (List.range' 9 16)).contains 0 = false := by decide +kernel
private theorem ck_clash1051 : (requestSums 1051 144403552893600 [14, 20, 21, 23, 24, 26, 27, 28, 30, 33, 31, 17] (List.range' 12 23)).contains 0 = false := by decide +kernel
private theorem ck_clash1489 : (requestSums 1489 5354228880 [9, 18, 12, 13] (List.range' 9 16)).contains 0 = false := by decide +kernel
private theorem ck_clash1613 : (requestSums 1613 232792560 [17, 21, 22, 12, 16] (List.range' 8 15)).contains 0 = false := by decide +kernel
private theorem ck_clash1229 : (requestSums 1229 2329089562800 [12, 13, 18, 22, 25, 26, 28, 21, 17] (List.range' 10 20)).contains 0 = false := by decide +kernel
private theorem ck_clash1187 : (requestSums 1187 2329089562800 [18, 19, 20, 25, 26, 22, 28] (List.range' 11 20)).contains 0 = false := by decide +kernel
private theorem ck_clash1231 : (requestSums 1231 2329089562800 [13, 16, 17, 23, 25, 28, 27, 29] (List.range' 10 20)).contains 0 = false := by decide +kernel
private theorem ck_clash1619 : (requestSums 1619 232792560 [10, 16, 14, 19] (List.range' 8 15)).contains 0 = false := by decide +kernel
private theorem ck_clash1511 : (requestSums 1511 5354228880 [12, 18, 22, 15, 13] (List.range' 9 16)).contains 0 = false := by decide +kernel
private theorem ck_clash1637 : (requestSums 1637 232792560 [15, 19, 12, 20] (List.range' 8 15)).contains 0 = false := by decide +kernel
private theorem ck_clash1559 : (requestSums 1559 5354228880 [8, 22, 21, 16] (List.range' 8 16)).contains 0 = false := by decide +kernel
private theorem ck_clash1663 : (requestSums 1663 232792560 [18, 15, 9] (List.range' 8 15)).contains 0 = false := by decide +kernel
private theorem ck_clash1069 : (requestSums 1069 144403552893600 [12, 16, 18, 19, 24, 26, 27, 29, 30, 34, 14, 31] (List.range' 12 23)).contains 0 = false := by decide +kernel
private theorem ck_clash1657 : (requestSums 1657 232792560 [14, 20, 18] (List.range' 8 15)).contains 0 = false := by decide +kernel
private theorem ck_clash1193 : (requestSums 1193 2329089562800 [13, 14, 17, 21, 24, 28, 25, 19] (List.range' 11 20)).contains 0 = false := by decide +kernel
private theorem ck_clash1709 : (requestSums 1709 232792560 [12, 18, 16] (List.range' 8 14)).contains 0 = false := by decide +kernel
private theorem ck_clash1823 : (requestSums 1823 232792560 [10, 15, 19] (List.range' 7 14)).contains 0 = false := by decide +kernel
private theorem ck_clash1237 : (requestSums 1237 2329089562800 [12, 14, 15, 18, 24, 27, 28, 26] (List.range' 10 20)).contains 0 = false := by decide +kernel
private theorem ck_clash1109 : (requestSums 1109 144403552893600 [12, 15, 20, 22, 24, 25, 28, 31, 29, 26] (List.range' 11 22)).contains 0 = false := by decide +kernel
private theorem ck_center_clash : (requestSums 1373 26771144400 [9, 19, 25, 23, 17, 26, 21] (List.range' 9 18)).contains 0 = false := by decide +kernel

theorem rank5_wider_box (xs : List Nat)
    (hg : smallGaps xs) (hlo : ∀ d ∈ xs, 12089 ≤ d) (hhi : ∀ d ∈ xs, d ≤ 36596)
    (hl : ∃ d ∈ xs, d ≤ 12356) (hr : ∃ d ∈ xs, 36429 ≤ d)
    (he : numer xs = denom xs) : False := by
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo d hd; omega
  have cover (p a K : Nat) (hpa : p*(a-1) < 12089) (hpk : 36596 < p*(a+K)) (hp' : 0 < p)
      (d : Nat) (hd : d ∈ xs) (dvd : p ∣ d) : d/p ∈ List.range' a K := by
    have h1 := hlo d hd
    have h2 := hhi d hd
    have h3 := Nat.div_mul_cancel dvd
    have low : a ≤ d/p := by
      apply Nat.le_of_not_gt
      intro h
      have hl : d/p ≤ a-1 := by omega
      have hmul := Nat.mul_le_mul_left p hl
      rw [Nat.mul_comm p (d/p), h3] at hmul
      omega
    have high : d/p < a+K := (Nat.div_lt_iff_lt_mul hp').2 (by simpa [Nat.mul_comm] using (Nat.lt_of_le_of_lt h2 hpk))
    exact List.mem_range'.mpr ⟨d/p-a,by omega,by omega⟩
  have row1907 := confined_row_choices 1907 232792560 7 13 xs rank5Prime1907.1 rank5Prime1907.2 hg hp he
    (cover 1907 7 13 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1801 := confined_row_choices 1801 232792560 7 14 xs rank5Prime1801.1 rank5Prime1801.2 hg hp he
    (cover 1801 7 14 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1621 := confined_row_choices 1621 232792560 8 15 xs rank5Prime1621.1 rank5Prime1621.2 hg hp he
    (cover 1621 8 15 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1373 := confined_row_choices 1373 26771144400 9 18 xs rank5Prime1373.1 rank5Prime1373.2 hg hp he
    (cover 1373 9 18 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1249 := confined_row_choices 1249 2329089562800 10 20 xs rank5Prime1249.1 rank5Prime1249.2 hg hp he
    (cover 1249 10 20 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1301 := confined_row_choices 1301 80313433200 10 19 xs rank5Prime1301.1 rank5Prime1301.2 hg hp he
    (cover 1301 10 19 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1201 := confined_row_choices 1201 2329089562800 11 20 xs rank5Prime1201.1 rank5Prime1201.2 hg hp he
    (cover 1201 11 20 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1297 := confined_row_choices 1297 80313433200 10 19 xs rank5Prime1297.1 rank5Prime1297.2 hg hp he
    (cover 1297 10 19 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1579 := confined_row_choices 1579 5354228880 8 16 xs rank5Prime1579.1 rank5Prime1579.2 hg hp he
    (cover 1579 8 16 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1439 := confined_row_choices 1439 26771144400 9 17 xs rank5Prime1439.1 rank5Prime1439.2 hg hp he
    (cover 1439 9 17 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1319 := confined_row_choices 1319 80313433200 10 18 xs rank5Prime1319.1 rank5Prime1319.2 hg hp he
    (cover 1319 10 18 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1451 := confined_row_choices 1451 26771144400 9 17 xs rank5Prime1451.1 rank5Prime1451.2 hg hp he
    (cover 1451 9 17 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1583 := confined_row_choices 1583 5354228880 8 16 xs rank5Prime1583.1 rank5Prime1583.2 hg hp he
    (cover 1583 8 16 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1693 := confined_row_choices 1693 232792560 8 14 xs rank5Prime1693.1 rank5Prime1693.2 hg hp he
    (cover 1693 8 14 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1787 := confined_row_choices 1787 232792560 7 14 xs rank5Prime1787.1 rank5Prime1787.2 hg hp he
    (cover 1787 7 14 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1061 := confined_row_choices 1061 144403552893600 12 23 xs rank5Prime1061.1 rank5Prime1061.2 hg hp he
    (cover 1061 12 23 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1741 := confined_row_choices 1741 232792560 7 15 xs rank5Prime1741.1 rank5Prime1741.2 hg hp he
    (cover 1741 7 15 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1607 := confined_row_choices 1607 232792560 8 15 xs rank5Prime1607.1 rank5Prime1607.2 hg hp he
    (cover 1607 8 15 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1033 := confined_row_choices 1033 144403552893600 12 24 xs rank5Prime1033.1 rank5Prime1033.2 hg hp he
    (cover 1033 12 24 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1279 := confined_row_choices 1279 80313433200 10 19 xs rank5Prime1279.1 rank5Prime1279.2 hg hp he
    (cover 1279 10 19 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1481 := confined_row_choices 1481 5354228880 9 16 xs rank5Prime1481.1 rank5Prime1481.2 hg hp he
    (cover 1481 9 16 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1051 := confined_row_choices 1051 144403552893600 12 23 xs rank5Prime1051.1 rank5Prime1051.2 hg hp he
    (cover 1051 12 23 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1489 := confined_row_choices 1489 5354228880 9 16 xs rank5Prime1489.1 rank5Prime1489.2 hg hp he
    (cover 1489 9 16 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1613 := confined_row_choices 1613 232792560 8 15 xs rank5Prime1613.1 rank5Prime1613.2 hg hp he
    (cover 1613 8 15 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1229 := confined_row_choices 1229 2329089562800 10 20 xs rank5Prime1229.1 rank5Prime1229.2 hg hp he
    (cover 1229 10 20 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1187 := confined_row_choices 1187 2329089562800 11 20 xs rank5Prime1187.1 rank5Prime1187.2 hg hp he
    (cover 1187 11 20 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1231 := confined_row_choices 1231 2329089562800 10 20 xs rank5Prime1231.1 rank5Prime1231.2 hg hp he
    (cover 1231 10 20 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1619 := confined_row_choices 1619 232792560 8 15 xs rank5Prime1619.1 rank5Prime1619.2 hg hp he
    (cover 1619 8 15 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1511 := confined_row_choices 1511 5354228880 9 16 xs rank5Prime1511.1 rank5Prime1511.2 hg hp he
    (cover 1511 9 16 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1637 := confined_row_choices 1637 232792560 8 15 xs rank5Prime1637.1 rank5Prime1637.2 hg hp he
    (cover 1637 8 15 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1559 := confined_row_choices 1559 5354228880 8 16 xs rank5Prime1559.1 rank5Prime1559.2 hg hp he
    (cover 1559 8 16 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1663 := confined_row_choices 1663 232792560 8 15 xs rank5Prime1663.1 rank5Prime1663.2 hg hp he
    (cover 1663 8 15 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1069 := confined_row_choices 1069 144403552893600 12 23 xs rank5Prime1069.1 rank5Prime1069.2 hg hp he
    (cover 1069 12 23 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1657 := confined_row_choices 1657 232792560 8 15 xs rank5Prime1657.1 rank5Prime1657.2 hg hp he
    (cover 1657 8 15 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1193 := confined_row_choices 1193 2329089562800 11 20 xs rank5Prime1193.1 rank5Prime1193.2 hg hp he
    (cover 1193 11 20 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1709 := confined_row_choices 1709 232792560 8 14 xs rank5Prime1709.1 rank5Prime1709.2 hg hp he
    (cover 1709 8 14 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1823 := confined_row_choices 1823 232792560 7 14 xs rank5Prime1823.1 rank5Prime1823.2 hg hp he
    (cover 1823 7 14 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1237 := confined_row_choices 1237 2329089562800 10 20 xs rank5Prime1237.1 rank5Prime1237.2 hg hp he
    (cover 1237 10 20 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1109 := confined_row_choices 1109 144403552893600 11 22 xs rank5Prime1109.1 rank5Prime1109.2 hg hp he
    (cover 1109 11 22 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row16529 := confined_row_choices 16529 2 1 2 xs rank5Prime16529.1 rank5Prime16529.2 hg hp he
    (cover 16529 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2927 := confined_row_choices 2927 27720 5 8 xs rank5Prime2927.1 rank5Prime2927.2 hg hp he
    (cover 2927 5 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row18593 := confined_row_choices 18593 1 1 1 xs rank5Prime18593.1 rank5Prime18593.2 hg hp he
    (cover 18593 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3271 := confined_row_choices 3271 27720 4 8 xs rank5Prime3271.1 rank5Prime3271.2 hg hp he
    (cover 3271 4 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row10847 := confined_row_choices 10847 6 2 2 xs rank5Prime10847.1 rank5Prime10847.2 hg hp he
    (cover 10847 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row24793 := confined_row_choices 24793 1 1 1 xs rank5Prime24793.1 rank5Prime24793.2 hg hp he
    (cover 24793 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2789 := confined_row_choices 2789 360360 5 9 xs rank5Prime2789.1 rank5Prime2789.2 hg hp he
    (cover 2789 5 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4003 := confined_row_choices 4003 2520 4 6 xs rank5Prime4003.1 rank5Prime4003.2 hg hp he
    (cover 4003 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3673 := confined_row_choices 3673 2520 4 6 xs rank5Prime3673.1 rank5Prime3673.2 hg hp he
    (cover 3673 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4261 := confined_row_choices 4261 840 3 6 xs rank5Prime4261.1 rank5Prime4261.2 hg hp he
    (cover 4261 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row18077 := confined_row_choices 18077 2 1 2 xs rank5Prime18077.1 rank5Prime18077.2 hg hp he
    (cover 18077 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row14713 := confined_row_choices 14713 2 1 2 xs rank5Prime14713.1 rank5Prime14713.2 hg hp he
    (cover 14713 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row21019 := confined_row_choices 21019 1 1 1 xs rank5Prime21019.1 rank5Prime21019.2 hg hp he
    (cover 21019 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2207 := confined_row_choices 2207 720720 6 11 xs rank5Prime2207.1 rank5Prime2207.2 hg hp he
    (cover 2207 6 11 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6043 := confined_row_choices 6043 60 3 4 xs rank5Prime6043.1 rank5Prime6043.2 hg hp he
    (cover 6043 3 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2293 := confined_row_choices 2293 360360 6 10 xs rank5Prime2293.1 rank5Prime2293.2 hg hp he
    (cover 2293 6 10 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9109 := confined_row_choices 9109 12 2 3 xs rank5Prime9109.1 rank5Prime9109.2 hg hp he
    (cover 9109 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3547 := confined_row_choices 3547 2520 4 7 xs rank5Prime3547.1 rank5Prime3547.2 hg hp he
    (cover 3547 4 7 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row29429 := confined_row_choices 29429 1 1 1 xs rank5Prime29429.1 rank5Prime29429.2 hg hp he
    (cover 29429 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row31531 := confined_row_choices 31531 1 1 1 xs rank5Prime31531.1 rank5Prime31531.2 hg hp he
    (cover 31531 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row17341 := confined_row_choices 17341 2 1 2 xs rank5Prime17341.1 rank5Prime17341.2 hg hp he
    (cover 17341 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row5659 := confined_row_choices 5659 60 3 4 xs rank5Prime5659.1 rank5Prime5659.2 hg hp he
    (cover 5659 3 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row10079 := confined_row_choices 10079 6 2 2 xs rank5Prime10079.1 rank5Prime10079.2 hg hp he
    (cover 10079 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6101 := confined_row_choices 6101 60 2 4 xs rank5Prime6101.1 rank5Prime6101.2 hg hp he
    (cover 6101 2 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row25463 := confined_row_choices 25463 1 1 1 xs rank5Prime25463.1 rank5Prime25463.2 hg hp he
    (cover 25463 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4421 := confined_row_choices 4421 840 3 6 xs rank5Prime4421.1 rank5Prime4421.2 hg hp he
    (cover 4421 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row14323 := confined_row_choices 14323 2 1 2 xs rank5Prime14323.1 rank5Prime14323.2 hg hp he
    (cover 14323 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4547 := confined_row_choices 4547 840 3 6 xs rank5Prime4547.1 rank5Prime4547.2 hg hp he
    (cover 4547 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2741 := confined_row_choices 2741 360360 5 9 xs rank5Prime2741.1 rank5Prime2741.2 hg hp he
    (cover 2741 5 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row36073 := confined_row_choices 36073 1 1 1 xs rank5Prime36073.1 rank5Prime36073.2 hg hp he
    (cover 36073 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row12829 := confined_row_choices 12829 2 1 2 xs rank5Prime12829.1 rank5Prime12829.2 hg hp he
    (cover 12829 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row5701 := confined_row_choices 5701 60 3 4 xs rank5Prime5701.1 rank5Prime5701.2 hg hp he
    (cover 5701 3 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2749 := confined_row_choices 2749 360360 5 9 xs rank5Prime2749.1 rank5Prime2749.2 hg hp he
    (cover 2749 5 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2539 := confined_row_choices 2539 360360 5 10 xs rank5Prime2539.1 rank5Prime2539.2 hg hp he
    (cover 2539 5 10 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row25657 := confined_row_choices 25657 1 1 1 xs rank5Prime25657.1 rank5Prime25657.2 hg hp he
    (cover 25657 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row27793 := confined_row_choices 27793 1 1 1 xs rank5Prime27793.1 rank5Prime27793.2 hg hp he
    (cover 27793 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row14431 := confined_row_choices 14431 2 1 2 xs rank5Prime14431.1 rank5Prime14431.2 hg hp he
    (cover 14431 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row5167 := confined_row_choices 5167 420 3 5 xs rank5Prime5167.1 rank5Prime5167.2 hg hp he
    (cover 5167 3 5 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row32069 := confined_row_choices 32069 1 1 1 xs rank5Prime32069.1 rank5Prime32069.2 hg hp he
    (cover 32069 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2423 := confined_row_choices 2423 360360 5 11 xs rank5Prime2423.1 rank5Prime2423.2 hg hp he
    (cover 2423 5 11 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row13309 := confined_row_choices 13309 2 1 2 xs rank5Prime13309.1 rank5Prime13309.2 hg hp he
    (cover 13309 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8317 := confined_row_choices 8317 12 2 3 xs rank5Prime8317.1 rank5Prime8317.2 hg hp he
    (cover 8317 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row7393 := confined_row_choices 7393 12 2 3 xs rank5Prime7393.1 rank5Prime7393.2 hg hp he
    (cover 7393 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2711 := confined_row_choices 2711 360360 5 9 xs rank5Prime2711.1 rank5Prime2711.2 hg hp he
    (cover 2711 5 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row5323 := confined_row_choices 5323 60 3 4 xs rank5Prime5323.1 rank5Prime5323.2 hg hp he
    (cover 5323 3 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4621 := confined_row_choices 4621 420 3 5 xs rank5Prime4621.1 rank5Prime4621.2 hg hp he
    (cover 4621 3 5 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row31051 := confined_row_choices 31051 1 1 1 xs rank5Prime31051.1 rank5Prime31051.2 hg hp he
    (cover 31051 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row17189 := confined_row_choices 17189 2 1 2 xs rank5Prime17189.1 rank5Prime17189.2 hg hp he
    (cover 17189 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4273 := confined_row_choices 4273 840 3 6 xs rank5Prime4273.1 rank5Prime4273.2 hg hp he
    (cover 4273 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2819 := confined_row_choices 2819 27720 5 8 xs rank5Prime2819.1 rank5Prime2819.2 hg hp he
    (cover 2819 5 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row23741 := confined_row_choices 23741 1 1 1 xs rank5Prime23741.1 rank5Prime23741.2 hg hp he
    (cover 23741 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2473 := confined_row_choices 2473 360360 5 10 xs rank5Prime2473.1 rank5Prime2473.2 hg hp he
    (cover 2473 5 10 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4409 := confined_row_choices 4409 840 3 6 xs rank5Prime4409.1 rank5Prime4409.2 hg hp he
    (cover 4409 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3877 := confined_row_choices 3877 2520 4 6 xs rank5Prime3877.1 rank5Prime3877.2 hg hp he
    (cover 3877 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row16703 := confined_row_choices 16703 2 1 2 xs rank5Prime16703.1 rank5Prime16703.2 hg hp he
    (cover 16703 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row10141 := confined_row_choices 10141 6 2 2 xs rank5Prime10141.1 rank5Prime10141.2 hg hp he
    (cover 10141 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6263 := confined_row_choices 6263 60 2 4 xs rank5Prime6263.1 rank5Prime6263.2 hg hp he
    (cover 6263 2 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row28631 := confined_row_choices 28631 1 1 1 xs rank5Prime28631.1 rank5Prime28631.2 hg hp he
    (cover 28631 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row33403 := confined_row_choices 33403 1 1 1 xs rank5Prime33403.1 rank5Prime33403.2 hg hp he
    (cover 33403 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row14411 := confined_row_choices 14411 2 1 2 xs rank5Prime14411.1 rank5Prime14411.2 hg hp he
    (cover 14411 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9007 := confined_row_choices 9007 12 2 3 xs rank5Prime9007.1 rank5Prime9007.2 hg hp he
    (cover 9007 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row21617 := confined_row_choices 21617 1 1 1 xs rank5Prime21617.1 rank5Prime21617.2 hg hp he
    (cover 21617 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8807 := confined_row_choices 8807 12 2 3 xs rank5Prime8807.1 rank5Prime8807.2 hg hp he
    (cover 8807 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1973 := confined_row_choices 1973 12252240 7 12 xs rank5Prime1973.1 rank5Prime1973.2 hg hp he
    (cover 1973 7 12 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row33629 := confined_row_choices 33629 1 1 1 xs rank5Prime33629.1 rank5Prime33629.2 hg hp he
    (cover 33629 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row5147 := confined_row_choices 5147 420 3 5 xs rank5Prime5147.1 rank5Prime5147.2 hg hp he
    (cover 5147 3 5 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row14747 := confined_row_choices 14747 2 1 2 xs rank5Prime14747.1 rank5Prime14747.2 hg hp he
    (cover 14747 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1997 := confined_row_choices 1997 12252240 7 12 xs rank5Prime1997.1 rank5Prime1997.2 hg hp he
    (cover 1997 7 12 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row22123 := confined_row_choices 22123 1 1 1 xs rank5Prime22123.1 rank5Prime22123.2 hg hp he
    (cover 22123 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9013 := confined_row_choices 9013 12 2 3 xs rank5Prime9013.1 rank5Prime9013.2 hg hp he
    (cover 9013 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row7681 := confined_row_choices 7681 12 2 3 xs rank5Prime7681.1 rank5Prime7681.2 hg hp he
    (cover 7681 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row10651 := confined_row_choices 10651 6 2 2 xs rank5Prime10651.1 rank5Prime10651.2 hg hp he
    (cover 10651 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2647 := confined_row_choices 2647 360360 5 9 xs rank5Prime2647.1 rank5Prime2647.2 hg hp he
    (cover 2647 5 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4001 := confined_row_choices 4001 2520 4 6 xs rank5Prime4001.1 rank5Prime4001.2 hg hp he
    (cover 4001 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row19697 := confined_row_choices 19697 1 1 1 xs rank5Prime19697.1 rank5Prime19697.2 hg hp he
    (cover 19697 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row10463 := confined_row_choices 10463 6 2 2 xs rank5Prime10463.1 rank5Prime10463.2 hg hp he
    (cover 10463 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3539 := confined_row_choices 3539 2520 4 7 xs rank5Prime3539.1 rank5Prime3539.2 hg hp he
    (cover 3539 4 7 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3847 := confined_row_choices 3847 2520 4 6 xs rank5Prime3847.1 rank5Prime3847.2 hg hp he
    (cover 3847 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row11489 := confined_row_choices 11489 6 2 2 xs rank5Prime11489.1 rank5Prime11489.2 hg hp he
    (cover 11489 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row14843 := confined_row_choices 14843 2 1 2 xs rank5Prime14843.1 rank5Prime14843.2 hg hp he
    (cover 14843 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row17317 := confined_row_choices 17317 2 1 2 xs rank5Prime17317.1 rank5Prime17317.2 hg hp he
    (cover 17317 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9277 := confined_row_choices 9277 6 2 2 xs rank5Prime9277.1 rank5Prime9277.2 hg hp he
    (cover 9277 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3181 := confined_row_choices 3181 27720 4 8 xs rank5Prime3181.1 rank5Prime3181.2 hg hp he
    (cover 3181 4 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4241 := confined_row_choices 4241 840 3 6 xs rank5Prime4241.1 rank5Prime4241.2 hg hp he
    (cover 4241 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row16699 := confined_row_choices 16699 2 1 2 xs rank5Prime16699.1 rank5Prime16699.2 hg hp he
    (cover 16699 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row12491 := confined_row_choices 12491 2 1 2 xs rank5Prime12491.1 rank5Prime12491.2 hg hp he
    (cover 12491 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row22481 := confined_row_choices 22481 1 1 1 xs rank5Prime22481.1 rank5Prime22481.2 hg hp he
    (cover 22481 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row24979 := confined_row_choices 24979 1 1 1 xs rank5Prime24979.1 rank5Prime24979.2 hg hp he
    (cover 24979 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row27479 := confined_row_choices 27479 1 1 1 xs rank5Prime27479.1 rank5Prime27479.2 hg hp he
    (cover 27479 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4639 := confined_row_choices 4639 420 3 5 xs rank5Prime4639.1 rank5Prime4639.2 hg hp he
    (cover 4639 3 5 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row11657 := confined_row_choices 11657 6 2 2 xs rank5Prime11657.1 rank5Prime11657.2 hg hp he
    (cover 11657 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6037 := confined_row_choices 6037 60 3 4 xs rank5Prime6037.1 rank5Prime6037.2 hg hp he
    (cover 6037 3 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3517 := confined_row_choices 3517 2520 4 7 xs rank5Prime3517.1 rank5Prime3517.2 hg hp he
    (cover 3517 4 7 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row15349 := confined_row_choices 15349 2 1 2 xs rank5Prime15349.1 rank5Prime15349.2 hg hp he
    (cover 15349 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4157 := confined_row_choices 4157 840 3 6 xs rank5Prime4157.1 rank5Prime4157.2 hg hp he
    (cover 4157 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3581 := confined_row_choices 3581 2520 4 7 xs rank5Prime3581.1 rank5Prime3581.2 hg hp he
    (cover 3581 4 7 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3023 := confined_row_choices 3023 27720 4 9 xs rank5Prime3023.1 rank5Prime3023.2 hg hp he
    (cover 3023 4 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8431 := confined_row_choices 8431 12 2 3 xs rank5Prime8431.1 rank5Prime8431.2 hg hp he
    (cover 8431 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6917 := confined_row_choices 6917 60 2 4 xs rank5Prime6917.1 rank5Prime6917.2 hg hp he
    (cover 6917 2 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row25939 := confined_row_choices 25939 1 1 1 xs rank5Prime25939.1 rank5Prime25939.2 hg hp he
    (cover 25939 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row13619 := confined_row_choices 13619 2 1 2 xs rank5Prime13619.1 rank5Prime13619.2 hg hp he
    (cover 13619 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9511 := confined_row_choices 9511 6 2 2 xs rank5Prime9511.1 rank5Prime9511.2 hg hp he
    (cover 9511 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4447 := confined_row_choices 4447 840 3 6 xs rank5Prime4447.1 rank5Prime4447.2 hg hp he
    (cover 4447 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row13009 := confined_row_choices 13009 2 1 2 xs rank5Prime13009.1 rank5Prime13009.2 hg hp he
    (cover 13009 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3643 := confined_row_choices 3643 2520 4 7 xs rank5Prime3643.1 rank5Prime3643.2 hg hp he
    (cover 3643 4 7 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row23417 := confined_row_choices 23417 1 1 1 xs rank5Prime23417.1 rank5Prime23417.2 hg hp he
    (cover 23417 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row26021 := confined_row_choices 26021 1 1 1 xs rank5Prime26021.1 rank5Prime26021.2 hg hp he
    (cover 26021 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4391 := confined_row_choices 4391 840 3 6 xs rank5Prime4391.1 rank5Prime4391.2 hg hp he
    (cover 4391 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row12143 := confined_row_choices 12143 6 1 3 xs rank5Prime12143.1 rank5Prime12143.2 hg hp he
    (cover 12143 1 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8573 := confined_row_choices 8573 12 2 3 xs rank5Prime8573.1 rank5Prime8573.2 hg hp he
    (cover 8573 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4177 := confined_row_choices 4177 840 3 6 xs rank5Prime4177.1 rank5Prime4177.2 hg hp he
    (cover 4177 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row29017 := confined_row_choices 29017 1 1 1 xs rank5Prime29017.1 rank5Prime29017.2 hg hp he
    (cover 29017 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row17807 := confined_row_choices 17807 2 1 2 xs rank5Prime17807.1 rank5Prime17807.2 hg hp he
    (cover 17807 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3089 := confined_row_choices 3089 27720 4 8 xs rank5Prime3089.1 rank5Prime3089.2 hg hp he
    (cover 3089 4 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row13043 := confined_row_choices 13043 2 1 2 xs rank5Prime13043.1 rank5Prime13043.2 hg hp he
    (cover 13043 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row14389 := confined_row_choices 14389 2 1 2 xs rank5Prime14389.1 rank5Prime14389.2 hg hp he
    (cover 14389 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row20147 := confined_row_choices 20147 1 1 1 xs rank5Prime20147.1 rank5Prime20147.2 hg hp he
    (cover 20147 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row25903 := confined_row_choices 25903 1 1 1 xs rank5Prime25903.1 rank5Prime25903.2 hg hp he
    (cover 25903 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6907 := confined_row_choices 6907 60 2 4 xs rank5Prime6907.1 rank5Prime6907.2 hg hp he
    (cover 6907 2 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row5441 := confined_row_choices 5441 60 3 4 xs rank5Prime5441.1 rank5Prime5441.2 hg hp he
    (cover 5441 3 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4643 := confined_row_choices 4643 420 3 5 xs rank5Prime4643.1 rank5Prime4643.2 hg hp he
    (cover 4643 3 5 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row29021 := confined_row_choices 29021 1 1 1 xs rank5Prime29021.1 rank5Prime29021.2 hg hp he
    (cover 29021 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6911 := confined_row_choices 6911 60 2 4 xs rank5Prime6911.1 rank5Prime6911.2 hg hp he
    (cover 6911 2 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row15551 := confined_row_choices 15551 2 1 2 xs rank5Prime15551.1 rank5Prime15551.2 hg hp he
    (cover 15551 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6701 := confined_row_choices 6701 60 2 4 xs rank5Prime6701.1 rank5Prime6701.2 hg hp he
    (cover 6701 2 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row26801 := confined_row_choices 26801 1 1 1 xs rank5Prime26801.1 rank5Prime26801.2 hg hp he
    (cover 26801 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row18131 := confined_row_choices 18131 2 1 2 xs rank5Prime18131.1 rank5Prime18131.2 hg hp he
    (cover 18131 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row27197 := confined_row_choices 27197 1 1 1 xs rank5Prime27197.1 rank5Prime27197.2 hg hp he
    (cover 27197 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2557 := confined_row_choices 2557 360360 5 10 xs rank5Prime2557.1 rank5Prime2557.2 hg hp he
    (cover 2557 5 10 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row34297 := confined_row_choices 34297 1 1 1 xs rank5Prime34297.1 rank5Prime34297.2 hg hp he
    (cover 34297 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4211 := confined_row_choices 4211 840 3 6 xs rank5Prime4211.1 rank5Prime4211.2 hg hp he
    (cover 4211 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row18947 := confined_row_choices 18947 1 1 1 xs rank5Prime18947.1 rank5Prime18947.2 hg hp he
    (cover 18947 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8443 := confined_row_choices 8443 12 2 3 xs rank5Prime8443.1 rank5Prime8443.2 hg hp he
    (cover 8443 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4523 := confined_row_choices 4523 840 3 6 xs rank5Prime4523.1 rank5Prime4523.2 hg hp he
    (cover 4523 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8311 := confined_row_choices 8311 12 2 3 xs rank5Prime8311.1 rank5Prime8311.2 hg hp he
    (cover 8311 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8839 := confined_row_choices 8839 12 2 3 xs rank5Prime8839.1 rank5Prime8839.2 hg hp he
    (cover 8839 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row13711 := confined_row_choices 13711 2 1 2 xs rank5Prime13711.1 rank5Prime13711.2 hg hp he
    (cover 13711 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row16937 := confined_row_choices 16937 2 1 2 xs rank5Prime16937.1 rank5Prime16937.2 hg hp he
    (cover 16937 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3943 := confined_row_choices 3943 2520 4 6 xs rank5Prime3943.1 rank5Prime3943.2 hg hp he
    (cover 3943 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row16189 := confined_row_choices 16189 2 1 2 xs rank5Prime16189.1 rank5Prime16189.2 hg hp he
    (cover 16189 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row12967 := confined_row_choices 12967 2 1 2 xs rank5Prime12967.1 rank5Prime12967.2 hg hp he
    (cover 12967 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row12277 := confined_row_choices 12277 2 1 2 xs rank5Prime12277.1 rank5Prime12277.2 hg hp he
    (cover 12277 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row23197 := confined_row_choices 23197 1 1 1 xs rank5Prime23197.1 rank5Prime23197.2 hg hp he
    (cover 23197 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row5987 := confined_row_choices 5987 60 3 4 xs rank5Prime5987.1 rank5Prime5987.2 hg hp he
    (cover 5987 3 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9311 := confined_row_choices 9311 6 2 2 xs rank5Prime9311.1 rank5Prime9311.2 hg hp he
    (cover 9311 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9029 := confined_row_choices 9029 12 2 3 xs rank5Prime9029.1 rank5Prime9029.2 hg hp he
    (cover 9029 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row20507 := confined_row_choices 20507 1 1 1 xs rank5Prime20507.1 rank5Prime20507.2 hg hp he
    (cover 20507 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3917 := confined_row_choices 3917 2520 4 6 xs rank5Prime3917.1 rank5Prime3917.2 hg hp he
    (cover 3917 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row34819 := confined_row_choices 34819 1 1 1 xs rank5Prime34819.1 rank5Prime34819.2 hg hp he
    (cover 34819 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row28591 := confined_row_choices 28591 1 1 1 xs rank5Prime28591.1 rank5Prime28591.2 hg hp he
    (cover 28591 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row18229 := confined_row_choices 18229 2 1 2 xs rank5Prime18229.1 rank5Prime18229.2 hg hp he
    (cover 18229 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row26699 := confined_row_choices 26699 1 1 1 xs rank5Prime26699.1 rank5Prime26699.2 hg hp he
    (cover 26699 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have omit26699 : 26699 ∉ xs := by
    intro hv
    apply forbidden_request_enum 26699 1 [1] (List.range' 1 1) (by decide +kernel) ck26699_1 _ row26699.1 row26699.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 26699 1 (by decide)).2 hv
  have pin26698 : 26698 ∈ xs := by
    by_cases hn : 26698 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 26698 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit26699
  have omit12967 : 12967 ∉ xs := by
    intro hv
    apply forbidden_request_enum 12967 2 [1] (List.range' 1 2) (by decide +kernel) ck12967_1 _ row12967.1 row12967.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 12967 1 (by decide)).2 hv
  have pin12968 : 12968 ∈ xs := by
    by_cases hn : 12968 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 12967 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit12967 hn
  have omit12356 : 12356 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3089 27720 [4] (List.range' 4 8) (by decide +kernel) ck3089_4 _ row3089.1 row3089.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3089 4 (by decide)).2 hv
  have pin12357 : 12357 ∈ xs := by
    by_cases hn : 12357 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 12356 hg ⟨l,hlm,by have : l ≠ 12356 := fun e => omit12356 (e ▸ hlm); omega⟩ ⟨r,hrm,by omega⟩ omit12356 hn
  have omit26086 : 26086 ∉ xs := by
    intro hv
    apply forbidden_request_enum 13043 2 [2] (List.range' 1 2) (by decide +kernel) ck13043_2 _ row13043.1 row13043.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 13043 2 (by decide)).2 hv
  have pin26087 : 26087 ∈ xs := by
    by_cases hn : 26087 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 26086 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit26086 hn
  have omit12491 : 12491 ∉ xs := by
    intro hv
    apply forbidden_request_enum 12491 2 [1] (List.range' 1 2) (by decide +kernel) ck12491_1 _ row12491.1 row12491.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 12491 1 (by decide)).2 hv
  have pin12490 : 12490 ∈ xs := by
    by_cases hn : 12490 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 12490 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit12491
  have omit22481 : 22481 ∉ xs := by
    intro hv
    apply forbidden_request_enum 22481 1 [1] (List.range' 1 1) (by decide +kernel) ck22481_1 _ row22481.1 row22481.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 22481 1 (by decide)).2 hv
  have pin22482 : 22482 ∈ xs := by
    by_cases hn : 22482 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 22481 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit22481 hn
  have omit24979 : 24979 ∉ xs := by
    intro hv
    apply forbidden_request_enum 24979 1 [1] (List.range' 1 1) (by decide +kernel) ck24979_1 _ row24979.1 row24979.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 24979 1 (by decide)).2 hv
  have pin24980 : 24980 ∈ xs := by
    by_cases hn : 24980 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 24979 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit24979 hn
  have omit27479 : 27479 ∉ xs := by
    intro hv
    apply forbidden_request_enum 27479 1 [1] (List.range' 1 1) (by decide +kernel) ck27479_1 _ row27479.1 row27479.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 27479 1 (by decide)).2 hv
  have pin27478 : 27478 ∈ xs := by
    by_cases hn : 27478 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27478 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit27479
  have omit32473 : 32473 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4639 420 [7] (List.range' 3 5) (by decide +kernel) ck4639_7 _ row4639.1 row4639.2
    intro k hk _
    have e : k = 7 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4639 7 (by decide)).2 hv
  have pin32474 : 32474 ∈ xs := by
    by_cases hn : 32474 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 32473 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit32473 hn
  have omit34971 : 34971 ∉ xs := by
    intro hv
    apply forbidden_request_enum 11657 6 [3] (List.range' 2 2) (by decide +kernel) ck11657_3 _ row11657.1 row11657.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 11657 3 (by decide)).2 hv
  have pin34972 : 34972 ∈ xs := by
    by_cases hn : 34972 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34971 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit34971 hn
  have omit36222 : 36222 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6037 60 [6] (List.range' 3 4) (by decide +kernel) ck6037_6 _ row6037.1 row6037.2
    intro k hk _
    have e : k = 6 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 6037 6 (by decide)).2 hv
  have pin36221 : 36221 ∈ xs := by
    by_cases hn : 36221 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 36221 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit36222
  have omit13009 : 13009 ∉ xs := by
    intro hv
    apply forbidden_request_enum 13009 2 [1] (List.range' 1 2) (by decide +kernel) ck13009_1 _ row13009.1 row13009.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 13009 1 (by decide)).2 hv
  have pin13010 : 13010 ∈ xs := by
    by_cases hn : 13010 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 13009 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit13009 hn
  have omit18215 : 18215 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3643 2520 [5] (List.range' 4 7) (by decide +kernel) ck3643_5 _ row3643.1 row3643.2
    intro k hk _
    have e : k = 5 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3643 5 (by decide)).2 hv
  have pin18214 : 18214 ∈ xs := by
    by_cases hn : 18214 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 18214 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit18215
  have omit23417 : 23417 ∉ xs := by
    intro hv
    apply forbidden_request_enum 23417 1 [1] (List.range' 1 1) (by decide +kernel) ck23417_1 _ row23417.1 row23417.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 23417 1 (by decide)).2 hv
  have pin23418 : 23418 ∈ xs := by
    by_cases hn : 23418 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 23417 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit23417 hn
  have omit26021 : 26021 ∉ xs := by
    intro hv
    apply forbidden_request_enum 26021 1 [1] (List.range' 1 1) (by decide +kernel) ck26021_1 _ row26021.1 row26021.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 26021 1 (by decide)).2 hv
  have pin26020 : 26020 ∈ xs := by
    by_cases hn : 26020 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 26020 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit26021
  have omit35128 : 35128 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4391 840 [8] (List.range' 3 6) (by decide +kernel) ck4391_8 _ row4391.1 row4391.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4391 8 (by decide)).2 hv
  have pin35127 : 35127 ∈ xs := by
    by_cases hn : 35127 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 35127 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit35128
  have omit36429 : 36429 ∉ xs := by
    intro hv
    apply forbidden_request_enum 12143 6 [3] (List.range' 1 3) (by decide +kernel) ck12143_3 _ row12143.1 row12143.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 12143 3 (by decide)).2 hv
  have pin36428 : 36428 ∈ xs := by
    by_cases hn : 36428 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 36428 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by have : r ≠ 36429 := fun e => omit36429 (e ▸ hrm); omega⟩ hn omit36429
  have omit14411 : 14411 ∉ xs := by
    intro hv
    apply forbidden_request_enum 14411 2 [1] (List.range' 1 2) (by decide +kernel) ck14411_1 _ row14411.1 row14411.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 14411 1 (by decide)).2 hv
  have pin14412 : 14412 ∈ xs := by
    by_cases hn : 14412 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 14411 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit14411 hn
  have omit18014 : 18014 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9007 12 [2] (List.range' 2 3) (by decide +kernel) ck9007_2 _ row9007.1 row9007.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9007 2 (by decide)).2 hv
  have pin18015 : 18015 ∈ xs := by
    by_cases hn : 18015 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 18014 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit18014 hn
  have omit21617 : 21617 ∉ xs := by
    intro hv
    apply forbidden_request_enum 21617 1 [1] (List.range' 1 1) (by decide +kernel) ck21617_1 _ row21617.1 row21617.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 21617 1 (by decide)).2 hv
  have pin21618 : 21618 ∈ xs := by
    by_cases hn : 21618 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 21617 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit21617 hn
  have omit26421 : 26421 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8807 12 [3] (List.range' 2 3) (by decide +kernel) ck8807_3 _ row8807.1 row8807.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8807 3 (by decide)).2 hv
  have pin26422 : 26422 ∈ xs := by
    by_cases hn : 26422 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 26421 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit26421 hn
  have omit27622 : 27622 ∉ xs := by
    intro hv
    apply forbidden_request_enum 1973 12252240 [14] (List.range' 7 12) (by decide +kernel) ck1973_14 _ row1973.1 row1973.2
    intro k hk _
    have e : k = 14 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 1973 14 (by decide)).2 hv
  have pin27623 : 27623 ∈ xs := by
    by_cases hn : 27623 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27622 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit27622 hn
  have omit33629 : 33629 ∉ xs := by
    intro hv
    apply forbidden_request_enum 33629 1 [1] (List.range' 1 1) (by decide +kernel) ck33629_1 _ row33629.1 row33629.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 33629 1 (by decide)).2 hv
  have pin33628 : 33628 ∈ xs := by
    by_cases hn : 33628 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33628 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit33629
  have omit36029 : 36029 ∉ xs := by
    intro hv
    apply forbidden_request_enum 5147 420 [7] (List.range' 3 5) (by decide +kernel) ck5147_7 _ row5147.1 row5147.2
    intro k hk _
    have e : k = 7 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 5147 7 (by decide)).2 hv
  have pin36030 : 36030 ∈ xs := by
    by_cases hn : 36030 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 36029 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit36029 hn
  have omit16862 : 16862 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8431 12 [2] (List.range' 2 3) (by decide +kernel) ck8431_2 _ row8431.1 row8431.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8431 2 (by decide)).2 hv
  have pin16861 : 16861 ∈ xs := by
    by_cases hn : 16861 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16861 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit16862
  have omit20751 : 20751 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6917 60 [3] (List.range' 2 4) (by decide +kernel) ck6917_3 _ row6917.1 row6917.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 6917 3 (by decide)).2 hv
  have pin20752 : 20752 ∈ xs := by
    by_cases hn : 20752 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20751 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit20751 hn
  have omit25939 : 25939 ∉ xs := by
    intro hv
    apply forbidden_request_enum 25939 1 [1] (List.range' 1 1) (by decide +kernel) ck25939_1 _ row25939.1 row25939.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 25939 1 (by decide)).2 hv
  have pin25940 : 25940 ∈ xs := by
    by_cases hn : 25940 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 25939 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit25939 hn
  have omit27238 : 27238 ∉ xs := by
    intro hv
    apply forbidden_request_enum 13619 2 [2] (List.range' 1 2) (by decide +kernel) ck13619_2 _ row13619.1 row13619.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 13619 2 (by decide)).2 hv
  have pin27237 : 27237 ∈ xs := by
    by_cases hn : 27237 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27237 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit27238
  have omit28533 : 28533 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9511 6 [3] (List.range' 2 2) (by decide +kernel) ck9511_3 _ row9511.1 row9511.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9511 3 (by decide)).2 hv
  have pin28534 : 28534 ∈ xs := by
    by_cases hn : 28534 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28533 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28533 hn
  have omit31129 : 31129 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4447 840 [7] (List.range' 3 6) (by decide +kernel) ck4447_7 _ row4447.1 row4447.2
    intro k hk _
    have e : k = 7 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4447 7 (by decide)).2 hv
  have pin31128 : 31128 ∈ xs := by
    by_cases hn : 31128 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31128 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit31129
  have omit12633 : 12633 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4211 840 [3] (List.range' 3 6) (by decide +kernel) ck4211_3 _ row4211.1 row4211.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4211 3 (by decide)).2 hv
  have pin12632 : 12632 ∈ xs := by
    by_cases hn : 12632 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 12632 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit12633
  have omit18947 : 18947 ∉ xs := by
    intro hv
    apply forbidden_request_enum 18947 1 [1] (List.range' 1 1) (by decide +kernel) ck18947_1 _ row18947.1 row18947.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 18947 1 (by decide)).2 hv
  have pin18948 : 18948 ∈ xs := by
    by_cases hn : 18948 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 18947 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit18947 hn
  have omit14389 : 14389 ∉ xs := by
    intro hv
    apply forbidden_request_enum 14389 2 [1] (List.range' 1 2) (by decide +kernel) ck14389_1 _ row14389.1 row14389.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 14389 1 (by decide)).2 hv
  have pin14390 : 14390 ∈ xs := by
    by_cases hn : 14390 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 14389 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit14389 hn
  have omit20147 : 20147 ∉ xs := by
    intro hv
    apply forbidden_request_enum 20147 1 [1] (List.range' 1 1) (by decide +kernel) ck20147_1 _ row20147.1 row20147.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 20147 1 (by decide)).2 hv
  have pin20146 : 20146 ∈ xs := by
    by_cases hn : 20146 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20146 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit20147
  have omit25903 : 25903 ∉ xs := by
    intro hv
    apply forbidden_request_enum 25903 1 [1] (List.range' 1 1) (by decide +kernel) ck25903_1 _ row25903.1 row25903.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 25903 1 (by decide)).2 hv
  have pin25902 : 25902 ∈ xs := by
    by_cases hn : 25902 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 25902 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit25903
  have omit34535 : 34535 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6907 60 [5] (List.range' 2 4) (by decide +kernel) ck6907_5 _ row6907.1 row6907.2
    intro k hk _
    have e : k = 5 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 6907 5 (by decide)).2 hv
  have pin34536 : 34536 ∈ xs := by
    by_cases hn : 34536 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34535 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit34535 hn
  have omit17146 : 17146 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8573 12 [2] (List.range' 2 3) (by decide +kernel) ck8573_2 _ row8573.1 row8573.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8573 2 (by decide)).2 hv
  have pin17147 : 17147 ∈ xs := by
    by_cases hn : 17147 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 17146 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit17146 hn
  have omit23741 : 23741 ∉ xs := by
    intro hv
    apply forbidden_request_enum 23741 1 [1] (List.range' 1 1) (by decide +kernel) ck23741_1 _ row23741.1 row23741.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 23741 1 (by decide)).2 hv
  have pin23742 : 23742 ∈ xs := by
    by_cases hn : 23742 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 23741 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit23741 hn
  have omit25062 : 25062 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4177 840 [6] (List.range' 3 6) (by decide +kernel) ck4177_6 _ row4177.1 row4177.2
    intro k hk _
    have e : k = 6 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4177 6 (by decide)).2 hv
  have pin25061 : 25061 ∈ xs := by
    by_cases hn : 25061 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 25061 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit25062
  have omit29017 : 29017 ∉ xs := by
    intro hv
    apply forbidden_request_enum 29017 1 [1] (List.range' 1 1) (by decide +kernel) ck29017_1 _ row29017.1 row29017.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 29017 1 (by decide)).2 hv
  have pin29018 : 29018 ∈ xs := by
    by_cases hn : 29018 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 29017 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit29017 hn
  have omit35614 : 35614 ∉ xs := by
    intro hv
    apply forbidden_request_enum 17807 2 [2] (List.range' 1 2) (by decide +kernel) ck17807_2 _ row17807.1 row17807.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 17807 2 (by decide)).2 hv
  have pin35613 : 35613 ∈ xs := by
    by_cases hn : 35613 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 35613 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit35614
  have omit21764 : 21764 ∉ xs := by
    intro hv
    apply forbidden_request_enum 5441 60 [4] (List.range' 3 4) (by decide +kernel) ck5441_4 _ row5441.1 row5441.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 5441 4 (by decide)).2 hv
  have pin21765 : 21765 ∈ xs := by
    by_cases hn : 21765 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 21764 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit21764 hn
  have omit23215 : 23215 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4643 420 [5] (List.range' 3 5) (by decide +kernel) ck4643_5 _ row4643.1 row4643.2
    intro k hk _
    have e : k = 5 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4643 5 (by decide)).2 hv
  have pin23216 : 23216 ∈ xs := by
    by_cases hn : 23216 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 23215 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit23215 hn
  have omit29021 : 29021 ∉ xs := by
    intro hv
    apply forbidden_request_enum 29021 1 [1] (List.range' 1 1) (by decide +kernel) ck29021_1 _ row29021.1 row29021.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 29021 1 (by decide)).2 hv
  have pin29020 : 29020 ∈ xs := by
    by_cases hn : 29020 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 29020 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit29021
  have omit25329 : 25329 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8443 12 [3] (List.range' 2 3) (by decide +kernel) ck8443_3 _ row8443.1 row8443.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8443 3 (by decide)).2 hv
  have pin25328 : 25328 ∈ xs := by
    by_cases hn : 25328 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 25328 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit25329
  have omit31661 : 31661 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4523 840 [7] (List.range' 3 6) (by decide +kernel) ck4523_7 _ row4523.1 row4523.2
    intro k hk _
    have e : k = 7 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4523 7 (by decide)).2 hv
  have pin31660 : 31660 ∈ xs := by
    by_cases hn : 31660 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31660 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit31661
  have omit33244 : 33244 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8311 12 [4] (List.range' 2 3) (by decide +kernel) ck8311_4 _ row8311.1 row8311.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8311 4 (by decide)).2 hv
  have pin33243 : 33243 ∈ xs := by
    by_cases hn : 33243 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33243 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit33244
  have omit18622 : 18622 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9311 6 [2] (List.range' 2 2) (by decide +kernel) ck9311_2 _ row9311.1 row9311.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9311 2 (by decide)).2 hv
  have pin18623 : 18623 ∈ xs := by
    by_cases hn : 18623 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 18622 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit18622 hn
  have omit27087 : 27087 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9029 12 [3] (List.range' 2 3) (by decide +kernel) ck9029_3 _ row9029.1 row9029.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9029 3 (by decide)).2 hv
  have pin27088 : 27088 ∈ xs := by
    by_cases hn : 27088 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27087 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit27087 hn
  have omit28591 : 28591 ∉ xs := by
    intro hv
    apply forbidden_request_enum 28591 1 [1] (List.range' 1 1) (by decide +kernel) ck28591_1 _ row28591.1 row28591.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 28591 1 (by decide)).2 hv
  have pin28592 : 28592 ∈ xs := by
    by_cases hn : 28592 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28591 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28591 hn
  have omit16977 : 16977 ∉ xs := by
    intro hv
    apply forbidden_request_enum 5659 60 [3] (List.range' 3 4) (by decide +kernel) ck5659_3 _ row5659.1 row5659.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 5659 3 (by decide)).2 hv
  have pin16976 : 16976 ∈ xs := by
    by_cases hn : 16976 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16976 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit16977
  have omit20158 : 20158 ∉ xs := by
    intro hv
    apply forbidden_request_enum 10079 6 [2] (List.range' 2 2) (by decide +kernel) ck10079_2 _ row10079.1 row10079.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 10079 2 (by decide)).2 hv
  have pin20159 : 20159 ∈ xs := by
    by_cases hn : 20159 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20158 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit20158 hn
  have omit24404 : 24404 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6101 60 [4] (List.range' 2 4) (by decide +kernel) ck6101_4 _ row6101.1 row6101.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 6101 4 (by decide)).2 hv
  have pin24403 : 24403 ∈ xs := by
    by_cases hn : 24403 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 24403 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit24404
  have omit25463 : 25463 ∉ xs := by
    intro hv
    apply forbidden_request_enum 25463 1 [1] (List.range' 1 1) (by decide +kernel) ck25463_1 _ row25463.1 row25463.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 25463 1 (by decide)).2 hv
  have pin25464 : 25464 ∈ xs := by
    by_cases hn : 25464 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 25463 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit25463 hn
  have omit26526 : 26526 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4421 840 [6] (List.range' 3 6) (by decide +kernel) ck4421_6 _ row4421.1 row4421.2
    intro k hk _
    have e : k = 6 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4421 6 (by decide)).2 hv
  have pin26525 : 26525 ∈ xs := by
    by_cases hn : 26525 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 26525 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit26526
  have omit28646 : 28646 ∉ xs := by
    intro hv
    apply forbidden_request_enum 14323 2 [2] (List.range' 1 2) (by decide +kernel) ck14323_2 _ row14323.1 row14323.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 14323 2 (by decide)).2 hv
  have pin28647 : 28647 ∈ xs := by
    by_cases hn : 28647 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28646 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28646 hn
  have omit31829 : 31829 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4547 840 [7] (List.range' 3 6) (by decide +kernel) ck4547_7 _ row4547.1 row4547.2
    intro k hk _
    have e : k = 7 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4547 7 (by decide)).2 hv
  have pin31830 : 31830 ∈ xs := by
    by_cases hn : 31830 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31829 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit31829 hn
  have omit32892 : 32892 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2741 360360 [12] (List.range' 5 9) (by decide +kernel) ck2741_12 _ row2741.1 row2741.2
    intro k hk _
    have e : k = 12 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2741 12 (by decide)).2 hv
  have pin32891 : 32891 ∈ xs := by
    by_cases hn : 32891 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 32891 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit32892
  have omit36073 : 36073 ∉ xs := by
    intro hv
    apply forbidden_request_enum 36073 1 [1] (List.range' 1 1) (by decide +kernel) ck36073_1 _ row36073.1 row36073.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 36073 1 (by decide)).2 hv
  have pin36074 : 36074 ∈ xs := by
    by_cases hn : 36074 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 36073 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit36073 hn
  have omit15668 : 15668 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3917 2520 [4] (List.range' 4 6) (by decide +kernel) ck3917_4 _ row3917.1 row3917.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3917 4 (by decide)).2 hv
  have pin15669 : 15669 ∈ xs := by
    by_cases hn : 15669 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 15668 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit15668 hn
  have omit34819 : 34819 ∉ xs := by
    intro hv
    apply forbidden_request_enum 34819 1 [1] (List.range' 1 1) (by decide +kernel) ck34819_1 _ row34819.1 row34819.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 34819 1 (by decide)).2 hv
  have pin34820 : 34820 ∈ xs := by
    by_cases hn : 34820 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34819 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit34819 hn
  have omit17678 : 17678 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8839 12 [2] (List.range' 2 3) (by decide +kernel) ck8839_2 _ row8839.1 row8839.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8839 2 (by decide)).2 hv
  have pin17677 : 17677 ∈ xs := by
    by_cases hn : 17677 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 17677 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit17678
  have omit16529 : 16529 ∉ xs := by
    intro hv
    apply forbidden_request_enum 16529 2 [1] (List.range' 1 2) (by decide +kernel) ck16529_1 _ row16529.1 row16529.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 16529 1 (by decide)).2 hv
  have pin16528 : 16528 ∈ xs := by
    by_cases hn : 16528 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16528 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit16529
  have omit17562 : 17562 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2927 27720 [6] (List.range' 5 8) (by decide +kernel) ck2927_6 _ row2927.1 row2927.2
    intro k hk _
    have e : k = 6 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2927 6 (by decide)).2 hv
  have pin17561 : 17561 ∈ xs := by
    by_cases hn : 17561 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 17561 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit17562
  have omit18593 : 18593 ∉ xs := by
    intro hv
    apply forbidden_request_enum 18593 1 [1] (List.range' 1 1) (by decide +kernel) ck18593_1 _ row18593.1 row18593.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 18593 1 (by decide)).2 hv
  have pin18594 : 18594 ∈ xs := by
    by_cases hn : 18594 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 18593 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit18593 hn
  have omit19626 : 19626 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3271 27720 [6] (List.range' 4 8) (by decide +kernel) ck3271_6 _ row3271.1 row3271.2
    intro k hk _
    have e : k = 6 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3271 6 (by decide)).2 hv
  have pin19627 : 19627 ∈ xs := by
    by_cases hn : 19627 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 19626 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit19626 hn
  have omit21694 : 21694 ∉ xs := by
    intro hv
    apply forbidden_request_enum 10847 6 [2] (List.range' 2 2) (by decide +kernel) ck10847_2 _ row10847.1 row10847.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 10847 2 (by decide)).2 hv
  have pin21693 : 21693 ∈ xs := by
    by_cases hn : 21693 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 21693 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit21694
  have omit24793 : 24793 ∉ xs := by
    intro hv
    apply forbidden_request_enum 24793 1 [1] (List.range' 1 1) (by decide +kernel) ck24793_1 _ row24793.1 row24793.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 24793 1 (by decide)).2 hv
  have pin24792 : 24792 ∈ xs := by
    by_cases hn : 24792 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 24792 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit24793
  have omit27890 : 27890 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2789 360360 [10] (List.range' 5 9) (by decide +kernel) ck2789_10 _ row2789.1 row2789.2
    intro k hk _
    have e : k = 10 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2789 10 (by decide)).2 hv
  have pin27891 : 27891 ∈ xs := by
    by_cases hn : 27891 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27890 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit27890 hn
  have omit32024 : 32024 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4003 2520 [8] (List.range' 4 6) (by decide +kernel) ck4003_8 _ row4003.1 row4003.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4003 8 (by decide)).2 hv
  have pin32023 : 32023 ∈ xs := by
    by_cases hn : 32023 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 32023 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit32024
  have omit33057 : 33057 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3673 2520 [9] (List.range' 4 6) (by decide +kernel) ck3673_9 _ row3673.1 row3673.2
    intro k hk _
    have e : k = 9 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3673 9 (by decide)).2 hv
  have pin33056 : 33056 ∈ xs := by
    by_cases hn : 33056 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33056 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit33057
  have omit34088 : 34088 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4261 840 [8] (List.range' 3 6) (by decide +kernel) ck4261_8 _ row4261.1 row4261.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4261 8 (by decide)).2 hv
  have pin34089 : 34089 ∈ xs := by
    by_cases hn : 34089 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34088 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit34088 hn
  have omit36154 : 36154 ∉ xs := by
    intro hv
    apply forbidden_request_enum 18077 2 [2] (List.range' 1 2) (by decide +kernel) ck18077_2 _ row18077.1 row18077.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 18077 2 (by decide)).2 hv
  have pin36155 : 36155 ∈ xs := by
    by_cases hn : 36155 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 36154 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit36154 hn
  have omit14068 : 14068 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3517 2520 [4] (List.range' 4 7) (by decide +kernel) ck3517_4 _ row3517.1 row3517.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3517 4 (by decide)).2 hv
  have pin14069 : 14069 ∈ xs := by
    by_cases hn : 14069 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 14068 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit14068 hn
  have omit15349 : 15349 ∉ xs := by
    intro hv
    apply forbidden_request_enum 15349 2 [1] (List.range' 1 2) (by decide +kernel) ck15349_1 _ row15349.1 row15349.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 15349 1 (by decide)).2 hv
  have pin15348 : 15348 ∈ xs := by
    by_cases hn : 15348 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 15348 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit15349
  have omit16628 : 16628 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4157 840 [4] (List.range' 3 6) (by decide +kernel) ck4157_4 _ row4157.1 row4157.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4157 4 (by decide)).2 hv
  have pin16627 : 16627 ∈ xs := by
    by_cases hn : 16627 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16627 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit16628
  have omit17905 : 17905 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3581 2520 [5] (List.range' 4 7) (by decide +kernel) ck3581_5 _ row3581.1 row3581.2
    intro k hk _
    have e : k = 5 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3581 5 (by decide)).2 hv
  have pin17906 : 17906 ∈ xs := by
    by_cases hn : 17906 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 17905 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit17905 hn
  have omit33253 : 33253 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3023 27720 [11] (List.range' 4 9) (by decide +kernel) ck3023_11 _ row3023.1 row3023.2
    intro k hk _
    have e : k = 11 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3023 11 (by decide)).2 hv
  have pin33254 : 33254 ∈ xs := by
    by_cases hn : 33254 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33253 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit33253 hn
  have omit20733 : 20733 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6911 60 [3] (List.range' 2 4) (by decide +kernel) ck6911_3 _ row6911.1 row6911.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 6911 3 (by decide)).2 hv
  have pin20734 : 20734 ∈ xs := by
    by_cases hn : 20734 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20733 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit20733 hn
  have omit31102 : 31102 ∉ xs := by
    intro hv
    apply forbidden_request_enum 15551 2 [2] (List.range' 1 2) (by decide +kernel) ck15551_2 _ row15551.1 row15551.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 15551 2 (by decide)).2 hv
  have pin31101 : 31101 ∈ xs := by
    by_cases hn : 31101 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31101 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit31102
  have omit14713 : 14713 ∉ xs := by
    intro hv
    apply forbidden_request_enum 14713 2 [1] (List.range' 1 2) (by decide +kernel) ck14713_1 _ row14713.1 row14713.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 14713 1 (by decide)).2 hv
  have pin14714 : 14714 ∈ xs := by
    by_cases hn : 14714 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 14713 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit14713 hn
  have omit21019 : 21019 ∉ xs := by
    intro hv
    apply forbidden_request_enum 21019 1 [1] (List.range' 1 1) (by decide +kernel) ck21019_1 _ row21019.1 row21019.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 21019 1 (by decide)).2 hv
  have pin21020 : 21020 ∈ xs := by
    by_cases hn : 21020 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 21019 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit21019 hn
  have omit22070 : 22070 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2207 720720 [10] (List.range' 6 11) (by decide +kernel) ck2207_10 _ row2207.1 row2207.2
    intro k hk _
    have e : k = 10 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2207 10 (by decide)).2 hv
  have pin22071 : 22071 ∈ xs := by
    by_cases hn : 22071 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 22070 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit22070 hn
  have omit24172 : 24172 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6043 60 [4] (List.range' 3 4) (by decide +kernel) ck6043_4 _ row6043.1 row6043.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 6043 4 (by decide)).2 hv
  have pin24173 : 24173 ∈ xs := by
    by_cases hn : 24173 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 24172 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit24172 hn
  have omit25223 : 25223 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2293 360360 [11] (List.range' 6 10) (by decide +kernel) ck2293_11 _ row2293.1 row2293.2
    intro k hk _
    have e : k = 11 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2293 11 (by decide)).2 hv
  have pin25224 : 25224 ∈ xs := by
    by_cases hn : 25224 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 25223 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit25223 hn
  have omit27327 : 27327 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9109 12 [3] (List.range' 2 3) (by decide +kernel) ck9109_3 _ row9109.1 row9109.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9109 3 (by decide)).2 hv
  have pin27326 : 27326 ∈ xs := by
    by_cases hn : 27326 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27326 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit27327
  have omit28376 : 28376 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3547 2520 [8] (List.range' 4 7) (by decide +kernel) ck3547_8 _ row3547.1 row3547.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3547 8 (by decide)).2 hv
  have pin28377 : 28377 ∈ xs := by
    by_cases hn : 28377 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28376 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28376 hn
  have omit29429 : 29429 ∉ xs := by
    intro hv
    apply forbidden_request_enum 29429 1 [1] (List.range' 1 1) (by decide +kernel) ck29429_1 _ row29429.1 row29429.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 29429 1 (by decide)).2 hv
  have pin29428 : 29428 ∈ xs := by
    by_cases hn : 29428 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 29428 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit29429
  have omit31531 : 31531 ∉ xs := by
    intro hv
    apply forbidden_request_enum 31531 1 [1] (List.range' 1 1) (by decide +kernel) ck31531_1 _ row31531.1 row31531.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 31531 1 (by decide)).2 hv
  have pin31530 : 31530 ∈ xs := by
    by_cases hn : 31530 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31530 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit31531
  have omit34682 : 34682 ∉ xs := by
    intro hv
    apply forbidden_request_enum 17341 2 [2] (List.range' 1 2) (by decide +kernel) ck17341_2 _ row17341.1 row17341.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 17341 2 (by decide)).2 hv
  have pin34683 : 34683 ∈ xs := by
    by_cases hn : 34683 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34682 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit34682 hn
  have omit13402 : 13402 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6701 60 [2] (List.range' 2 4) (by decide +kernel) ck6701_2 _ row6701.1 row6701.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 6701 2 (by decide)).2 hv
  have pin13401 : 13401 ∈ xs := by
    by_cases hn : 13401 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 13401 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit13402
  have omit26801 : 26801 ∉ xs := by
    intro hv
    apply forbidden_request_enum 26801 1 [1] (List.range' 1 1) (by decide +kernel) ck26801_1 _ row26801.1 row26801.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 26801 1 (by decide)).2 hv
  have pin26802 : 26802 ∈ xs := by
    by_cases hn : 26802 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 26801 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit26801 hn
  have omit27422 : 27422 ∉ xs := by
    intro hv
    apply forbidden_request_enum 13711 2 [2] (List.range' 1 2) (by decide +kernel) ck13711_2 _ row13711.1 row13711.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 13711 2 (by decide)).2 hv
  have pin27421 : 27421 ∈ xs := by
    by_cases hn : 27421 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27421 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit27422
  have omit33874 : 33874 ∉ xs := by
    intro hv
    apply forbidden_request_enum 16937 2 [2] (List.range' 1 2) (by decide +kernel) ck16937_2 _ row16937.1 row16937.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 16937 2 (by decide)).2 hv
  have pin33873 : 33873 ∈ xs := by
    by_cases hn : 33873 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33873 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit33874
  have omit35487 : 35487 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3943 2520 [9] (List.range' 4 6) (by decide +kernel) ck3943_9 _ row3943.1 row3943.2
    intro k hk _
    have e : k = 9 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3943 9 (by decide)).2 hv
  have pin35486 : 35486 ∈ xs := by
    by_cases hn : 35486 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 35486 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit35487
  have omit14747 : 14747 ∉ xs := by
    intro hv
    apply forbidden_request_enum 14747 2 [1] (List.range' 1 2) (by decide +kernel) ck14747_1 _ row14747.1 row14747.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 14747 1 (by decide)).2 hv
  have pin14748 : 14748 ∈ xs := by
    by_cases hn : 14748 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 14747 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit14747 hn
  have omit15976 : 15976 ∉ xs := by
    intro hv
    apply forbidden_request_enum 1997 12252240 [8] (List.range' 7 12) (by decide +kernel) ck1997_8 _ row1997.1 row1997.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 1997 8 (by decide)).2 hv
  have pin15977 : 15977 ∈ xs := by
    by_cases hn : 15977 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 15976 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit15976 hn
  have omit22123 : 22123 ∉ xs := by
    intro hv
    apply forbidden_request_enum 22123 1 [1] (List.range' 1 1) (by decide +kernel) ck22123_1 _ row22123.1 row22123.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 22123 1 (by decide)).2 hv
  have pin22122 : 22122 ∈ xs := by
    by_cases hn : 22122 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 22122 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit22123
  have omit27039 : 27039 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9013 12 [3] (List.range' 2 3) (by decide +kernel) ck9013_3 _ row9013.1 row9013.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9013 3 (by decide)).2 hv
  have pin27038 : 27038 ∈ xs := by
    by_cases hn : 27038 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27038 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit27039
  have omit30724 : 30724 ∉ xs := by
    intro hv
    apply forbidden_request_enum 7681 12 [4] (List.range' 2 3) (by decide +kernel) ck7681_4 _ row7681.1 row7681.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 7681 4 (by decide)).2 hv
  have pin30725 : 30725 ∈ xs := by
    by_cases hn : 30725 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 30724 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit30724 hn
  have omit31953 : 31953 ∉ xs := by
    intro hv
    apply forbidden_request_enum 10651 6 [3] (List.range' 2 2) (by decide +kernel) ck10651_3 _ row10651.1 row10651.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 10651 3 (by decide)).2 hv
  have pin31954 : 31954 ∈ xs := by
    by_cases hn : 31954 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31953 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit31953 hn
  have omit34411 : 34411 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2647 360360 [13] (List.range' 5 9) (by decide +kernel) ck2647_13 _ row2647.1 row2647.2
    intro k hk _
    have e : k = 13 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2647 13 (by decide)).2 hv
  have pin34412 : 34412 ∈ xs := by
    by_cases hn : 34412 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34411 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit34411 hn
  have omit21365 : 21365 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4273 840 [5] (List.range' 3 6) (by decide +kernel) ck4273_5 _ row4273.1 row4273.2
    intro k hk _
    have e : k = 5 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4273 5 (by decide)).2 hv
  have pin21366 : 21366 ∈ xs := by
    by_cases hn : 21366 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 21365 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit21365 hn
  have omit22552 : 22552 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2819 27720 [8] (List.range' 5 8) (by decide +kernel) ck2819_8 _ row2819.1 row2819.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2819 8 (by decide)).2 hv
  have pin22553 : 22553 ∈ xs := by
    by_cases hn : 22553 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 22552 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit22552 hn
  have omit23741 : 23741 ∉ xs := by
    intro hv
    apply forbidden_request_enum 23741 1 [1] (List.range' 1 1) (by decide +kernel) ck23741_1 _ row23741.1 row23741.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 23741 1 (by decide)).2 hv
  have pin23740 : 23740 ∈ xs := by
    by_cases hn : 23740 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 23740 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit23741
  have omit29676 : 29676 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2473 360360 [12] (List.range' 5 10) (by decide +kernel) ck2473_12 _ row2473.1 row2473.2
    intro k hk _
    have e : k = 12 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2473 12 (by decide)).2 hv
  have pin29675 : 29675 ∈ xs := by
    by_cases hn : 29675 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 29675 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit29676
  have omit30863 : 30863 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4409 840 [7] (List.range' 3 6) (by decide +kernel) ck4409_7 _ row4409.1 row4409.2
    intro k hk _
    have e : k = 7 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4409 7 (by decide)).2 hv
  have pin30862 : 30862 ∈ xs := by
    by_cases hn : 30862 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 30862 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit30863
  have omit16004 : 16004 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4001 2520 [4] (List.range' 4 6) (by decide +kernel) ck4001_4 _ row4001.1 row4001.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4001 4 (by decide)).2 hv
  have pin16003 : 16003 ∈ xs := by
    by_cases hn : 16003 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16003 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit16004
  have omit19697 : 19697 ∉ xs := by
    intro hv
    apply forbidden_request_enum 19697 1 [1] (List.range' 1 1) (by decide +kernel) ck19697_1 _ row19697.1 row19697.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 19697 1 (by decide)).2 hv
  have pin19696 : 19696 ∈ xs := by
    by_cases hn : 19696 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 19696 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit19697
  have omit20926 : 20926 ∉ xs := by
    intro hv
    apply forbidden_request_enum 10463 6 [2] (List.range' 2 2) (by decide +kernel) ck10463_2 _ row10463.1 row10463.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 10463 2 (by decide)).2 hv
  have pin20927 : 20927 ∈ xs := by
    by_cases hn : 20927 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20926 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit20926 hn
  have omit28312 : 28312 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3539 2520 [8] (List.range' 4 7) (by decide +kernel) ck3539_8 _ row3539.1 row3539.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3539 8 (by decide)).2 hv
  have pin28313 : 28313 ∈ xs := by
    by_cases hn : 28313 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28312 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28312 hn
  have omit30776 : 30776 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3847 2520 [8] (List.range' 4 6) (by decide +kernel) ck3847_8 _ row3847.1 row3847.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3847 8 (by decide)).2 hv
  have pin30775 : 30775 ∈ xs := by
    by_cases hn : 30775 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 30775 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit30776
  have omit34467 : 34467 ∉ xs := by
    intro hv
    apply forbidden_request_enum 11489 6 [3] (List.range' 2 2) (by decide +kernel) ck11489_3 _ row11489.1 row11489.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 11489 3 (by decide)).2 hv
  have pin34468 : 34468 ∈ xs := by
    by_cases hn : 34468 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34467 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit34467 hn
  have omit16189 : 16189 ∉ xs := by
    intro hv
    apply forbidden_request_enum 16189 2 [1] (List.range' 1 2) (by decide +kernel) ck16189_1 _ row16189.1 row16189.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 16189 1 (by decide)).2 hv
  have pin16190 : 16190 ∈ xs := by
    by_cases hn : 16190 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16189 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit16189 hn
  have omit25903 : 25903 ∉ xs := by
    intro hv
    apply forbidden_request_enum 25903 1 [1] (List.range' 1 1) (by decide +kernel) ck25903_1 _ row25903.1 row25903.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 25903 1 (by decide)).2 hv
  have pin25904 : 25904 ∈ xs := by
    by_cases hn : 25904 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 25903 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit25903 hn
  have omit18131 : 18131 ∉ xs := by
    intro hv
    apply forbidden_request_enum 18131 2 [1] (List.range' 1 2) (by decide +kernel) ck18131_1 _ row18131.1 row18131.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 18131 1 (by decide)).2 hv
  have pin18132 : 18132 ∈ xs := by
    by_cases hn : 18132 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 18131 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit18131 hn
  have omit27197 : 27197 ∉ xs := by
    intro hv
    apply forbidden_request_enum 27197 1 [1] (List.range' 1 1) (by decide +kernel) ck27197_1 _ row27197.1 row27197.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 27197 1 (by decide)).2 hv
  have pin27198 : 27198 ∈ xs := by
    by_cases hn : 27198 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27197 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit27197 hn
  have omit33241 : 33241 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2557 360360 [13] (List.range' 5 10) (by decide +kernel) ck2557_13 _ row2557.1 row2557.2
    intro k hk _
    have e : k = 13 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2557 13 (by decide)).2 hv
  have pin33242 : 33242 ∈ xs := by
    by_cases hn : 33242 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33241 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit33241 hn
  have omit24554 : 24554 ∉ xs := by
    intro hv
    apply forbidden_request_enum 12277 2 [2] (List.range' 1 2) (by decide +kernel) ck12277_2 _ row12277.1 row12277.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 12277 2 (by decide)).2 hv
  have pin24555 : 24555 ∈ xs := by
    by_cases hn : 24555 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 24554 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit24554 hn
  have omit31102 : 31102 ∉ xs := by
    intro hv
    apply forbidden_request_enum 15551 2 [2] (List.range' 1 2) (by decide +kernel) ck15551_2 _ row15551.1 row15551.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 15551 2 (by decide)).2 hv
  have pin31103 : 31103 ∈ xs := by
    by_cases hn : 31103 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31102 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit31102 hn
  have omit12471 : 12471 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4157 840 [3] (List.range' 3 6) (by decide +kernel) ck4157_3 _ row4157.1 row4157.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4157 3 (by decide)).2 hv
  have pin12472 : 12472 ∈ xs := by
    by_cases hn : 12472 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 12471 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit12471 hn
  have omit34297 : 34297 ∉ xs := by
    intro hv
    apply forbidden_request_enum 34297 1 [1] (List.range' 1 1) (by decide +kernel) ck34297_1 _ row34297.1 row34297.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 34297 1 (by decide)).2 hv
  have pin34298 : 34298 ∈ xs := by
    by_cases hn : 34298 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34297 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit34297 hn
  have omit29935 : 29935 ∉ xs := by
    intro hv
    apply forbidden_request_enum 5987 60 [5] (List.range' 3 4) (by decide +kernel) ck5987_5 _ row5987.1 row5987.2
    intro k hk _
    have e : k = 5 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 5987 5 (by decide)).2 hv
  have pin29934 : 29934 ∈ xs := by
    by_cases hn : 29934 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 29934 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit29935
  have omit12829 : 12829 ∉ xs := by
    intro hv
    apply forbidden_request_enum 12829 2 [1] (List.range' 1 2) (by decide +kernel) ck12829_1 _ row12829.1 row12829.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 12829 1 (by decide)).2 hv
  have pin12828 : 12828 ∈ xs := by
    by_cases hn : 12828 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 12828 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit12829
  have omit17103 : 17103 ∉ xs := by
    intro hv
    apply forbidden_request_enum 5701 60 [3] (List.range' 3 4) (by decide +kernel) ck5701_3 _ row5701.1 row5701.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 5701 3 (by decide)).2 hv
  have pin17104 : 17104 ∈ xs := by
    by_cases hn : 17104 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 17103 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit17103 hn
  have omit19243 : 19243 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2749 360360 [7] (List.range' 5 9) (by decide +kernel) ck2749_7 _ row2749.1 row2749.2
    intro k hk _
    have e : k = 7 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2749 7 (by decide)).2 hv
  have pin19242 : 19242 ∈ xs := by
    by_cases hn : 19242 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 19242 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit19243
  have omit20312 : 20312 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2539 360360 [8] (List.range' 5 10) (by decide +kernel) ck2539_8 _ row2539.1 row2539.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2539 8 (by decide)).2 hv
  have pin20311 : 20311 ∈ xs := by
    by_cases hn : 20311 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20311 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit20312
  have omit25657 : 25657 ∉ xs := by
    intro hv
    apply forbidden_request_enum 25657 1 [1] (List.range' 1 1) (by decide +kernel) ck25657_1 _ row25657.1 row25657.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 25657 1 (by decide)).2 hv
  have pin25656 : 25656 ∈ xs := by
    by_cases hn : 25656 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 25656 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit25657
  have omit27793 : 27793 ∉ xs := by
    intro hv
    apply forbidden_request_enum 27793 1 [1] (List.range' 1 1) (by decide +kernel) ck27793_1 _ row27793.1 row27793.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 27793 1 (by decide)).2 hv
  have pin27794 : 27794 ∈ xs := by
    by_cases hn : 27794 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27793 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit27793 hn
  have omit28862 : 28862 ∉ xs := by
    intro hv
    apply forbidden_request_enum 14431 2 [2] (List.range' 1 2) (by decide +kernel) ck14431_2 _ row14431.1 row14431.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 14431 2 (by decide)).2 hv
  have pin28863 : 28863 ∈ xs := by
    by_cases hn : 28863 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28862 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28862 hn
  have omit31002 : 31002 ∉ xs := by
    intro hv
    apply forbidden_request_enum 5167 420 [6] (List.range' 3 5) (by decide +kernel) ck5167_6 _ row5167.1 row5167.2
    intro k hk _
    have e : k = 6 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 5167 6 (by decide)).2 hv
  have pin31001 : 31001 ∈ xs := by
    by_cases hn : 31001 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31001 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit31002
  have omit32069 : 32069 ∉ xs := by
    intro hv
    apply forbidden_request_enum 32069 1 [1] (List.range' 1 1) (by decide +kernel) ck32069_1 _ row32069.1 row32069.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 32069 1 (by decide)).2 hv
  have pin32070 : 32070 ∈ xs := by
    by_cases hn : 32070 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 32069 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit32069 hn
  have omit36345 : 36345 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2423 360360 [15] (List.range' 5 11) (by decide +kernel) ck2423_15 _ row2423.1 row2423.2
    intro k hk _
    have e : k = 15 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2423 15 (by decide)).2 hv
  have pin36346 : 36346 ∈ xs := by
    by_cases hn : 36346 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 36345 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit36345 hn
  have omit23197 : 23197 ∉ xs := by
    intro hv
    apply forbidden_request_enum 23197 1 [1] (List.range' 1 1) (by decide +kernel) ck23197_1 _ row23197.1 row23197.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 23197 1 (by decide)).2 hv
  have pin23198 : 23198 ∈ xs := by
    by_cases hn : 23198 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 23197 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit23197 hn
  have omit15508 : 15508 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3877 2520 [4] (List.range' 4 6) (by decide +kernel) ck3877_4 _ row3877.1 row3877.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3877 4 (by decide)).2 hv
  have pin15509 : 15509 ∈ xs := by
    by_cases hn : 15509 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 15508 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit15508 hn
  have omit16703 : 16703 ∉ xs := by
    intro hv
    apply forbidden_request_enum 16703 2 [1] (List.range' 1 2) (by decide +kernel) ck16703_1 _ row16703.1 row16703.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 16703 1 (by decide)).2 hv
  have pin16702 : 16702 ∈ xs := by
    by_cases hn : 16702 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16702 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit16703
  have omit20282 : 20282 ∉ xs := by
    intro hv
    apply forbidden_request_enum 10141 6 [2] (List.range' 2 2) (by decide +kernel) ck10141_2 _ row10141.1 row10141.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 10141 2 (by decide)).2 hv
  have pin20281 : 20281 ∈ xs := by
    by_cases hn : 20281 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20281 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit20282
  have omit25052 : 25052 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6263 60 [4] (List.range' 2 4) (by decide +kernel) ck6263_4 _ row6263.1 row6263.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 6263 4 (by decide)).2 hv
  have pin25053 : 25053 ∈ xs := by
    by_cases hn : 25053 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 25052 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit25052 hn
  have omit28631 : 28631 ∉ xs := by
    intro hv
    apply forbidden_request_enum 28631 1 [1] (List.range' 1 1) (by decide +kernel) ck28631_1 _ row28631.1 row28631.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 28631 1 (by decide)).2 hv
  have pin28632 : 28632 ∈ xs := by
    by_cases hn : 28632 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28631 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28631 hn
  have omit33403 : 33403 ∉ xs := by
    intro hv
    apply forbidden_request_enum 33403 1 [1] (List.range' 1 1) (by decide +kernel) ck33403_1 _ row33403.1 row33403.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 33403 1 (by decide)).2 hv
  have pin33404 : 33404 ∈ xs := by
    by_cases hn : 33404 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33403 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit33403 hn
  have omit20507 : 20507 ∉ xs := by
    intro hv
    apply forbidden_request_enum 20507 1 [1] (List.range' 1 1) (by decide +kernel) ck20507_1 _ row20507.1 row20507.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 20507 1 (by decide)).2 hv
  have pin20508 : 20508 ∈ xs := by
    by_cases hn : 20508 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20507 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit20507 hn
  have omit18229 : 18229 ∉ xs := by
    intro hv
    apply forbidden_request_enum 18229 2 [1] (List.range' 1 2) (by decide +kernel) ck18229_1 _ row18229.1 row18229.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 18229 1 (by decide)).2 hv
  have pin18230 : 18230 ∈ xs := by
    by_cases hn : 18230 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 18229 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit18229 hn
  have omit14843 : 14843 ∉ xs := by
    intro hv
    apply forbidden_request_enum 14843 2 [1] (List.range' 1 2) (by decide +kernel) ck14843_1 _ row14843.1 row14843.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 14843 1 (by decide)).2 hv
  have pin14844 : 14844 ∈ xs := by
    by_cases hn : 14844 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 14843 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit14843 hn
  have omit17317 : 17317 ∉ xs := by
    intro hv
    apply forbidden_request_enum 17317 2 [1] (List.range' 1 2) (by decide +kernel) ck17317_1 _ row17317.1 row17317.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 17317 1 (by decide)).2 hv
  have pin17318 : 17318 ∈ xs := by
    by_cases hn : 17318 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 17317 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit17317 hn
  have omit18554 : 18554 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9277 6 [2] (List.range' 2 2) (by decide +kernel) ck9277_2 _ row9277.1 row9277.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9277 2 (by decide)).2 hv
  have pin18555 : 18555 ∈ xs := by
    by_cases hn : 18555 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 18554 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit18554 hn
  have omit22267 : 22267 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3181 27720 [7] (List.range' 4 8) (by decide +kernel) ck3181_7 _ row3181.1 row3181.2
    intro k hk _
    have e : k = 7 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3181 7 (by decide)).2 hv
  have pin22266 : 22266 ∈ xs := by
    by_cases hn : 22266 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 22266 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit22267
  have omit29687 : 29687 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4241 840 [7] (List.range' 3 6) (by decide +kernel) ck4241_7 _ row4241.1 row4241.2
    intro k hk _
    have e : k = 7 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4241 7 (by decide)).2 hv
  have pin29688 : 29688 ∈ xs := by
    by_cases hn : 29688 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 29687 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit29687 hn
  have omit33398 : 33398 ∉ xs := by
    intro hv
    apply forbidden_request_enum 16699 2 [2] (List.range' 1 2) (by decide +kernel) ck16699_2 _ row16699.1 row16699.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 16699 2 (by decide)).2 hv
  have pin33399 : 33399 ∈ xs := by
    by_cases hn : 33399 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33398 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit33398 hn
  have omit13309 : 13309 ∉ xs := by
    intro hv
    apply forbidden_request_enum 13309 2 [1] (List.range' 1 2) (by decide +kernel) ck13309_1 _ row13309.1 row13309.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 13309 1 (by decide)).2 hv
  have pin13308 : 13308 ∈ xs := by
    by_cases hn : 13308 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 13308 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit13309
  have omit16634 : 16634 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8317 12 [2] (List.range' 2 3) (by decide +kernel) ck8317_2 _ row8317.1 row8317.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8317 2 (by decide)).2 hv
  have pin16635 : 16635 ∈ xs := by
    by_cases hn : 16635 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16634 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit16634 hn
  have omit22179 : 22179 ∉ xs := by
    intro hv
    apply forbidden_request_enum 7393 12 [3] (List.range' 2 3) (by decide +kernel) ck7393_3 _ row7393.1 row7393.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 7393 3 (by decide)).2 hv
  have pin22180 : 22180 ∈ xs := by
    by_cases hn : 22180 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 22179 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit22179 hn
  have omit24399 : 24399 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2711 360360 [9] (List.range' 5 9) (by decide +kernel) ck2711_9 _ row2711.1 row2711.2
    intro k hk _
    have e : k = 9 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2711 9 (by decide)).2 hv
  have pin24398 : 24398 ∈ xs := by
    by_cases hn : 24398 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 24398 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit24399
  have omit26615 : 26615 ∉ xs := by
    intro hv
    apply forbidden_request_enum 5323 60 [5] (List.range' 3 4) (by decide +kernel) ck5323_5 _ row5323.1 row5323.2
    intro k hk _
    have e : k = 5 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 5323 5 (by decide)).2 hv
  have pin26616 : 26616 ∈ xs := by
    by_cases hn : 26616 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 26615 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit26615 hn
  have omit27726 : 27726 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4621 420 [6] (List.range' 3 5) (by decide +kernel) ck4621_6 _ row4621.1 row4621.2
    intro k hk _
    have e : k = 6 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4621 6 (by decide)).2 hv
  have pin27725 : 27725 ∈ xs := by
    by_cases hn : 27725 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27725 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit27726
  have omit31051 : 31051 ∉ xs := by
    intro hv
    apply forbidden_request_enum 31051 1 [1] (List.range' 1 1) (by decide +kernel) ck31051_1 _ row31051.1 row31051.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 31051 1 (by decide)).2 hv
  have pin31052 : 31052 ∈ xs := by
    by_cases hn : 31052 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31051 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit31051 hn
  have omit34378 : 34378 ∉ xs := by
    intro hv
    apply forbidden_request_enum 17189 2 [2] (List.range' 1 2) (by decide +kernel) ck17189_2 _ row17189.1 row17189.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 17189 2 (by decide)).2 hv
  have pin34379 : 34379 ∈ xs := by
    by_cases hn : 34379 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34378 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit34378 hn
  have clash1907 : 32419 ∈ xs → 34326 ∈ xs → False := by
    intro h17 h18
    apply forbidden_request_enum 1907 232792560 [14, 17, 18] (List.range' 7 13) (by decide +kernel) ck_clash1907 _ row1907.1 row1907.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1907 14 (by decide)).2 pin26698
    · exact (confined_row_mem_iff xs 1907 17 (by decide)).2 h17
    · exact (confined_row_mem_iff xs 1907 18 (by decide)).2 h18
  have clash1801 : 32418 ∈ xs → 16209 ∈ xs → False := by
    intro h18 h9
    apply forbidden_request_enum 1801 232792560 [18, 9] (List.range' 7 14) (by decide +kernel) ck_clash1801 _ row1801.1 row1801.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl
    · exact (confined_row_mem_iff xs 1801 18 (by decide)).2 h18
    · exact (confined_row_mem_iff xs 1801 9 (by decide)).2 h9
  have clash1621 : 16210 ∈ xs → 32420 ∈ xs → False := by
    intro h10 h20
    apply forbidden_request_enum 1621 232792560 [8, 10, 20] (List.range' 8 15) (by decide +kernel) ck_clash1621 _ row1621.1 row1621.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1621 8 (by decide)).2 pin12968
    · exact (confined_row_mem_iff xs 1621 10 (by decide)).2 h10
    · exact (confined_row_mem_iff xs 1621 20 (by decide)).2 h20
  have clash1249 : 31225 ∈ xs → 33723 ∈ xs → False := by
    intro h25 h27
    apply forbidden_request_enum 1249 2329089562800 [10, 18, 20, 22, 26, 28, 29, 25, 27] (List.range' 10 20) (by decide +kernel) ck_clash1249 _ row1249.1 row1249.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1249 10 (by decide)).2 pin12490
    · exact (confined_row_mem_iff xs 1249 18 (by decide)).2 pin22482
    · exact (confined_row_mem_iff xs 1249 20 (by decide)).2 pin24980
    · exact (confined_row_mem_iff xs 1249 22 (by decide)).2 pin27478
    · exact (confined_row_mem_iff xs 1249 26 (by decide)).2 pin32474
    · exact (confined_row_mem_iff xs 1249 28 (by decide)).2 pin34972
    · exact (confined_row_mem_iff xs 1249 29 (by decide)).2 pin36221
    · exact (confined_row_mem_iff xs 1249 25 (by decide)).2 h25
    · exact (confined_row_mem_iff xs 1249 27 (by decide)).2 h27
  have clash1301 : 31224 ∈ xs → 15612 ∈ xs → False := by
    intro h24 h12
    apply forbidden_request_enum 1301 80313433200 [10, 14, 18, 20, 27, 28, 24, 12] (List.range' 10 19) (by decide +kernel) ck_clash1301 _ row1301.1 row1301.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1301 10 (by decide)).2 pin13010
    · exact (confined_row_mem_iff xs 1301 14 (by decide)).2 pin18214
    · exact (confined_row_mem_iff xs 1301 18 (by decide)).2 pin23418
    · exact (confined_row_mem_iff xs 1301 20 (by decide)).2 pin26020
    · exact (confined_row_mem_iff xs 1301 27 (by decide)).2 pin35127
    · exact (confined_row_mem_iff xs 1301 28 (by decide)).2 pin36428
    · exact (confined_row_mem_iff xs 1301 24 (by decide)).2 h24
    · exact (confined_row_mem_iff xs 1301 12 (by decide)).2 h12
  have clash1201 : 15613 ∈ xs → 31226 ∈ xs → False := by
    intro h13 h26
    apply forbidden_request_enum 1201 2329089562800 [12, 15, 18, 22, 23, 28, 30, 13, 26] (List.range' 11 20) (by decide +kernel) ck_clash1201 _ row1201.1 row1201.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1201 12 (by decide)).2 pin14412
    · exact (confined_row_mem_iff xs 1201 15 (by decide)).2 pin18015
    · exact (confined_row_mem_iff xs 1201 18 (by decide)).2 pin21618
    · exact (confined_row_mem_iff xs 1201 22 (by decide)).2 pin26422
    · exact (confined_row_mem_iff xs 1201 23 (by decide)).2 pin27623
    · exact (confined_row_mem_iff xs 1201 28 (by decide)).2 pin33628
    · exact (confined_row_mem_iff xs 1201 30 (by decide)).2 pin36030
    · exact (confined_row_mem_iff xs 1201 13 (by decide)).2 h13
    · exact (confined_row_mem_iff xs 1201 26 (by decide)).2 h26
  have clash1297 : 33722 ∈ xs → 36316 ∈ xs → False := by
    intro h26 h28
    apply forbidden_request_enum 1297 80313433200 [13, 16, 20, 21, 22, 24, 26, 28] (List.range' 10 19) (by decide +kernel) ck_clash1297 _ row1297.1 row1297.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1297 13 (by decide)).2 pin16861
    · exact (confined_row_mem_iff xs 1297 16 (by decide)).2 pin20752
    · exact (confined_row_mem_iff xs 1297 20 (by decide)).2 pin25940
    · exact (confined_row_mem_iff xs 1297 21 (by decide)).2 pin27237
    · exact (confined_row_mem_iff xs 1297 22 (by decide)).2 pin28534
    · exact (confined_row_mem_iff xs 1297 24 (by decide)).2 pin31128
    · exact (confined_row_mem_iff xs 1297 26 (by decide)).2 h26
    · exact (confined_row_mem_iff xs 1297 28 (by decide)).2 h28
  have clash1579 : 36317 ∈ xs → 31580 ∈ xs → False := by
    intro h23 h20
    apply forbidden_request_enum 1579 5354228880 [8, 12, 23, 20] (List.range' 8 16) (by decide +kernel) ck_clash1579 _ row1579.1 row1579.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1579 8 (by decide)).2 pin12632
    · exact (confined_row_mem_iff xs 1579 12 (by decide)).2 pin18948
    · exact (confined_row_mem_iff xs 1579 23 (by decide)).2 h23
    · exact (confined_row_mem_iff xs 1579 20 (by decide)).2 h20
  have clash1439 : 15829 ∈ xs → 28780 ∈ xs → False := by
    intro h11 h20
    apply forbidden_request_enum 1439 26771144400 [10, 14, 18, 24, 11, 20] (List.range' 9 17) (by decide +kernel) ck_clash1439 _ row1439.1 row1439.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1439 10 (by decide)).2 pin14390
    · exact (confined_row_mem_iff xs 1439 14 (by decide)).2 pin20146
    · exact (confined_row_mem_iff xs 1439 18 (by decide)).2 pin25902
    · exact (confined_row_mem_iff xs 1439 24 (by decide)).2 pin34536
    · exact (confined_row_mem_iff xs 1439 11 (by decide)).2 h11
    · exact (confined_row_mem_iff xs 1439 20 (by decide)).2 h20
  have clash1319 : 15828 ∈ xs → 14509 ∈ xs → False := by
    intro h12 h11
    apply forbidden_request_enum 1319 80313433200 [13, 18, 19, 22, 27, 12, 11] (List.range' 10 18) (by decide +kernel) ck_clash1319 _ row1319.1 row1319.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1319 13 (by decide)).2 pin17147
    · exact (confined_row_mem_iff xs 1319 18 (by decide)).2 pin23742
    · exact (confined_row_mem_iff xs 1319 19 (by decide)).2 pin25061
    · exact (confined_row_mem_iff xs 1319 22 (by decide)).2 pin29018
    · exact (confined_row_mem_iff xs 1319 27 (by decide)).2 pin35613
    · exact (confined_row_mem_iff xs 1319 12 (by decide)).2 h12
    · exact (confined_row_mem_iff xs 1319 11 (by decide)).2 h11
  have clash1451 : 14510 ∈ xs → 17412 ∈ xs → False := by
    intro h10 h12
    apply forbidden_request_enum 1451 26771144400 [15, 16, 20, 10, 12] (List.range' 9 17) (by decide +kernel) ck_clash1451 _ row1451.1 row1451.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1451 15 (by decide)).2 pin21765
    · exact (confined_row_mem_iff xs 1451 16 (by decide)).2 pin23216
    · exact (confined_row_mem_iff xs 1451 20 (by decide)).2 pin29020
    · exact (confined_row_mem_iff xs 1451 10 (by decide)).2 h10
    · exact (confined_row_mem_iff xs 1451 12 (by decide)).2 h12
  have clash1583 : 17413 ∈ xs → 15830 ∈ xs → False := by
    intro h11 h10
    apply forbidden_request_enum 1583 5354228880 [16, 20, 21, 11, 10] (List.range' 8 16) (by decide +kernel) ck_clash1583 _ row1583.1 row1583.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1583 16 (by decide)).2 pin25328
    · exact (confined_row_mem_iff xs 1583 20 (by decide)).2 pin31660
    · exact (confined_row_mem_iff xs 1583 21 (by decide)).2 pin33243
    · exact (confined_row_mem_iff xs 1583 11 (by decide)).2 h11
    · exact (confined_row_mem_iff xs 1583 10 (by decide)).2 h10
  have clash1693 : 28781 ∈ xs → 32167 ∈ xs → False := by
    intro h17 h19
    apply forbidden_request_enum 1693 232792560 [11, 16, 17, 19] (List.range' 8 14) (by decide +kernel) ck_clash1693 _ row1693.1 row1693.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1693 11 (by decide)).2 pin18623
    · exact (confined_row_mem_iff xs 1693 16 (by decide)).2 pin27088
    · exact (confined_row_mem_iff xs 1693 17 (by decide)).2 h17
    · exact (confined_row_mem_iff xs 1693 19 (by decide)).2 h19
  have clash1787 : 32166 ∈ xs → 33953 ∈ xs → False := by
    intro h18 h19
    apply forbidden_request_enum 1787 232792560 [16, 18, 19] (List.range' 7 14) (by decide +kernel) ck_clash1787 _ row1787.1 row1787.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1787 16 (by decide)).2 pin28592
    · exact (confined_row_mem_iff xs 1787 18 (by decide)).2 h18
    · exact (confined_row_mem_iff xs 1787 19 (by decide)).2 h19
  have clash1061 : 33952 ∈ xs → 23342 ∈ xs → False := by
    intro h32 h22
    apply forbidden_request_enum 1061 144403552893600 [16, 19, 23, 24, 25, 27, 30, 31, 34, 32, 22] (List.range' 12 23) (by decide +kernel) ck_clash1061 _ row1061.1 row1061.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1061 16 (by decide)).2 pin16976
    · exact (confined_row_mem_iff xs 1061 19 (by decide)).2 pin20159
    · exact (confined_row_mem_iff xs 1061 23 (by decide)).2 pin24403
    · exact (confined_row_mem_iff xs 1061 24 (by decide)).2 pin25464
    · exact (confined_row_mem_iff xs 1061 25 (by decide)).2 pin26525
    · exact (confined_row_mem_iff xs 1061 27 (by decide)).2 pin28647
    · exact (confined_row_mem_iff xs 1061 30 (by decide)).2 pin31830
    · exact (confined_row_mem_iff xs 1061 31 (by decide)).2 pin32891
    · exact (confined_row_mem_iff xs 1061 34 (by decide)).2 pin36074
    · exact (confined_row_mem_iff xs 1061 32 (by decide)).2 h32
    · exact (confined_row_mem_iff xs 1061 22 (by decide)).2 h22
  have clash1741 : 20892 ∈ xs → 26115 ∈ xs → False := by
    intro h12 h15
    apply forbidden_request_enum 1741 232792560 [9, 20, 12, 15] (List.range' 7 15) (by decide +kernel) ck_clash1741 _ row1741.1 row1741.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1741 9 (by decide)).2 pin15669
    · exact (confined_row_mem_iff xs 1741 20 (by decide)).2 pin34820
    · exact (confined_row_mem_iff xs 1741 12 (by decide)).2 h12
    · exact (confined_row_mem_iff xs 1741 15 (by decide)).2 h15
  have clash1607 : 20891 ∈ xs → 14463 ∈ xs → False := by
    intro h13 h9
    apply forbidden_request_enum 1607 232792560 [11, 13, 9] (List.range' 8 15) (by decide +kernel) ck_clash1607 _ row1607.1 row1607.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1607 11 (by decide)).2 pin17677
    · exact (confined_row_mem_iff xs 1607 13 (by decide)).2 h13
    · exact (confined_row_mem_iff xs 1607 9 (by decide)).2 h9
  have clash1033 : 14462 ∈ xs → 26858 ∈ xs → False := by
    intro h14 h26
    apply forbidden_request_enum 1033 144403552893600 [16, 17, 18, 19, 21, 24, 27, 31, 32, 33, 35, 14, 26] (List.range' 12 24) (by decide +kernel) ck_clash1033 _ row1033.1 row1033.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1033 16 (by decide)).2 pin16528
    · exact (confined_row_mem_iff xs 1033 17 (by decide)).2 pin17561
    · exact (confined_row_mem_iff xs 1033 18 (by decide)).2 pin18594
    · exact (confined_row_mem_iff xs 1033 19 (by decide)).2 pin19627
    · exact (confined_row_mem_iff xs 1033 21 (by decide)).2 pin21693
    · exact (confined_row_mem_iff xs 1033 24 (by decide)).2 pin24792
    · exact (confined_row_mem_iff xs 1033 27 (by decide)).2 pin27891
    · exact (confined_row_mem_iff xs 1033 31 (by decide)).2 pin32023
    · exact (confined_row_mem_iff xs 1033 32 (by decide)).2 pin33056
    · exact (confined_row_mem_iff xs 1033 33 (by decide)).2 pin34089
    · exact (confined_row_mem_iff xs 1033 35 (by decide)).2 pin36155
    · exact (confined_row_mem_iff xs 1033 14 (by decide)).2 h14
    · exact (confined_row_mem_iff xs 1033 26 (by decide)).2 h26
  have clash1279 : 26859 ∈ xs → 28138 ∈ xs → False := by
    intro h21 h22
    apply forbidden_request_enum 1279 80313433200 [11, 12, 13, 14, 26, 21, 22] (List.range' 10 19) (by decide +kernel) ck_clash1279 _ row1279.1 row1279.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1279 11 (by decide)).2 pin14069
    · exact (confined_row_mem_iff xs 1279 12 (by decide)).2 pin15348
    · exact (confined_row_mem_iff xs 1279 13 (by decide)).2 pin16627
    · exact (confined_row_mem_iff xs 1279 14 (by decide)).2 pin17906
    · exact (confined_row_mem_iff xs 1279 26 (by decide)).2 pin33254
    · exact (confined_row_mem_iff xs 1279 21 (by decide)).2 h21
    · exact (confined_row_mem_iff xs 1279 22 (by decide)).2 h22
  have clash1481 : 28139 ∈ xs → 32582 ∈ xs → False := by
    intro h19 h22
    apply forbidden_request_enum 1481 5354228880 [14, 21, 19, 22] (List.range' 9 16) (by decide +kernel) ck_clash1481 _ row1481.1 row1481.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1481 14 (by decide)).2 pin20734
    · exact (confined_row_mem_iff xs 1481 21 (by decide)).2 pin31101
    · exact (confined_row_mem_iff xs 1481 19 (by decide)).2 h19
    · exact (confined_row_mem_iff xs 1481 22 (by decide)).2 h22
  have clash1051 : 32581 ∈ xs → 17867 ∈ xs → False := by
    intro h31 h17
    apply forbidden_request_enum 1051 144403552893600 [14, 20, 21, 23, 24, 26, 27, 28, 30, 33, 31, 17] (List.range' 12 23) (by decide +kernel) ck_clash1051 _ row1051.1 row1051.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1051 14 (by decide)).2 pin14714
    · exact (confined_row_mem_iff xs 1051 20 (by decide)).2 pin21020
    · exact (confined_row_mem_iff xs 1051 21 (by decide)).2 pin22071
    · exact (confined_row_mem_iff xs 1051 23 (by decide)).2 pin24173
    · exact (confined_row_mem_iff xs 1051 24 (by decide)).2 pin25224
    · exact (confined_row_mem_iff xs 1051 26 (by decide)).2 pin27326
    · exact (confined_row_mem_iff xs 1051 27 (by decide)).2 pin28377
    · exact (confined_row_mem_iff xs 1051 28 (by decide)).2 pin29428
    · exact (confined_row_mem_iff xs 1051 30 (by decide)).2 pin31530
    · exact (confined_row_mem_iff xs 1051 33 (by decide)).2 pin34683
    · exact (confined_row_mem_iff xs 1051 31 (by decide)).2 h31
    · exact (confined_row_mem_iff xs 1051 17 (by decide)).2 h17
  have clash1489 : 17868 ∈ xs → 19357 ∈ xs → False := by
    intro h12 h13
    apply forbidden_request_enum 1489 5354228880 [9, 18, 12, 13] (List.range' 9 16) (by decide +kernel) ck_clash1489 _ row1489.1 row1489.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1489 9 (by decide)).2 pin13401
    · exact (confined_row_mem_iff xs 1489 18 (by decide)).2 pin26802
    · exact (confined_row_mem_iff xs 1489 12 (by decide)).2 h12
    · exact (confined_row_mem_iff xs 1489 13 (by decide)).2 h13
  have clash1613 : 19356 ∈ xs → 25808 ∈ xs → False := by
    intro h12 h16
    apply forbidden_request_enum 1613 232792560 [17, 21, 22, 12, 16] (List.range' 8 15) (by decide +kernel) ck_clash1613 _ row1613.1 row1613.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1613 17 (by decide)).2 pin27421
    · exact (confined_row_mem_iff xs 1613 21 (by decide)).2 pin33873
    · exact (confined_row_mem_iff xs 1613 22 (by decide)).2 pin35486
    · exact (confined_row_mem_iff xs 1613 12 (by decide)).2 h12
    · exact (confined_row_mem_iff xs 1613 16 (by decide)).2 h16
  have clash1229 : 25809 ∈ xs → 20893 ∈ xs → False := by
    intro h21 h17
    apply forbidden_request_enum 1229 2329089562800 [12, 13, 18, 22, 25, 26, 28, 21, 17] (List.range' 10 20) (by decide +kernel) ck_clash1229 _ row1229.1 row1229.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1229 12 (by decide)).2 pin14748
    · exact (confined_row_mem_iff xs 1229 13 (by decide)).2 pin15977
    · exact (confined_row_mem_iff xs 1229 18 (by decide)).2 pin22122
    · exact (confined_row_mem_iff xs 1229 22 (by decide)).2 pin27038
    · exact (confined_row_mem_iff xs 1229 25 (by decide)).2 pin30725
    · exact (confined_row_mem_iff xs 1229 26 (by decide)).2 pin31954
    · exact (confined_row_mem_iff xs 1229 28 (by decide)).2 pin34412
    · exact (confined_row_mem_iff xs 1229 21 (by decide)).2 h21
    · exact (confined_row_mem_iff xs 1229 17 (by decide)).2 h17
  have clash1187 : 26114 ∈ xs → 33236 ∈ xs → False := by
    intro h22 h28
    apply forbidden_request_enum 1187 2329089562800 [18, 19, 20, 25, 26, 22, 28] (List.range' 11 20) (by decide +kernel) ck_clash1187 _ row1187.1 row1187.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1187 18 (by decide)).2 pin21366
    · exact (confined_row_mem_iff xs 1187 19 (by decide)).2 pin22553
    · exact (confined_row_mem_iff xs 1187 20 (by decide)).2 pin23740
    · exact (confined_row_mem_iff xs 1187 25 (by decide)).2 pin29675
    · exact (confined_row_mem_iff xs 1187 26 (by decide)).2 pin30862
    · exact (confined_row_mem_iff xs 1187 22 (by decide)).2 h22
    · exact (confined_row_mem_iff xs 1187 28 (by decide)).2 h28
  have clash1231 : 33237 ∈ xs → 35699 ∈ xs → False := by
    intro h27 h29
    apply forbidden_request_enum 1231 2329089562800 [13, 16, 17, 23, 25, 28, 27, 29] (List.range' 10 20) (by decide +kernel) ck_clash1231 _ row1231.1 row1231.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1231 13 (by decide)).2 pin16003
    · exact (confined_row_mem_iff xs 1231 16 (by decide)).2 pin19696
    · exact (confined_row_mem_iff xs 1231 17 (by decide)).2 pin20927
    · exact (confined_row_mem_iff xs 1231 23 (by decide)).2 pin28313
    · exact (confined_row_mem_iff xs 1231 25 (by decide)).2 pin30775
    · exact (confined_row_mem_iff xs 1231 28 (by decide)).2 pin34468
    · exact (confined_row_mem_iff xs 1231 27 (by decide)).2 h27
    · exact (confined_row_mem_iff xs 1231 29 (by decide)).2 h29
  have clash1619 : 22666 ∈ xs → 30761 ∈ xs → False := by
    intro h14 h19
    apply forbidden_request_enum 1619 232792560 [10, 16, 14, 19] (List.range' 8 15) (by decide +kernel) ck_clash1619 _ row1619.1 row1619.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1619 10 (by decide)).2 pin16190
    · exact (confined_row_mem_iff xs 1619 16 (by decide)).2 pin25904
    · exact (confined_row_mem_iff xs 1619 14 (by decide)).2 h14
    · exact (confined_row_mem_iff xs 1619 19 (by decide)).2 h19
  have clash1511 : 22665 ∈ xs → 19643 ∈ xs → False := by
    intro h15 h13
    apply forbidden_request_enum 1511 5354228880 [12, 18, 22, 15, 13] (List.range' 9 16) (by decide +kernel) ck_clash1511 _ row1511.1 row1511.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1511 12 (by decide)).2 pin18132
    · exact (confined_row_mem_iff xs 1511 18 (by decide)).2 pin27198
    · exact (confined_row_mem_iff xs 1511 22 (by decide)).2 pin33242
    · exact (confined_row_mem_iff xs 1511 15 (by decide)).2 h15
    · exact (confined_row_mem_iff xs 1511 13 (by decide)).2 h13
  have clash1637 : 19644 ∈ xs → 32740 ∈ xs → False := by
    intro h12 h20
    apply forbidden_request_enum 1637 232792560 [15, 19, 12, 20] (List.range' 8 15) (by decide +kernel) ck_clash1637 _ row1637.1 row1637.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1637 15 (by decide)).2 pin24555
    · exact (confined_row_mem_iff xs 1637 19 (by decide)).2 pin31103
    · exact (confined_row_mem_iff xs 1637 12 (by decide)).2 h12
    · exact (confined_row_mem_iff xs 1637 20 (by decide)).2 h20
  have clash1559 : 32739 ∈ xs → 24944 ∈ xs → False := by
    intro h21 h16
    apply forbidden_request_enum 1559 5354228880 [8, 22, 21, 16] (List.range' 8 16) (by decide +kernel) ck_clash1559 _ row1559.1 row1559.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1559 8 (by decide)).2 pin12472
    · exact (confined_row_mem_iff xs 1559 22 (by decide)).2 pin34298
    · exact (confined_row_mem_iff xs 1559 21 (by decide)).2 h21
    · exact (confined_row_mem_iff xs 1559 16 (by decide)).2 h16
  have clash1663 : 24945 ∈ xs → 14967 ∈ xs → False := by
    intro h15 h9
    apply forbidden_request_enum 1663 232792560 [18, 15, 9] (List.range' 8 15) (by decide +kernel) ck_clash1663 _ row1663.1 row1663.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1663 18 (by decide)).2 pin29934
    · exact (confined_row_mem_iff xs 1663 15 (by decide)).2 h15
    · exact (confined_row_mem_iff xs 1663 9 (by decide)).2 h9
  have clash1069 : 14966 ∈ xs → 33139 ∈ xs → False := by
    intro h14 h31
    apply forbidden_request_enum 1069 144403552893600 [12, 16, 18, 19, 24, 26, 27, 29, 30, 34, 14, 31] (List.range' 12 23) (by decide +kernel) ck_clash1069 _ row1069.1 row1069.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1069 12 (by decide)).2 pin12828
    · exact (confined_row_mem_iff xs 1069 16 (by decide)).2 pin17104
    · exact (confined_row_mem_iff xs 1069 18 (by decide)).2 pin19242
    · exact (confined_row_mem_iff xs 1069 19 (by decide)).2 pin20311
    · exact (confined_row_mem_iff xs 1069 24 (by decide)).2 pin25656
    · exact (confined_row_mem_iff xs 1069 26 (by decide)).2 pin27794
    · exact (confined_row_mem_iff xs 1069 27 (by decide)).2 pin28863
    · exact (confined_row_mem_iff xs 1069 29 (by decide)).2 pin31001
    · exact (confined_row_mem_iff xs 1069 30 (by decide)).2 pin32070
    · exact (confined_row_mem_iff xs 1069 34 (by decide)).2 pin36346
    · exact (confined_row_mem_iff xs 1069 14 (by decide)).2 h14
    · exact (confined_row_mem_iff xs 1069 31 (by decide)).2 h31
  have clash1657 : 33140 ∈ xs → 29826 ∈ xs → False := by
    intro h20 h18
    apply forbidden_request_enum 1657 232792560 [14, 20, 18] (List.range' 8 15) (by decide +kernel) ck_clash1657 _ row1657.1 row1657.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1657 14 (by decide)).2 pin23198
    · exact (confined_row_mem_iff xs 1657 20 (by decide)).2 h20
    · exact (confined_row_mem_iff xs 1657 18 (by decide)).2 h18
  have clash1193 : 29825 ∈ xs → 22667 ∈ xs → False := by
    intro h25 h19
    apply forbidden_request_enum 1193 2329089562800 [13, 14, 17, 21, 24, 28, 25, 19] (List.range' 11 20) (by decide +kernel) ck_clash1193 _ row1193.1 row1193.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1193 13 (by decide)).2 pin15509
    · exact (confined_row_mem_iff xs 1193 14 (by decide)).2 pin16702
    · exact (confined_row_mem_iff xs 1193 17 (by decide)).2 pin20281
    · exact (confined_row_mem_iff xs 1193 21 (by decide)).2 pin25053
    · exact (confined_row_mem_iff xs 1193 24 (by decide)).2 pin28632
    · exact (confined_row_mem_iff xs 1193 28 (by decide)).2 pin33404
    · exact (confined_row_mem_iff xs 1193 25 (by decide)).2 h25
    · exact (confined_row_mem_iff xs 1193 19 (by decide)).2 h19
  have clash1709 : 30762 ∈ xs → 27344 ∈ xs → False := by
    intro h18 h16
    apply forbidden_request_enum 1709 232792560 [12, 18, 16] (List.range' 8 14) (by decide +kernel) ck_clash1709 _ row1709.1 row1709.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1709 12 (by decide)).2 pin20508
    · exact (confined_row_mem_iff xs 1709 18 (by decide)).2 h18
    · exact (confined_row_mem_iff xs 1709 16 (by decide)).2 h16
  have clash1823 : 27345 ∈ xs → 34637 ∈ xs → False := by
    intro h15 h19
    apply forbidden_request_enum 1823 232792560 [10, 15, 19] (List.range' 7 14) (by decide +kernel) ck_clash1823 _ row1823.1 row1823.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1823 10 (by decide)).2 pin18230
    · exact (confined_row_mem_iff xs 1823 15 (by decide)).2 h15
    · exact (confined_row_mem_iff xs 1823 19 (by decide)).2 h19
  have clash1237 : 34636 ∈ xs → 32162 ∈ xs → False := by
    intro h28 h26
    apply forbidden_request_enum 1237 2329089562800 [12, 14, 15, 18, 24, 27, 28, 26] (List.range' 10 20) (by decide +kernel) ck_clash1237 _ row1237.1 row1237.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1237 12 (by decide)).2 pin14844
    · exact (confined_row_mem_iff xs 1237 14 (by decide)).2 pin17318
    · exact (confined_row_mem_iff xs 1237 15 (by decide)).2 pin18555
    · exact (confined_row_mem_iff xs 1237 18 (by decide)).2 pin22266
    · exact (confined_row_mem_iff xs 1237 24 (by decide)).2 pin29688
    · exact (confined_row_mem_iff xs 1237 27 (by decide)).2 pin33399
    · exact (confined_row_mem_iff xs 1237 28 (by decide)).2 h28
    · exact (confined_row_mem_iff xs 1237 26 (by decide)).2 h26
  have clash1109 : 32161 ∈ xs → 28834 ∈ xs → False := by
    intro h29 h26
    apply forbidden_request_enum 1109 144403552893600 [12, 15, 20, 22, 24, 25, 28, 31, 29, 26] (List.range' 11 22) (by decide +kernel) ck_clash1109 _ row1109.1 row1109.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1109 12 (by decide)).2 pin13308
    · exact (confined_row_mem_iff xs 1109 15 (by decide)).2 pin16635
    · exact (confined_row_mem_iff xs 1109 20 (by decide)).2 pin22180
    · exact (confined_row_mem_iff xs 1109 22 (by decide)).2 pin24398
    · exact (confined_row_mem_iff xs 1109 24 (by decide)).2 pin26616
    · exact (confined_row_mem_iff xs 1109 25 (by decide)).2 pin27725
    · exact (confined_row_mem_iff xs 1109 28 (by decide)).2 pin31052
    · exact (confined_row_mem_iff xs 1109 31 (by decide)).2 pin34379
    · exact (confined_row_mem_iff xs 1109 29 (by decide)).2 h29
    · exact (confined_row_mem_iff xs 1109 26 (by decide)).2 h26
  have attach0 : 32419 ∈ xs := by
    by_cases hs : 32419 ∈ xs
    · exact hs
    · exfalso
      have cyckept0_0 : 32418 ∈ xs := by
        by_cases hh : 32418 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 32418 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh hs
      have cycomit0_0 : 16209 ∉ xs := by
        intro hx
        exact clash1801 cyckept0_0 hx
      have cyckept0_1 : 16210 ∈ xs := by
        by_cases hh : 16210 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 16209 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit0_0 hh
      have cycomit0_1 : 32420 ∉ xs := by
        intro hx
        exact clash1621 cyckept0_1 hx
      have cyckept0_2 : 32419 ∈ xs := by
        by_cases hh : 32419 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 32419 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit0_1
      exact hs cyckept0_2
  have pathomit0_3 : 34326 ∉ xs := by
    intro hx
    exact clash1907 attach0 hx
  have pathkept0_3 : 34325 ∈ xs := by
    by_cases hh : 34325 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34325 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit0_3
  have attach1 : 31225 ∈ xs := by
    by_cases hs : 31225 ∈ xs
    · exact hs
    · exfalso
      have cyckept1_0 : 31224 ∈ xs := by
        by_cases hh : 31224 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 31224 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh hs
      have cycomit1_0 : 15612 ∉ xs := by
        intro hx
        exact clash1301 cyckept1_0 hx
      have cyckept1_1 : 15613 ∈ xs := by
        by_cases hh : 15613 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 15612 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit1_0 hh
      have cycomit1_1 : 31226 ∉ xs := by
        intro hx
        exact clash1201 cyckept1_1 hx
      have cyckept1_2 : 31225 ∈ xs := by
        by_cases hh : 31225 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 31225 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit1_1
      exact hs cyckept1_2
  have pathomit1_3 : 33723 ∉ xs := by
    intro hx
    exact clash1249 attach1 hx
  have pathkept1_3 : 33722 ∈ xs := by
    by_cases hh : 33722 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33722 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit1_3
  have pathomit1_4 : 36316 ∉ xs := by
    intro hx
    exact clash1297 pathkept1_3 hx
  have pathkept1_4 : 36317 ∈ xs := by
    by_cases hh : 36317 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 36316 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ pathomit1_4 hh
  have pathomit1_5 : 31580 ∉ xs := by
    intro hx
    exact clash1579 pathkept1_4 hx
  have pathkept1_5 : 31579 ∈ xs := by
    by_cases hh : 31579 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31579 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit1_5
  have attach2 : 15829 ∈ xs := by
    by_cases hs : 15829 ∈ xs
    · exact hs
    · exfalso
      have cyckept2_0 : 15828 ∈ xs := by
        by_cases hh : 15828 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 15828 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh hs
      have cycomit2_0 : 14509 ∉ xs := by
        intro hx
        exact clash1319 cyckept2_0 hx
      have cyckept2_1 : 14510 ∈ xs := by
        by_cases hh : 14510 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 14509 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit2_0 hh
      have cycomit2_1 : 17412 ∉ xs := by
        intro hx
        exact clash1451 cyckept2_1 hx
      have cyckept2_2 : 17413 ∈ xs := by
        by_cases hh : 17413 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 17412 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit2_1 hh
      have cycomit2_2 : 15830 ∉ xs := by
        intro hx
        exact clash1583 cyckept2_2 hx
      have cyckept2_3 : 15829 ∈ xs := by
        by_cases hh : 15829 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 15829 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit2_2
      exact hs cyckept2_3
  have pathomit2_4 : 28780 ∉ xs := by
    intro hx
    exact clash1439 attach2 hx
  have pathkept2_4 : 28781 ∈ xs := by
    by_cases hh : 28781 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28780 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ pathomit2_4 hh
  have pathomit2_5 : 32167 ∉ xs := by
    intro hx
    exact clash1693 pathkept2_4 hx
  have pathkept2_5 : 32166 ∈ xs := by
    by_cases hh : 32166 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 32166 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit2_5
  have pathomit2_6 : 33953 ∉ xs := by
    intro hx
    exact clash1787 pathkept2_5 hx
  have pathkept2_6 : 33952 ∈ xs := by
    by_cases hh : 33952 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33952 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit2_6
  have pathomit2_7 : 23342 ∉ xs := by
    intro hx
    exact clash1061 pathkept2_6 hx
  have pathkept2_7 : 23341 ∈ xs := by
    by_cases hh : 23341 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 23341 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit2_7
  have attach3 : 20892 ∈ xs := by
    by_cases hs : 20892 ∈ xs
    · exact hs
    · exfalso
      have cyckept3_0 : 20891 ∈ xs := by
        by_cases hh : 20891 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 20891 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh hs
      have cycomit3_0 : 14463 ∉ xs := by
        intro hx
        exact clash1607 cyckept3_0 hx
      have cyckept3_1 : 14462 ∈ xs := by
        by_cases hh : 14462 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 14462 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit3_0
      have cycomit3_1 : 26858 ∉ xs := by
        intro hx
        exact clash1033 cyckept3_1 hx
      have cyckept3_2 : 26859 ∈ xs := by
        by_cases hh : 26859 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 26858 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit3_1 hh
      have cycomit3_2 : 28138 ∉ xs := by
        intro hx
        exact clash1279 cyckept3_2 hx
      have cyckept3_3 : 28139 ∈ xs := by
        by_cases hh : 28139 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 28138 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit3_2 hh
      have cycomit3_3 : 32582 ∉ xs := by
        intro hx
        exact clash1481 cyckept3_3 hx
      have cyckept3_4 : 32581 ∈ xs := by
        by_cases hh : 32581 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 32581 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit3_3
      have cycomit3_4 : 17867 ∉ xs := by
        intro hx
        exact clash1051 cyckept3_4 hx
      have cyckept3_5 : 17868 ∈ xs := by
        by_cases hh : 17868 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 17867 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit3_4 hh
      have cycomit3_5 : 19357 ∉ xs := by
        intro hx
        exact clash1489 cyckept3_5 hx
      have cyckept3_6 : 19356 ∈ xs := by
        by_cases hh : 19356 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 19356 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit3_5
      have cycomit3_6 : 25808 ∉ xs := by
        intro hx
        exact clash1613 cyckept3_6 hx
      have cyckept3_7 : 25809 ∈ xs := by
        by_cases hh : 25809 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 25808 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit3_6 hh
      have cycomit3_7 : 20893 ∉ xs := by
        intro hx
        exact clash1229 cyckept3_7 hx
      have cyckept3_8 : 20892 ∈ xs := by
        by_cases hh : 20892 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 20892 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit3_7
      exact hs cyckept3_8
  have pathomit3_9 : 26115 ∉ xs := by
    intro hx
    exact clash1741 attach3 hx
  have pathkept3_9 : 26114 ∈ xs := by
    by_cases hh : 26114 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 26114 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit3_9
  have pathomit3_10 : 33236 ∉ xs := by
    intro hx
    exact clash1187 pathkept3_9 hx
  have pathkept3_10 : 33237 ∈ xs := by
    by_cases hh : 33237 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 33236 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ pathomit3_10 hh
  have pathomit3_11 : 35699 ∉ xs := by
    intro hx
    exact clash1231 pathkept3_10 hx
  have pathkept3_11 : 35698 ∈ xs := by
    by_cases hh : 35698 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 35698 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit3_11
  have attach4 : 22666 ∈ xs := by
    by_cases hs : 22666 ∈ xs
    · exact hs
    · exfalso
      have cyckept4_0 : 22665 ∈ xs := by
        by_cases hh : 22665 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 22665 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh hs
      have cycomit4_0 : 19643 ∉ xs := by
        intro hx
        exact clash1511 cyckept4_0 hx
      have cyckept4_1 : 19644 ∈ xs := by
        by_cases hh : 19644 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 19643 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit4_0 hh
      have cycomit4_1 : 32740 ∉ xs := by
        intro hx
        exact clash1637 cyckept4_1 hx
      have cyckept4_2 : 32739 ∈ xs := by
        by_cases hh : 32739 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 32739 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit4_1
      have cycomit4_2 : 24944 ∉ xs := by
        intro hx
        exact clash1559 cyckept4_2 hx
      have cyckept4_3 : 24945 ∈ xs := by
        by_cases hh : 24945 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 24944 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit4_2 hh
      have cycomit4_3 : 14967 ∉ xs := by
        intro hx
        exact clash1663 cyckept4_3 hx
      have cyckept4_4 : 14966 ∈ xs := by
        by_cases hh : 14966 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 14966 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit4_3
      have cycomit4_4 : 33139 ∉ xs := by
        intro hx
        exact clash1069 cyckept4_4 hx
      have cyckept4_5 : 33140 ∈ xs := by
        by_cases hh : 33140 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 33139 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ cycomit4_4 hh
      have cycomit4_5 : 29826 ∉ xs := by
        intro hx
        exact clash1657 cyckept4_5 hx
      have cyckept4_6 : 29825 ∈ xs := by
        by_cases hh : 29825 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 29825 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit4_5
      have cycomit4_6 : 22667 ∉ xs := by
        intro hx
        exact clash1193 cyckept4_6 hx
      have cyckept4_7 : 22666 ∈ xs := by
        by_cases hh : 22666 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 22666 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh cycomit4_6
      exact hs cyckept4_7
  have pathomit4_8 : 30761 ∉ xs := by
    intro hx
    exact clash1619 attach4 hx
  have pathkept4_8 : 30762 ∈ xs := by
    by_cases hh : 30762 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 30761 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ pathomit4_8 hh
  have pathomit4_9 : 27344 ∉ xs := by
    intro hx
    exact clash1709 pathkept4_8 hx
  have pathkept4_9 : 27345 ∈ xs := by
    by_cases hh : 27345 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 27344 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ pathomit4_9 hh
  have pathomit4_10 : 34637 ∉ xs := by
    intro hx
    exact clash1823 pathkept4_9 hx
  have pathkept4_10 : 34636 ∈ xs := by
    by_cases hh : 34636 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34636 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit4_10
  have pathomit4_11 : 32162 ∉ xs := by
    intro hx
    exact clash1237 pathkept4_10 hx
  have pathkept4_11 : 32161 ∈ xs := by
    by_cases hh : 32161 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 32161 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit4_11
  have pathomit4_12 : 28834 ∉ xs := by
    intro hx
    exact clash1109 pathkept4_11 hx
  have pathkept4_12 : 28833 ∈ xs := by
    by_cases hh : 28833 ∈ xs
    · exact hh
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28833 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh pathomit4_12
  have center_clash : 34325 ∈ xs → 31579 ∈ xs → 23341 ∈ xs → 35698 ∈ xs → 28833 ∈ xs → False := by
    intro h25 h23 h17 h26 h21
    apply forbidden_request_enum 1373 26771144400 [9, 19, 25, 23, 17, 26, 21] (List.range' 9 18) (by decide +kernel) ck_center_clash _ row1373.1 row1373.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1373 9 (by decide)).2 pin12357
    · exact (confined_row_mem_iff xs 1373 19 (by decide)).2 pin26087
    · exact (confined_row_mem_iff xs 1373 25 (by decide)).2 h25
    · exact (confined_row_mem_iff xs 1373 23 (by decide)).2 h23
    · exact (confined_row_mem_iff xs 1373 17 (by decide)).2 h17
    · exact (confined_row_mem_iff xs 1373 26 (by decide)).2 h26
    · exact (confined_row_mem_iff xs 1373 21 (by decide)).2 h21
  exact center_clash pathkept0_3 pathkept1_5 pathkept2_7 pathkept3_11 pathkept4_12
#print axioms rank5_wider_box
end Erdos287
