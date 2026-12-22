module
public import RosaBox
public import RequestEnumerate
public import CompactPrime
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

private theorem rank3Prime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2, 2, 2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime11 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime89 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2, 179] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime179 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime719 : IsPrimeNat 719 :=
  primeNatOfCompact 719 11 10 [2, 359] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime359 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1439 : IsPrimeNat 1439 :=
  primeNatOfCompact 1439 7 11 [2, 719] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime719 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2, 2, 2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1583 : IsPrimeNat 1583 :=
  primeNatOfCompact 1583 5 11 [2, 7, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime113 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1511 : IsPrimeNat 1511 :=
  primeNatOfCompact 1511 11 11 [2, 5, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime151 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2, 2, 2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1559 : IsPrimeNat 1559 :=
  primeNatOfCompact 1559 19 11 [2, 19, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime19 ((PrimeFactors.cons rank3Prime41 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1481 : IsPrimeNat 1481 :=
  primeNatOfCompact 1481 3 11 [2, 2, 2, 5, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime37 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime683 : IsPrimeNat 683 :=
  primeNatOfCompact 683 5 10 [2, 11, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime11 ((PrimeFactors.cons rank3Prime31 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1367 : IsPrimeNat 1367 :=
  primeNatOfCompact 1367 5 11 [2, 683] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime683 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime11 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime23 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1693 : IsPrimeNat 1693 :=
  primeNatOfCompact 1693 2 11 [2, 2, 3, 3, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime47 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1847 : IsPrimeNat 1847 :=
  primeNatOfCompact 1847 5 11 [2, 13, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime13 ((PrimeFactors.cons rank3Prime71 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2, 2, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime43 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1039 : IsPrimeNat 1039 :=
  primeNatOfCompact 1039 3 11 [2, 3, 173] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime173 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime29 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1889 : IsPrimeNat 1889 :=
  primeNatOfCompact 1889 3 11 [2, 2, 2, 2, 2, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime59 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2, 2, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime37 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1193 : IsPrimeNat 1193 :=
  primeNatOfCompact 1193 3 11 [2, 2, 2, 149] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime149 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1657 : IsPrimeNat 1657 :=
  primeNatOfCompact 1657 11 11 [2, 2, 2, 3, 3, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime23 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1069 : IsPrimeNat 1069 :=
  primeNatOfCompact 1069 6 11 [2, 2, 3, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime89 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2, 2, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime9091 : IsPrimeNat 9091 :=
  primeNatOfCompact 9091 3 14 [2, 3, 3, 5, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime101 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime18701 : IsPrimeNat 18701 :=
  primeNatOfCompact 18701 2 15 [2, 2, 5, 5, 11, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime11 ((PrimeFactors.cons rank3Prime17 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime3221 : IsPrimeNat 3221 :=
  primeNatOfCompact 3221 10 12 [2, 2, 5, 7, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2, 2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1753 : IsPrimeNat 1753 :=
  primeNatOfCompact 1753 7 11 [2, 2, 2, 3, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime73 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime7013 : IsPrimeNat 7013 :=
  primeNatOfCompact 7013 2 13 [2, 2, 1753] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime1753 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime7481 : IsPrimeNat 7481 :=
  primeNatOfCompact 7481 6 13 [2, 2, 2, 5, 11, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime11 ((PrimeFactors.cons rank3Prime17 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime9871 : IsPrimeNat 9871 :=
  primeNatOfCompact 9871 3 14 [2, 3, 5, 7, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime47 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime487 : IsPrimeNat 487 :=
  primeNatOfCompact 487 3 9 [2, 3, 3, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime7793 : IsPrimeNat 7793 :=
  primeNatOfCompact 7793 3 13 [2, 2, 2, 2, 487] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime487 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime3037 : IsPrimeNat 3037 :=
  primeNatOfCompact 3037 2 12 [2, 2, 3, 11, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime11 ((PrimeFactors.cons rank3Prime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime10909 : IsPrimeNat 10909 :=
  primeNatOfCompact 10909 2 14 [2, 2, 3, 3, 3, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime101 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime883 : IsPrimeNat 883 :=
  primeNatOfCompact 883 2 10 [2, 3, 3, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime8831 : IsPrimeNat 8831 :=
  primeNatOfCompact 8831 7 14 [2, 5, 883] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime883 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime17 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime19777 : IsPrimeNat 19777 :=
  primeNatOfCompact 19777 11 15 [2, 2, 2, 2, 2, 2, 3, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime103 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2, 3, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime7 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime509 : IsPrimeNat 509 :=
  primeNatOfCompact 509 2 9 [2, 2, 127] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime127 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime21379 : IsPrimeNat 21379 :=
  primeNatOfCompact 21379 2 15 [2, 3, 7, 509] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime509 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime41 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime83 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime8017 : IsPrimeNat 8017 :=
  primeNatOfCompact 8017 5 13 [2, 2, 2, 2, 3, 167] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime167 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime32069 : IsPrimeNat 32069 :=
  primeNatOfCompact 32069 2 15 [2, 2, 8017] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime8017 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2, 2, 3, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime19 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime2749 : IsPrimeNat 2749 :=
  primeNatOfCompact 2749 6 12 [2, 2, 3, 229] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime229 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime4409 : IsPrimeNat 4409 :=
  primeNatOfCompact 4409 3 13 [2, 2, 2, 19, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime19 ((PrimeFactors.cons rank3Prime29 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime8819 : IsPrimeNat 8819 :=
  primeNatOfCompact 8819 2 14 [2, 4409] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime4409 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime5701 : IsPrimeNat 5701 :=
  primeNatOfCompact 5701 2 13 [2, 2, 3, 5, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime19 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2, 2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime27793 : IsPrimeNat 27793 :=
  primeNatOfCompact 27793 5 15 [2, 2, 2, 2, 3, 3, 193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime193 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime25657 : IsPrimeNat 25657 :=
  primeNatOfCompact 25657 5 15 [2, 2, 2, 3, 1069] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime1069 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime5167 : IsPrimeNat 5167 :=
  primeNatOfCompact 5167 6 13 [2, 3, 3, 7, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime41 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime2423 : IsPrimeNat 2423 :=
  primeNatOfCompact 2423 5 12 [2, 7, 173] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime173 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime14431 : IsPrimeNat 14431 :=
  primeNatOfCompact 14431 3 14 [2, 3, 5, 13, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime13 ((PrimeFactors.cons rank3Prime37 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime38177 : IsPrimeNat 38177 :=
  primeNatOfCompact 38177 3 16 [2, 2, 2, 2, 2, 1193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime1193 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime17299 : IsPrimeNat 17299 :=
  primeNatOfCompact 17299 2 15 [2, 3, 3, 31, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime31 ((PrimeFactors.cons rank3Prime31 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime31019 : IsPrimeNat 31019 :=
  primeNatOfCompact 31019 2 15 [2, 13, 1193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime13 ((PrimeFactors.cons rank3Prime1193 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2, 2, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime3181 : IsPrimeNat 3181 :=
  primeNatOfCompact 3181 7 12 [2, 2, 3, 5, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime53 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime19087 : IsPrimeNat 19087 :=
  primeNatOfCompact 19087 19 15 [2, 3, 3181] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3181 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime10141 : IsPrimeNat 10141 :=
  primeNatOfCompact 10141 2 14 [2, 2, 3, 5, 13, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime13 ((PrimeFactors.cons rank3Prime13 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1063 : IsPrimeNat 1063 :=
  primeNatOfCompact 1063 3 11 [2, 3, 3, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime59 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime6379 : IsPrimeNat 6379 :=
  primeNatOfCompact 6379 2 13 [2, 3, 1063] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime1063 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime7177 : IsPrimeNat 7177 :=
  primeNatOfCompact 7177 10 13 [2, 2, 2, 3, 13, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime13 ((PrimeFactors.cons rank3Prime23 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime4253 : IsPrimeNat 4253 :=
  primeNatOfCompact 4253 2 13 [2, 2, 1063] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime1063 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime659 : IsPrimeNat 659 :=
  primeNatOfCompact 659 2 10 [2, 7, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime47 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime9227 : IsPrimeNat 9227 :=
  primeNatOfCompact 9227 2 14 [2, 7, 659] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime659 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime21871 : IsPrimeNat 21871 :=
  primeNatOfCompact 21871 6 15 [2, 3, 3, 3, 3, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 (PrimeFactors.nil)))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime19427 : IsPrimeNat 19427 :=
  primeNatOfCompact 19427 2 15 [2, 11, 883] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime11 ((PrimeFactors.cons rank3Prime883 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1151 : IsPrimeNat 1151 :=
  primeNatOfCompact 1151 17 11 [2, 5, 5, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime23 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime6907 : IsPrimeNat 6907 :=
  primeNatOfCompact 6907 2 13 [2, 3, 1151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime1151 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime20147 : IsPrimeNat 20147 :=
  primeNatOfCompact 20147 6 15 [2, 7, 1439] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime1439 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime4073 : IsPrimeNat 4073 :=
  primeNatOfCompact 4073 3 12 [2, 2, 2, 509] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime509 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime347 : IsPrimeNat 347 :=
  primeNatOfCompact 347 2 9 [2, 173] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime173 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime2777 : IsPrimeNat 2777 :=
  primeNatOfCompact 2777 3 12 [2, 2, 2, 347] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime347 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime2633 : IsPrimeNat 2633 :=
  primeNatOfCompact 2633 3 12 [2, 2, 2, 7, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime47 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime401 : IsPrimeNat 401 :=
  primeNatOfCompact 401 3 9 [2, 2, 2, 2, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime5 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime4813 : IsPrimeNat 4813 :=
  primeNatOfCompact 4813 2 13 [2, 2, 3, 401] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime401 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime4231 : IsPrimeNat 4231 :=
  primeNatOfCompact 4231 3 13 [2, 3, 3, 5, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime47 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime8059 : IsPrimeNat 8059 :=
  primeNatOfCompact 8059 3 13 [2, 3, 17, 79] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime17 ((PrimeFactors.cons rank3Prime79 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime10133 : IsPrimeNat 10133 :=
  primeNatOfCompact 10133 2 14 [2, 2, 17, 149] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime17 ((PrimeFactors.cons rank3Prime149 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime17929 : IsPrimeNat 17929 :=
  primeNatOfCompact 17929 11 15 [2, 2, 2, 3, 3, 3, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime83 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1429 : IsPrimeNat 1429 :=
  primeNatOfCompact 1429 6 11 [2, 2, 3, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime34297 : IsPrimeNat 34297 :=
  primeNatOfCompact 34297 5 16 [2, 2, 2, 3, 1429] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime1429 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime53 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime643 : IsPrimeNat 643 :=
  primeNatOfCompact 643 11 10 [2, 3, 107] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime107 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime10289 : IsPrimeNat 10289 :=
  primeNatOfCompact 10289 3 14 [2, 2, 2, 2, 643] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime643 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1451 : IsPrimeNat 1451 :=
  primeNatOfCompact 1451 2 11 [2, 5, 5, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime8707 : IsPrimeNat 8707 :=
  primeNatOfCompact 8707 5 14 [2, 3, 1451] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime1451 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime419 : IsPrimeNat 419 :=
  primeNatOfCompact 419 2 9 [2, 11, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime11 ((PrimeFactors.cons rank3Prime19 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime28493 : IsPrimeNat 28493 :=
  primeNatOfCompact 28493 2 15 [2, 2, 17, 419] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime17 ((PrimeFactors.cons rank3Prime419 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2, 2, 2, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime7457 : IsPrimeNat 7457 :=
  primeNatOfCompact 7457 3 13 [2, 2, 2, 2, 2, 233] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime233 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime1933 : IsPrimeNat 1933 :=
  primeNatOfCompact 1933 5 11 [2, 2, 3, 7, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime23197 : IsPrimeNat 23197 :=
  primeNatOfCompact 23197 2 15 [2, 2, 3, 1933] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime1933 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime16931 : IsPrimeNat 16931 :=
  primeNatOfCompact 16931 2 15 [2, 5, 1693] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime1693 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime9311 : IsPrimeNat 9311 :=
  primeNatOfCompact 9311 7 14 [2, 5, 7, 7, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2, 2, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime7 ((PrimeFactors.cons rank3Prime7 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime9851 : IsPrimeNat 9851 :=
  primeNatOfCompact 9851 2 14 [2, 5, 5, 197] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime5 ((PrimeFactors.cons rank3Prime197 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem rank3Prime30223 : IsPrimeNat 30223 :=
  primeNatOfCompact 30223 3 15 [2, 3, 3, 23, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime3 ((PrimeFactors.cons rank3Prime23 ((PrimeFactors.cons rank3Prime73 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ck19427_2 : (requestSums 19427 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck6907_5 : (requestSums 6907 60 [5] (List.range' 3 3)).contains 0 = false := by decide +kernel
private theorem ck20147_1 : (requestSums 20147 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck10289_2 : (requestSums 10289 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck8707_2 : (requestSums 8707 12 [2] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck28493_1 : (requestSums 28493 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck4231_5 : (requestSums 4231 2520 [5] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck7177_4 : (requestSums 7177 60 [4] (List.range' 3 3)).contains 0 = false := by decide +kernel
private theorem ck8059_3 : (requestSums 8059 12 [3] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck10133_2 : (requestSums 10133 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck17929_2 : (requestSums 17929 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck34297_1 : (requestSums 34297 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck4073_4 : (requestSums 4073 2520 [4] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck2777_8 : (requestSums 2777 360360 [8] (List.range' 6 9)).contains 0 = false := by decide +kernel
private theorem ck2633_9 : (requestSums 2633 360360 [9] (List.range' 6 10)).contains 0 = false := by decide +kernel
private theorem ck4813_4 : (requestSums 4813 840 [4] (List.range' 3 6)).contains 0 = false := by decide +kernel
private theorem ck6379_3 : (requestSums 6379 60 [3] (List.range' 3 4)).contains 0 = false := by decide +kernel
private theorem ck4253_9 : (requestSums 4253 2520 [9] (List.range' 4 6)).contains 0 = false := by decide +kernel
private theorem ck9227_4 : (requestSums 9227 12 [4] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck21871_1 : (requestSums 21871 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck16931_1 : (requestSums 16931 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck9311_2 : (requestSums 9311 12 [2] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck9851_3 : (requestSums 9851 12 [3] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck9091_4 : (requestSums 9091 12 [4] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck18701_1 : (requestSums 18701 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck3221_10 : (requestSums 3221 27720 [10] (List.range' 5 8)).contains 0 = false := by decide +kernel
private theorem ck7013_4 : (requestSums 7013 60 [4] (List.range' 3 3)).contains 0 = false := by decide +kernel
private theorem ck7481_5 : (requestSums 7481 60 [5] (List.range' 2 4)).contains 0 = false := by decide +kernel
private theorem ck9871_2 : (requestSums 9871 12 [2] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck7793_2 : (requestSums 7793 60 [2] (List.range' 2 4)).contains 0 = false := by decide +kernel
private theorem ck3037_13 : (requestSums 3037 360360 [13] (List.range' 5 9)).contains 0 = false := by decide +kernel
private theorem ck10909_2 : (requestSums 10909 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck8831_2 : (requestSums 8831 12 [2] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck30223_1 : (requestSums 30223 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck38177_1 : (requestSums 38177 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck17299_2 : (requestSums 17299 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck31019_1 : (requestSums 31019 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck19087_1 : (requestSums 19087 2 [1] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck10141_2 : (requestSums 10141 6 [2] (List.range' 2 2)).contains 0 = false := by decide +kernel
private theorem ck7457_2 : (requestSums 7457 60 [2] (List.range' 2 4)).contains 0 = false := by decide +kernel
private theorem ck23197_1 : (requestSums 23197 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck19777_2 : (requestSums 19777 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck21379_1 : (requestSums 21379 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck32069_1 : (requestSums 32069 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck2749_7 : (requestSums 2749 360360 [7] (List.range' 6 9)).contains 0 = false := by decide +kernel
private theorem ck8819_4 : (requestSums 8819 12 [4] (List.range' 2 3)).contains 0 = false := by decide +kernel
private theorem ck5701_3 : (requestSums 5701 420 [3] (List.range' 3 5)).contains 0 = false := by decide +kernel
private theorem ck27793_1 : (requestSums 27793 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck25657_1 : (requestSums 25657 1 [1] (List.range' 1 1)).contains 0 = false := by decide +kernel
private theorem ck5167_6 : (requestSums 5167 420 [6] (List.range' 3 5)).contains 0 = false := by decide +kernel
private theorem ck2423_15 : (requestSums 2423 720720 [15] (List.range' 6 11)).contains 0 = false := by decide +kernel
private theorem ck14431_2 : (requestSums 14431 2 [2] (List.range' 1 2)).contains 0 = false := by decide +kernel
private theorem ck_clash1583 : (requestSums 1583 26771144400 [13, 11, 18, 10, 21] (List.range' 10 16)).contains 0 = false := by decide +kernel
private theorem ck_clash1511 : (requestSums 1511 26771144400 [14, 19, 16, 22, 20] (List.range' 10 17)).contains 0 = false := by decide +kernel
private theorem ck_clash1559 : (requestSums 1559 26771144400 [13, 23, 22, 12, 19] (List.range' 10 16)).contains 0 = false := by decide +kernel
private theorem ck_clash1481 : (requestSums 1481 80313433200 [11, 15, 16, 13, 20, 12] (List.range' 10 18)).contains 0 = false := by decide +kernel
private theorem ck_clash1367 : (requestSums 1367 2329089562800 [14, 21, 28, 27, 16, 13, 20] (List.range' 11 19)).contains 0 = false := by decide +kernel
private theorem ck_clash1693 : (requestSums 1693 5354228880 [10, 11, 17, 12] (List.range' 9 15)).contains 0 = false := by decide +kernel
private theorem ck_clash1847 : (requestSums 1847 232792560 [16, 11, 9] (List.range' 8 14)).contains 0 = false := by decide +kernel
private theorem ck_clash1039 : (requestSums 1039 5342931457063200 [35, 18, 31, 27, 36, 19, 15, 38, 21, 17, 16, 20] (List.range' 14 25)).contains 0 = false := by decide +kernel
private theorem ck_clash1889 : (requestSums 1889 232792560 [16, 11, 12] (List.range' 8 14)).contains 0 = false := by decide +kernel
private theorem ck_clash1193 : (requestSums 1193 144403552893600 [32, 29, 26, 16, 27, 17, 19, 25] (List.range' 13 21)).contains 0 = false := by decide +kernel
private theorem ck_clash1657 : (requestSums 1657 5354228880 [9, 14, 18, 20] (List.range' 9 16)).contains 0 = false := by decide +kernel
private theorem ck_clash1069 : (requestSums 1069 5342931457063200 [37, 20, 30, 18, 33, 16, 26, 24, 29, 34, 27, 31, 35] (List.range' 14 24)).contains 0 = false := by decide +kernel
private theorem ck_center11_13_20 : (requestSums 1439 80313433200 [27, 24, 14, 11, 13, 20] (List.range' 11 17)).contains 0 = false := by decide +kernel
private theorem ck_center11_13_26 : (requestSums 1439 80313433200 [27, 24, 14, 11, 13, 26] (List.range' 11 17)).contains 0 = false := by decide +kernel
private theorem ck_center11_19_20 : (requestSums 1439 80313433200 [27, 24, 14, 11, 19, 20] (List.range' 11 17)).contains 0 = false := by decide +kernel
private theorem ck_center11_19_26 : (requestSums 1439 80313433200 [27, 24, 14, 11, 19, 26] (List.range' 11 17)).contains 0 = false := by decide +kernel
private theorem ck_center21_13_20 : (requestSums 1439 80313433200 [27, 24, 14, 21, 13, 20] (List.range' 11 17)).contains 0 = false := by decide +kernel
private theorem ck_center21_13_26 : (requestSums 1439 80313433200 [27, 24, 14, 21, 13, 26] (List.range' 11 17)).contains 0 = false := by decide +kernel
private theorem ck_center21_19_20 : (requestSums 1439 80313433200 [27, 24, 14, 21, 19, 20] (List.range' 11 17)).contains 0 = false := by decide +kernel
private theorem ck_center21_19_26 : (requestSums 1439 80313433200 [27, 24, 14, 21, 19, 26] (List.range' 11 17)).contains 0 = false := by decide +kernel

theorem rank3_wider_box (xs : List Nat)
    (hg : smallGaps xs) (hlo : ∀ d ∈ xs, 14391 ≤ d) (hhi : ∀ d ∈ xs, d ≤ 40291)
    (hl : ∃ d ∈ xs, d ≤ 14913) (hr : ∃ d ∈ xs, 39554 ≤ d)
    (he : numer xs = denom xs) : False := by
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo d hd; omega
  have cover (p a K : Nat) (hpa : p*(a-1) < 14391) (hpk : 40291 < p*(a+K)) (hp' : 0 < p)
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
  trace "arithmetic declarations passed"
  have row1439 := confined_row_choices 1439 80313433200 11 17 xs rank3Prime1439.1 rank3Prime1439.2 hg hp he
    (cover 1439 11 17 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1583 := confined_row_choices 1583 26771144400 10 16 xs rank3Prime1583.1 rank3Prime1583.2 hg hp he
    (cover 1583 10 16 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1511 := confined_row_choices 1511 26771144400 10 17 xs rank3Prime1511.1 rank3Prime1511.2 hg hp he
    (cover 1511 10 17 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1559 := confined_row_choices 1559 26771144400 10 16 xs rank3Prime1559.1 rank3Prime1559.2 hg hp he
    (cover 1559 10 16 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1481 := confined_row_choices 1481 80313433200 10 18 xs rank3Prime1481.1 rank3Prime1481.2 hg hp he
    (cover 1481 10 18 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1367 := confined_row_choices 1367 2329089562800 11 19 xs rank3Prime1367.1 rank3Prime1367.2 hg hp he
    (cover 1367 11 19 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1693 := confined_row_choices 1693 5354228880 9 15 xs rank3Prime1693.1 rank3Prime1693.2 hg hp he
    (cover 1693 9 15 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1847 := confined_row_choices 1847 232792560 8 14 xs rank3Prime1847.1 rank3Prime1847.2 hg hp he
    (cover 1847 8 14 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1039 := confined_row_choices 1039 5342931457063200 14 25 xs rank3Prime1039.1 rank3Prime1039.2 hg hp he
    (cover 1039 14 25 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1889 := confined_row_choices 1889 232792560 8 14 xs rank3Prime1889.1 rank3Prime1889.2 hg hp he
    (cover 1889 8 14 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1193 := confined_row_choices 1193 144403552893600 13 21 xs rank3Prime1193.1 rank3Prime1193.2 hg hp he
    (cover 1193 13 21 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1657 := confined_row_choices 1657 5354228880 9 16 xs rank3Prime1657.1 rank3Prime1657.2 hg hp he
    (cover 1657 9 16 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row1069 := confined_row_choices 1069 5342931457063200 14 24 xs rank3Prime1069.1 rank3Prime1069.2 hg hp he
    (cover 1069 14 24 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9091 := confined_row_choices 9091 12 2 3 xs rank3Prime9091.1 rank3Prime9091.2 hg hp he
    (cover 9091 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row18701 := confined_row_choices 18701 2 1 2 xs rank3Prime18701.1 rank3Prime18701.2 hg hp he
    (cover 18701 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3221 := confined_row_choices 3221 27720 5 8 xs rank3Prime3221.1 rank3Prime3221.2 hg hp he
    (cover 3221 5 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row7013 := confined_row_choices 7013 60 3 3 xs rank3Prime7013.1 rank3Prime7013.2 hg hp he
    (cover 7013 3 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row7481 := confined_row_choices 7481 60 2 4 xs rank3Prime7481.1 rank3Prime7481.2 hg hp he
    (cover 7481 2 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9871 := confined_row_choices 9871 12 2 3 xs rank3Prime9871.1 rank3Prime9871.2 hg hp he
    (cover 9871 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row7793 := confined_row_choices 7793 60 2 4 xs rank3Prime7793.1 rank3Prime7793.2 hg hp he
    (cover 7793 2 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row3037 := confined_row_choices 3037 360360 5 9 xs rank3Prime3037.1 rank3Prime3037.2 hg hp he
    (cover 3037 5 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row10909 := confined_row_choices 10909 6 2 2 xs rank3Prime10909.1 rank3Prime10909.2 hg hp he
    (cover 10909 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8831 := confined_row_choices 8831 12 2 3 xs rank3Prime8831.1 rank3Prime8831.2 hg hp he
    (cover 8831 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row19777 := confined_row_choices 19777 2 1 2 xs rank3Prime19777.1 rank3Prime19777.2 hg hp he
    (cover 19777 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row21379 := confined_row_choices 21379 1 1 1 xs rank3Prime21379.1 rank3Prime21379.2 hg hp he
    (cover 21379 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row32069 := confined_row_choices 32069 1 1 1 xs rank3Prime32069.1 rank3Prime32069.2 hg hp he
    (cover 32069 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2749 := confined_row_choices 2749 360360 6 9 xs rank3Prime2749.1 rank3Prime2749.2 hg hp he
    (cover 2749 6 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8819 := confined_row_choices 8819 12 2 3 xs rank3Prime8819.1 rank3Prime8819.2 hg hp he
    (cover 8819 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row5701 := confined_row_choices 5701 420 3 5 xs rank3Prime5701.1 rank3Prime5701.2 hg hp he
    (cover 5701 3 5 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row27793 := confined_row_choices 27793 1 1 1 xs rank3Prime27793.1 rank3Prime27793.2 hg hp he
    (cover 27793 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row25657 := confined_row_choices 25657 1 1 1 xs rank3Prime25657.1 rank3Prime25657.2 hg hp he
    (cover 25657 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row5167 := confined_row_choices 5167 420 3 5 xs rank3Prime5167.1 rank3Prime5167.2 hg hp he
    (cover 5167 3 5 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2423 := confined_row_choices 2423 720720 6 11 xs rank3Prime2423.1 rank3Prime2423.2 hg hp he
    (cover 2423 6 11 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row14431 := confined_row_choices 14431 2 1 2 xs rank3Prime14431.1 rank3Prime14431.2 hg hp he
    (cover 14431 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row38177 := confined_row_choices 38177 1 1 1 xs rank3Prime38177.1 rank3Prime38177.2 hg hp he
    (cover 38177 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row17299 := confined_row_choices 17299 2 1 2 xs rank3Prime17299.1 rank3Prime17299.2 hg hp he
    (cover 17299 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row31019 := confined_row_choices 31019 1 1 1 xs rank3Prime31019.1 rank3Prime31019.2 hg hp he
    (cover 31019 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row19087 := confined_row_choices 19087 2 1 2 xs rank3Prime19087.1 rank3Prime19087.2 hg hp he
    (cover 19087 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row10141 := confined_row_choices 10141 6 2 2 xs rank3Prime10141.1 rank3Prime10141.2 hg hp he
    (cover 10141 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6379 := confined_row_choices 6379 60 3 4 xs rank3Prime6379.1 rank3Prime6379.2 hg hp he
    (cover 6379 3 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row7177 := confined_row_choices 7177 60 3 3 xs rank3Prime7177.1 rank3Prime7177.2 hg hp he
    (cover 7177 3 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4253 := confined_row_choices 4253 2520 4 6 xs rank3Prime4253.1 rank3Prime4253.2 hg hp he
    (cover 4253 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9227 := confined_row_choices 9227 12 2 3 xs rank3Prime9227.1 rank3Prime9227.2 hg hp he
    (cover 9227 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row21871 := confined_row_choices 21871 1 1 1 xs rank3Prime21871.1 rank3Prime21871.2 hg hp he
    (cover 21871 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row19427 := confined_row_choices 19427 2 1 2 xs rank3Prime19427.1 rank3Prime19427.2 hg hp he
    (cover 19427 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row6907 := confined_row_choices 6907 60 3 3 xs rank3Prime6907.1 rank3Prime6907.2 hg hp he
    (cover 6907 3 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row20147 := confined_row_choices 20147 1 1 1 xs rank3Prime20147.1 rank3Prime20147.2 hg hp he
    (cover 20147 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4073 := confined_row_choices 4073 2520 4 6 xs rank3Prime4073.1 rank3Prime4073.2 hg hp he
    (cover 4073 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2777 := confined_row_choices 2777 360360 6 9 xs rank3Prime2777.1 rank3Prime2777.2 hg hp he
    (cover 2777 6 9 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row2633 := confined_row_choices 2633 360360 6 10 xs rank3Prime2633.1 rank3Prime2633.2 hg hp he
    (cover 2633 6 10 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4813 := confined_row_choices 4813 840 3 6 xs rank3Prime4813.1 rank3Prime4813.2 hg hp he
    (cover 4813 3 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row4231 := confined_row_choices 4231 2520 4 6 xs rank3Prime4231.1 rank3Prime4231.2 hg hp he
    (cover 4231 4 6 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8059 := confined_row_choices 8059 12 2 3 xs rank3Prime8059.1 rank3Prime8059.2 hg hp he
    (cover 8059 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row10133 := confined_row_choices 10133 6 2 2 xs rank3Prime10133.1 rank3Prime10133.2 hg hp he
    (cover 10133 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row17929 := confined_row_choices 17929 2 1 2 xs rank3Prime17929.1 rank3Prime17929.2 hg hp he
    (cover 17929 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row34297 := confined_row_choices 34297 1 1 1 xs rank3Prime34297.1 rank3Prime34297.2 hg hp he
    (cover 34297 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row10289 := confined_row_choices 10289 6 2 2 xs rank3Prime10289.1 rank3Prime10289.2 hg hp he
    (cover 10289 2 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row8707 := confined_row_choices 8707 12 2 3 xs rank3Prime8707.1 rank3Prime8707.2 hg hp he
    (cover 8707 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row28493 := confined_row_choices 28493 1 1 1 xs rank3Prime28493.1 rank3Prime28493.2 hg hp he
    (cover 28493 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row7457 := confined_row_choices 7457 60 2 4 xs rank3Prime7457.1 rank3Prime7457.2 hg hp he
    (cover 7457 2 4 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row23197 := confined_row_choices 23197 1 1 1 xs rank3Prime23197.1 rank3Prime23197.2 hg hp he
    (cover 23197 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row16931 := confined_row_choices 16931 2 1 2 xs rank3Prime16931.1 rank3Prime16931.2 hg hp he
    (cover 16931 1 2 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9311 := confined_row_choices 9311 12 2 3 xs rank3Prime9311.1 rank3Prime9311.2 hg hp he
    (cover 9311 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row9851 := confined_row_choices 9851 12 2 3 xs rank3Prime9851.1 rank3Prime9851.2 hg hp he
    (cover 9851 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)
  have row30223 := confined_row_choices 30223 1 1 1 xs rank3Prime30223.1 rank3Prime30223.2 hg hp he
    (cover 30223 1 1 (by decide) (by decide) (by decide)) (by decide +kernel)
  trace "row declarations started"
  have omit38854 : 38854 ∉ xs := by
    intro hv
    apply forbidden_request_enum 19427 2 [2] (List.range' 1 2) (by decide +kernel) ck19427_2 _ row19427.1 row19427.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 19427 2 (by decide)).2 hv
  have pin38853 : 38853 ∈ xs := by
    by_cases hn : 38853 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 38853 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit38854
  have omit34535 : 34535 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6907 60 [5] (List.range' 3 3) (by decide +kernel) ck6907_5 _ row6907.1 row6907.2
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
  have omit20578 : 20578 ∉ xs := by
    intro hv
    apply forbidden_request_enum 10289 6 [2] (List.range' 2 2) (by decide +kernel) ck10289_2 _ row10289.1 row10289.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 10289 2 (by decide)).2 hv
  have pin20579 : 20579 ∈ xs := by
    by_cases hn : 20579 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20578 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit20578 hn
  have omit17414 : 17414 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8707 12 [2] (List.range' 2 3) (by decide +kernel) ck8707_2 _ row8707.1 row8707.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8707 2 (by decide)).2 hv
  have pin17413 : 17413 ∈ xs := by
    by_cases hn : 17413 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 17413 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit17414
  have omit28493 : 28493 ∉ xs := by
    intro hv
    apply forbidden_request_enum 28493 1 [1] (List.range' 1 1) (by decide +kernel) ck28493_1 _ row28493.1 row28493.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 28493 1 (by decide)).2 hv
  have pin28494 : 28494 ∈ xs := by
    by_cases hn : 28494 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28493 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28493 hn
  have omit21155 : 21155 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4231 2520 [5] (List.range' 4 6) (by decide +kernel) ck4231_5 _ row4231.1 row4231.2
    intro k hk _
    have e : k = 5 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4231 5 (by decide)).2 hv
  have pin21154 : 21154 ∈ xs := by
    by_cases hn : 21154 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 21154 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit21155
  have omit28708 : 28708 ∉ xs := by
    intro hv
    apply forbidden_request_enum 7177 60 [4] (List.range' 3 3) (by decide +kernel) ck7177_4 _ row7177.1 row7177.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 7177 4 (by decide)).2 hv
  have pin28709 : 28709 ∈ xs := by
    by_cases hn : 28709 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28708 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28708 hn
  have omit24177 : 24177 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8059 12 [3] (List.range' 2 3) (by decide +kernel) ck8059_3 _ row8059.1 row8059.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8059 3 (by decide)).2 hv
  have pin24176 : 24176 ∈ xs := by
    by_cases hn : 24176 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 24176 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit24177
  have omit20266 : 20266 ∉ xs := by
    intro hv
    apply forbidden_request_enum 10133 6 [2] (List.range' 2 2) (by decide +kernel) ck10133_2 _ row10133.1 row10133.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 10133 2 (by decide)).2 hv
  have pin20267 : 20267 ∈ xs := by
    by_cases hn : 20267 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 20266 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit20266 hn
  have omit35858 : 35858 ∉ xs := by
    intro hv
    apply forbidden_request_enum 17929 2 [2] (List.range' 1 2) (by decide +kernel) ck17929_2 _ row17929.1 row17929.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 17929 2 (by decide)).2 hv
  have pin35857 : 35857 ∈ xs := by
    by_cases hn : 35857 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 35857 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit35858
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
  have omit16292 : 16292 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4073 2520 [4] (List.range' 4 6) (by decide +kernel) ck4073_4 _ row4073.1 row4073.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4073 4 (by decide)).2 hv
  have pin16291 : 16291 ∈ xs := by
    by_cases hn : 16291 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16291 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit16292
  have omit22216 : 22216 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2777 360360 [8] (List.range' 6 9) (by decide +kernel) ck2777_8 _ row2777.1 row2777.2
    intro k hk _
    have e : k = 8 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2777 8 (by decide)).2 hv
  have pin22215 : 22215 ∈ xs := by
    by_cases hn : 22215 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 22215 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit22216
  have omit23697 : 23697 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2633 360360 [9] (List.range' 6 10) (by decide +kernel) ck2633_9 _ row2633.1 row2633.2
    intro k hk _
    have e : k = 9 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 2633 9 (by decide)).2 hv
  have pin23696 : 23696 ∈ xs := by
    by_cases hn : 23696 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 23696 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit23697
  have omit19252 : 19252 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4813 840 [4] (List.range' 3 6) (by decide +kernel) ck4813_4 _ row4813.1 row4813.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4813 4 (by decide)).2 hv
  have pin19253 : 19253 ∈ xs := by
    by_cases hn : 19253 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 19252 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit19252 hn
  have omit19137 : 19137 ∉ xs := by
    intro hv
    apply forbidden_request_enum 6379 60 [3] (List.range' 3 4) (by decide +kernel) ck6379_3 _ row6379.1 row6379.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 6379 3 (by decide)).2 hv
  have pin19138 : 19138 ∈ xs := by
    by_cases hn : 19138 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 19137 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit19137 hn
  have omit28708 : 28708 ∉ xs := by
    intro hv
    apply forbidden_request_enum 7177 60 [4] (List.range' 3 3) (by decide +kernel) ck7177_4 _ row7177.1 row7177.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 7177 4 (by decide)).2 hv
  have pin28707 : 28707 ∈ xs := by
    by_cases hn : 28707 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28707 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit28708
  have omit38277 : 38277 ∉ xs := by
    intro hv
    apply forbidden_request_enum 4253 2520 [9] (List.range' 4 6) (by decide +kernel) ck4253_9 _ row4253.1 row4253.2
    intro k hk _
    have e : k = 9 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 4253 9 (by decide)).2 hv
  have pin38276 : 38276 ∈ xs := by
    by_cases hn : 38276 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 38276 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit38277
  have omit36908 : 36908 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9227 12 [4] (List.range' 2 3) (by decide +kernel) ck9227_4 _ row9227.1 row9227.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9227 4 (by decide)).2 hv
  have pin36909 : 36909 ∈ xs := by
    by_cases hn : 36909 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 36908 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit36908 hn
  have omit21871 : 21871 ∉ xs := by
    intro hv
    apply forbidden_request_enum 21871 1 [1] (List.range' 1 1) (by decide +kernel) ck21871_1 _ row21871.1 row21871.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 21871 1 (by decide)).2 hv
  have pin21872 : 21872 ∈ xs := by
    by_cases hn : 21872 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 21871 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit21871 hn
  have omit16931 : 16931 ∉ xs := by
    intro hv
    apply forbidden_request_enum 16931 2 [1] (List.range' 1 2) (by decide +kernel) ck16931_1 _ row16931.1 row16931.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 16931 1 (by decide)).2 hv
  have pin16930 : 16930 ∈ xs := by
    by_cases hn : 16930 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 16930 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit16931
  have omit18622 : 18622 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9311 12 [2] (List.range' 2 3) (by decide +kernel) ck9311_2 _ row9311.1 row9311.2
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
  have omit29553 : 29553 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9851 12 [3] (List.range' 2 3) (by decide +kernel) ck9851_3 _ row9851.1 row9851.2
    intro k hk _
    have e : k = 3 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9851 3 (by decide)).2 hv
  have pin29552 : 29552 ∈ xs := by
    by_cases hn : 29552 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 29552 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit29553
  have omit36364 : 36364 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9091 12 [4] (List.range' 2 3) (by decide +kernel) ck9091_4 _ row9091.1 row9091.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9091 4 (by decide)).2 hv
  have pin36365 : 36365 ∈ xs := by
    by_cases hn : 36365 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 36364 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit36364 hn
  have omit18701 : 18701 ∉ xs := by
    intro hv
    apply forbidden_request_enum 18701 2 [1] (List.range' 1 2) (by decide +kernel) ck18701_1 _ row18701.1 row18701.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 18701 1 (by decide)).2 hv
  have pin18702 : 18702 ∈ xs := by
    by_cases hn : 18702 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 18701 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit18701 hn
  have omit32210 : 32210 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3221 27720 [10] (List.range' 5 8) (by decide +kernel) ck3221_10 _ row3221.1 row3221.2
    intro k hk _
    have e : k = 10 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3221 10 (by decide)).2 hv
  have pin32209 : 32209 ∈ xs := by
    by_cases hn : 32209 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 32209 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit32210
  have omit28052 : 28052 ∉ xs := by
    intro hv
    apply forbidden_request_enum 7013 60 [4] (List.range' 3 3) (by decide +kernel) ck7013_4 _ row7013.1 row7013.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 7013 4 (by decide)).2 hv
  have pin28053 : 28053 ∈ xs := by
    by_cases hn : 28053 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 28052 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit28052 hn
  have omit37405 : 37405 ∉ xs := by
    intro hv
    apply forbidden_request_enum 7481 60 [5] (List.range' 2 4) (by decide +kernel) ck7481_5 _ row7481.1 row7481.2
    intro k hk _
    have e : k = 5 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 7481 5 (by decide)).2 hv
  have pin37404 : 37404 ∈ xs := by
    by_cases hn : 37404 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 37404 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit37405
  have omit19742 : 19742 ∉ xs := by
    intro hv
    apply forbidden_request_enum 9871 12 [2] (List.range' 2 3) (by decide +kernel) ck9871_2 _ row9871.1 row9871.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 9871 2 (by decide)).2 hv
  have pin19741 : 19741 ∈ xs := by
    by_cases hn : 19741 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 19741 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit19742
  have omit15586 : 15586 ∉ xs := by
    intro hv
    apply forbidden_request_enum 7793 60 [2] (List.range' 2 4) (by decide +kernel) ck7793_2 _ row7793.1 row7793.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 7793 2 (by decide)).2 hv
  have pin15585 : 15585 ∈ xs := by
    by_cases hn : 15585 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 15585 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit15586
  have omit39481 : 39481 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3037 360360 [13] (List.range' 5 9) (by decide +kernel) ck3037_13 _ row3037.1 row3037.2
    intro k hk _
    have e : k = 13 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3037 13 (by decide)).2 hv
  have pin39482 : 39482 ∈ xs := by
    by_cases hn : 39482 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 39481 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit39481 hn
  have omit21818 : 21818 ∉ xs := by
    intro hv
    apply forbidden_request_enum 10909 6 [2] (List.range' 2 2) (by decide +kernel) ck10909_2 _ row10909.1 row10909.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 10909 2 (by decide)).2 hv
  have pin21819 : 21819 ∈ xs := by
    by_cases hn : 21819 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 21818 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit21818 hn
  have omit17662 : 17662 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8831 12 [2] (List.range' 2 3) (by decide +kernel) ck8831_2 _ row8831.1 row8831.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8831 2 (by decide)).2 hv
  have pin17663 : 17663 ∈ xs := by
    by_cases hn : 17663 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 17662 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit17662 hn
  have omit30223 : 30223 ∉ xs := by
    intro hv
    apply forbidden_request_enum 30223 1 [1] (List.range' 1 1) (by decide +kernel) ck30223_1 _ row30223.1 row30223.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 30223 1 (by decide)).2 hv
  have pin30224 : 30224 ∈ xs := by
    by_cases hn : 30224 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 30223 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit30223 hn
  have omit38177 : 38177 ∉ xs := by
    intro hv
    apply forbidden_request_enum 38177 1 [1] (List.range' 1 1) (by decide +kernel) ck38177_1 _ row38177.1 row38177.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 38177 1 (by decide)).2 hv
  have pin38176 : 38176 ∈ xs := by
    by_cases hn : 38176 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 38176 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit38177
  have omit34598 : 34598 ∉ xs := by
    intro hv
    apply forbidden_request_enum 17299 2 [2] (List.range' 1 2) (by decide +kernel) ck17299_2 _ row17299.1 row17299.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 17299 2 (by decide)).2 hv
  have pin34597 : 34597 ∈ xs := by
    by_cases hn : 34597 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 34597 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit34598
  have omit31019 : 31019 ∉ xs := by
    intro hv
    apply forbidden_request_enum 31019 1 [1] (List.range' 1 1) (by decide +kernel) ck31019_1 _ row31019.1 row31019.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 31019 1 (by decide)).2 hv
  have pin31018 : 31018 ∈ xs := by
    by_cases hn : 31018 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 31018 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hn omit31019
  have omit19087 : 19087 ∉ xs := by
    intro hv
    apply forbidden_request_enum 19087 2 [1] (List.range' 1 2) (by decide +kernel) ck19087_1 _ row19087.1 row19087.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 19087 1 (by decide)).2 hv
  have pin19088 : 19088 ∈ xs := by
    by_cases hn : 19088 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 19087 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit19087 hn
  have omit32210 : 32210 ∉ xs := by
    intro hv
    apply forbidden_request_enum 3221 27720 [10] (List.range' 5 8) (by decide +kernel) ck3221_10 _ row3221.1 row3221.2
    intro k hk _
    have e : k = 10 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 3221 10 (by decide)).2 hv
  have pin32211 : 32211 ∈ xs := by
    by_cases hn : 32211 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 32210 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit32210 hn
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
  have omit14914 : 14914 ∉ xs := by
    intro hv
    apply forbidden_request_enum 7457 60 [2] (List.range' 2 4) (by decide +kernel) ck7457_2 _ row7457.1 row7457.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 7457 2 (by decide)).2 hv
  have pin14913 : 14913 ∈ xs := by
    by_cases hn : 14913 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 14913 hg ⟨l,hlm,by have : l ≠ 14913 := fun e => hn (e ▸ hlm); omega⟩ ⟨r,hrm,by omega⟩ hn omit14914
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
  have omit39554 : 39554 ∉ xs := by
    intro hv
    apply forbidden_request_enum 19777 2 [2] (List.range' 1 2) (by decide +kernel) ck19777_2 _ row19777.1 row19777.2
    intro k hk _
    have e : k = 2 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 19777 2 (by decide)).2 hv
  have pin39553 : 39553 ∈ xs := by
    by_cases hn : 39553 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 39553 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by have : r ≠ 39554 := fun e => omit39554 (e ▸ hrm); omega⟩ hn omit39554
  have omit21379 : 21379 ∉ xs := by
    intro hv
    apply forbidden_request_enum 21379 1 [1] (List.range' 1 1) (by decide +kernel) ck21379_1 _ row21379.1 row21379.2
    intro k hk _
    have e : k = 1 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 21379 1 (by decide)).2 hv
  have pin21380 : 21380 ∈ xs := by
    by_cases hn : 21380 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 21379 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit21379 hn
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
  have omit19243 : 19243 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2749 360360 [7] (List.range' 6 9) (by decide +kernel) ck2749_7 _ row2749.1 row2749.2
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
  have omit35276 : 35276 ∉ xs := by
    intro hv
    apply forbidden_request_enum 8819 12 [4] (List.range' 2 3) (by decide +kernel) ck8819_4 _ row8819.1 row8819.2
    intro k hk _
    have e : k = 4 := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs 8819 4 (by decide)).2 hv
  have pin35277 : 35277 ∈ xs := by
    by_cases hn : 35277 ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 35276 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omit35276 hn
  have omit17103 : 17103 ∉ xs := by
    intro hv
    apply forbidden_request_enum 5701 420 [3] (List.range' 3 5) (by decide +kernel) ck5701_3 _ row5701.1 row5701.2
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
  have omit36345 : 36345 ∉ xs := by
    intro hv
    apply forbidden_request_enum 2423 720720 [15] (List.range' 6 11) (by decide +kernel) ck2423_15 _ row2423.1 row2423.2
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
  trace "pins established"
  have clash1583 : 15830 ∈ xs → 33243 ∈ xs → False := by
    intro h10 h21
    apply forbidden_request_enum 1583 26771144400 [13, 11, 18, 10, 21] (List.range' 10 16) (by decide +kernel) ck_clash1583 _ row1583.1 row1583.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1583 13 (by decide)).2 pin20579
    · exact (confined_row_mem_iff xs 1583 11 (by decide)).2 pin17413
    · exact (confined_row_mem_iff xs 1583 18 (by decide)).2 pin28494
    · exact (confined_row_mem_iff xs 1583 10 (by decide)).2 h10
    · exact (confined_row_mem_iff xs 1583 21 (by decide)).2 h21
  have clash1511 : 33242 ∈ xs → 30220 ∈ xs → False := by
    intro h22 h20
    apply forbidden_request_enum 1511 26771144400 [14, 19, 16, 22, 20] (List.range' 10 17) (by decide +kernel) ck_clash1511 _ row1511.1 row1511.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1511 14 (by decide)).2 pin21154
    · exact (confined_row_mem_iff xs 1511 19 (by decide)).2 pin28709
    · exact (confined_row_mem_iff xs 1511 16 (by decide)).2 pin24176
    · exact (confined_row_mem_iff xs 1511 22 (by decide)).2 h22
    · exact (confined_row_mem_iff xs 1511 20 (by decide)).2 h20
  have clash1559 : 18708 ∈ xs → 29621 ∈ xs → False := by
    intro h12 h19
    apply forbidden_request_enum 1559 26771144400 [13, 23, 22, 12, 19] (List.range' 10 16) (by decide +kernel) ck_clash1559 _ row1559.1 row1559.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1559 13 (by decide)).2 pin20267
    · exact (confined_row_mem_iff xs 1559 23 (by decide)).2 pin35857
    · exact (confined_row_mem_iff xs 1559 22 (by decide)).2 pin34298
    · exact (confined_row_mem_iff xs 1559 12 (by decide)).2 h12
    · exact (confined_row_mem_iff xs 1559 19 (by decide)).2 h19
  have clash1481 : 29620 ∈ xs → 17772 ∈ xs → False := by
    intro h20 h12
    apply forbidden_request_enum 1481 80313433200 [11, 15, 16, 13, 20, 12] (List.range' 10 18) (by decide +kernel) ck_clash1481 _ row1481.1 row1481.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1481 11 (by decide)).2 pin16291
    · exact (confined_row_mem_iff xs 1481 15 (by decide)).2 pin22215
    · exact (confined_row_mem_iff xs 1481 16 (by decide)).2 pin23696
    · exact (confined_row_mem_iff xs 1481 13 (by decide)).2 pin19253
    · exact (confined_row_mem_iff xs 1481 20 (by decide)).2 h20
    · exact (confined_row_mem_iff xs 1481 12 (by decide)).2 h12
  have clash1367 : 17771 ∈ xs → 27340 ∈ xs → False := by
    intro h13 h20
    apply forbidden_request_enum 1367 2329089562800 [14, 21, 28, 27, 16, 13, 20] (List.range' 11 19) (by decide +kernel) ck_clash1367 _ row1367.1 row1367.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1367 14 (by decide)).2 pin19138
    · exact (confined_row_mem_iff xs 1367 21 (by decide)).2 pin28707
    · exact (confined_row_mem_iff xs 1367 28 (by decide)).2 pin38276
    · exact (confined_row_mem_iff xs 1367 27 (by decide)).2 pin36909
    · exact (confined_row_mem_iff xs 1367 16 (by decide)).2 pin21872
    · exact (confined_row_mem_iff xs 1367 13 (by decide)).2 h13
    · exact (confined_row_mem_iff xs 1367 20 (by decide)).2 h20
  have clash1693 : 28781 ∈ xs → 20316 ∈ xs → False := by
    intro h17 h12
    apply forbidden_request_enum 1693 5354228880 [10, 11, 17, 12] (List.range' 9 15) (by decide +kernel) ck_clash1693 _ row1693.1 row1693.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1693 10 (by decide)).2 pin16930
    · exact (confined_row_mem_iff xs 1693 11 (by decide)).2 pin18623
    · exact (confined_row_mem_iff xs 1693 17 (by decide)).2 h17
    · exact (confined_row_mem_iff xs 1693 12 (by decide)).2 h12
  have clash1847 : 20317 ∈ xs → 16623 ∈ xs → False := by
    intro h11 h9
    apply forbidden_request_enum 1847 232792560 [16, 11, 9] (List.range' 8 14) (by decide +kernel) ck_clash1847 _ row1847.1 row1847.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1847 16 (by decide)).2 pin29552
    · exact (confined_row_mem_iff xs 1847 11 (by decide)).2 h11
    · exact (confined_row_mem_iff xs 1847 9 (by decide)).2 h9
  have clash1039 : 16624 ∈ xs → 20780 ∈ xs → False := by
    intro h16 h20
    apply forbidden_request_enum 1039 5342931457063200 [35, 18, 31, 27, 36, 19, 15, 38, 21, 17, 16, 20] (List.range' 14 25) (by decide +kernel) ck_clash1039 _ row1039.1 row1039.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1039 35 (by decide)).2 pin36365
    · exact (confined_row_mem_iff xs 1039 18 (by decide)).2 pin18702
    · exact (confined_row_mem_iff xs 1039 31 (by decide)).2 pin32209
    · exact (confined_row_mem_iff xs 1039 27 (by decide)).2 pin28053
    · exact (confined_row_mem_iff xs 1039 36 (by decide)).2 pin37404
    · exact (confined_row_mem_iff xs 1039 19 (by decide)).2 pin19741
    · exact (confined_row_mem_iff xs 1039 15 (by decide)).2 pin15585
    · exact (confined_row_mem_iff xs 1039 38 (by decide)).2 pin39482
    · exact (confined_row_mem_iff xs 1039 21 (by decide)).2 pin21819
    · exact (confined_row_mem_iff xs 1039 17 (by decide)).2 pin17663
    · exact (confined_row_mem_iff xs 1039 16 (by decide)).2 h16
    · exact (confined_row_mem_iff xs 1039 20 (by decide)).2 h20
  have clash1889 : 20779 ∈ xs → 22668 ∈ xs → False := by
    intro h11 h12
    apply forbidden_request_enum 1889 232792560 [16, 11, 12] (List.range' 8 14) (by decide +kernel) ck_clash1889 _ row1889.1 row1889.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1889 16 (by decide)).2 pin30224
    · exact (confined_row_mem_iff xs 1889 11 (by decide)).2 h11
    · exact (confined_row_mem_iff xs 1889 12 (by decide)).2 h12
  have clash1193 : 22667 ∈ xs → 29825 ∈ xs → False := by
    intro h19 h25
    apply forbidden_request_enum 1193 144403552893600 [32, 29, 26, 16, 27, 17, 19, 25] (List.range' 13 21) (by decide +kernel) ck_clash1193 _ row1193.1 row1193.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1193 32 (by decide)).2 pin38176
    · exact (confined_row_mem_iff xs 1193 29 (by decide)).2 pin34597
    · exact (confined_row_mem_iff xs 1193 26 (by decide)).2 pin31018
    · exact (confined_row_mem_iff xs 1193 16 (by decide)).2 pin19088
    · exact (confined_row_mem_iff xs 1193 27 (by decide)).2 pin32211
    · exact (confined_row_mem_iff xs 1193 17 (by decide)).2 pin20281
    · exact (confined_row_mem_iff xs 1193 19 (by decide)).2 h19
    · exact (confined_row_mem_iff xs 1193 25 (by decide)).2 h25
  have clash1657 : 29826 ∈ xs → 33140 ∈ xs → False := by
    intro h18 h20
    apply forbidden_request_enum 1657 5354228880 [9, 14, 18, 20] (List.range' 9 16) (by decide +kernel) ck_clash1657 _ row1657.1 row1657.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1657 9 (by decide)).2 pin14913
    · exact (confined_row_mem_iff xs 1657 14 (by decide)).2 pin23198
    · exact (confined_row_mem_iff xs 1657 18 (by decide)).2 h18
    · exact (confined_row_mem_iff xs 1657 20 (by decide)).2 h20
  have clash1069 : 33139 ∈ xs → 37415 ∈ xs → False := by
    intro h31 h35
    apply forbidden_request_enum 1069 5342931457063200 [37, 20, 30, 18, 33, 16, 26, 24, 29, 34, 27, 31, 35] (List.range' 14 24) (by decide +kernel) ck_clash1069 _ row1069.1 row1069.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1069 37 (by decide)).2 pin39553
    · exact (confined_row_mem_iff xs 1069 20 (by decide)).2 pin21380
    · exact (confined_row_mem_iff xs 1069 30 (by decide)).2 pin32070
    · exact (confined_row_mem_iff xs 1069 18 (by decide)).2 pin19242
    · exact (confined_row_mem_iff xs 1069 33 (by decide)).2 pin35277
    · exact (confined_row_mem_iff xs 1069 16 (by decide)).2 pin17104
    · exact (confined_row_mem_iff xs 1069 26 (by decide)).2 pin27794
    · exact (confined_row_mem_iff xs 1069 24 (by decide)).2 pin25656
    · exact (confined_row_mem_iff xs 1069 29 (by decide)).2 pin31001
    · exact (confined_row_mem_iff xs 1069 34 (by decide)).2 pin36346
    · exact (confined_row_mem_iff xs 1069 27 (by decide)).2 pin28863
    · exact (confined_row_mem_iff xs 1069 31 (by decide)).2 h31
    · exact (confined_row_mem_iff xs 1069 35 (by decide)).2 h35
  trace "row conflicts established"
  have cycle0 : 15829 ∈ xs ∨ 30219 ∈ xs := by
    by_cases hs : 15829 ∈ xs
    · exact Or.inl hs
    · right
      have kept0_0 : 15830 ∈ xs := by
        by_cases hh : 15830 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 15829 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hs hh
      have omitcycle0_0 : 33243 ∉ xs := by
        intro hx
        exact clash1583 kept0_0 hx
      have kept0_1 : 33242 ∈ xs := by
        by_cases hh : 33242 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 33242 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh omitcycle0_0
      have omitcycle0_1 : 30220 ∉ xs := by
        intro hx
        exact clash1511 kept0_1 hx
      have kept0_2 : 30219 ∈ xs := by
        by_cases hh : 30219 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 30219 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh omitcycle0_1
      exact kept0_2
  have cycle1 : 18707 ∈ xs ∨ 27341 ∈ xs := by
    by_cases hs : 18707 ∈ xs
    · exact Or.inl hs
    · right
      have kept1_0 : 18708 ∈ xs := by
        by_cases hh : 18708 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 18707 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hs hh
      have omitcycle1_0 : 29621 ∉ xs := by
        intro hx
        exact clash1559 kept1_0 hx
      have kept1_1 : 29620 ∈ xs := by
        by_cases hh : 29620 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 29620 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh omitcycle1_0
      have omitcycle1_1 : 17772 ∉ xs := by
        intro hx
        exact clash1481 kept1_1 hx
      have kept1_2 : 17771 ∈ xs := by
        by_cases hh : 17771 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 17771 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh omitcycle1_1
      have omitcycle1_2 : 27340 ∉ xs := by
        intro hx
        exact clash1367 kept1_2 hx
      have kept1_3 : 27341 ∈ xs := by
        by_cases hh : 27341 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 27340 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omitcycle1_2 hh
      exact kept1_3
  have cycle2 : 28780 ∈ xs ∨ 37414 ∈ xs := by
    by_cases hs : 28780 ∈ xs
    · exact Or.inl hs
    · right
      have kept2_0 : 28781 ∈ xs := by
        by_cases hh : 28781 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 28780 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hs hh
      have omitcycle2_0 : 20316 ∉ xs := by
        intro hx
        exact clash1693 kept2_0 hx
      have kept2_1 : 20317 ∈ xs := by
        by_cases hh : 20317 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 20316 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omitcycle2_0 hh
      have omitcycle2_1 : 16623 ∉ xs := by
        intro hx
        exact clash1847 kept2_1 hx
      have kept2_2 : 16624 ∈ xs := by
        by_cases hh : 16624 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 16623 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omitcycle2_1 hh
      have omitcycle2_2 : 20780 ∉ xs := by
        intro hx
        exact clash1039 kept2_2 hx
      have kept2_3 : 20779 ∈ xs := by
        by_cases hh : 20779 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 20779 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh omitcycle2_2
      have omitcycle2_3 : 22668 ∉ xs := by
        intro hx
        exact clash1889 kept2_3 hx
      have kept2_4 : 22667 ∈ xs := by
        by_cases hh : 22667 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 22667 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh omitcycle2_3
      have omitcycle2_4 : 29825 ∉ xs := by
        intro hx
        exact clash1193 kept2_4 hx
      have kept2_5 : 29826 ∈ xs := by
        by_cases hh : 29826 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 29825 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ omitcycle2_4 hh
      have omitcycle2_5 : 33140 ∉ xs := by
        intro hx
        exact clash1657 kept2_5 hx
      have kept2_6 : 33139 ∈ xs := by
        by_cases hh : 33139 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 33139 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh omitcycle2_5
      have omitcycle2_6 : 37415 ∉ xs := by
        intro hx
        exact clash1069 kept2_6 hx
      have kept2_7 : 37414 ∈ xs := by
        by_cases hh : 37414 ∈ xs
        · exact hh
        · exfalso
          obtain ⟨l,hlm,hll⟩ := hl
          obtain ⟨r,hrm,hrr⟩ := hr
          exact no_internal_two_omissions xs 37414 hg ⟨l,hlm,by omega⟩ ⟨r,hrm,by omega⟩ hh omitcycle2_6
      exact kept2_7
  have center11_13_20 : 15829 ∈ xs → 18707 ∈ xs → 28780 ∈ xs → False := by
    intro h11 h13 h20
    apply forbidden_request_enum 1439 80313433200 [27, 24, 14, 11, 13, 20] (List.range' 11 17) (by decide +kernel) ck_center11_13_20 _ row1439.1 row1439.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1439 27 (by decide)).2 pin38853
    · exact (confined_row_mem_iff xs 1439 24 (by decide)).2 pin34536
    · exact (confined_row_mem_iff xs 1439 14 (by decide)).2 pin20146
    · exact (confined_row_mem_iff xs 1439 11 (by decide)).2 h11
    · exact (confined_row_mem_iff xs 1439 13 (by decide)).2 h13
    · exact (confined_row_mem_iff xs 1439 20 (by decide)).2 h20
  have center11_13_26 : 15829 ∈ xs → 18707 ∈ xs → 37414 ∈ xs → False := by
    intro h11 h13 h26
    apply forbidden_request_enum 1439 80313433200 [27, 24, 14, 11, 13, 26] (List.range' 11 17) (by decide +kernel) ck_center11_13_26 _ row1439.1 row1439.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1439 27 (by decide)).2 pin38853
    · exact (confined_row_mem_iff xs 1439 24 (by decide)).2 pin34536
    · exact (confined_row_mem_iff xs 1439 14 (by decide)).2 pin20146
    · exact (confined_row_mem_iff xs 1439 11 (by decide)).2 h11
    · exact (confined_row_mem_iff xs 1439 13 (by decide)).2 h13
    · exact (confined_row_mem_iff xs 1439 26 (by decide)).2 h26
  have center11_19_20 : 15829 ∈ xs → 27341 ∈ xs → 28780 ∈ xs → False := by
    intro h11 h19 h20
    apply forbidden_request_enum 1439 80313433200 [27, 24, 14, 11, 19, 20] (List.range' 11 17) (by decide +kernel) ck_center11_19_20 _ row1439.1 row1439.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1439 27 (by decide)).2 pin38853
    · exact (confined_row_mem_iff xs 1439 24 (by decide)).2 pin34536
    · exact (confined_row_mem_iff xs 1439 14 (by decide)).2 pin20146
    · exact (confined_row_mem_iff xs 1439 11 (by decide)).2 h11
    · exact (confined_row_mem_iff xs 1439 19 (by decide)).2 h19
    · exact (confined_row_mem_iff xs 1439 20 (by decide)).2 h20
  have center11_19_26 : 15829 ∈ xs → 27341 ∈ xs → 37414 ∈ xs → False := by
    intro h11 h19 h26
    apply forbidden_request_enum 1439 80313433200 [27, 24, 14, 11, 19, 26] (List.range' 11 17) (by decide +kernel) ck_center11_19_26 _ row1439.1 row1439.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1439 27 (by decide)).2 pin38853
    · exact (confined_row_mem_iff xs 1439 24 (by decide)).2 pin34536
    · exact (confined_row_mem_iff xs 1439 14 (by decide)).2 pin20146
    · exact (confined_row_mem_iff xs 1439 11 (by decide)).2 h11
    · exact (confined_row_mem_iff xs 1439 19 (by decide)).2 h19
    · exact (confined_row_mem_iff xs 1439 26 (by decide)).2 h26
  have center21_13_20 : 30219 ∈ xs → 18707 ∈ xs → 28780 ∈ xs → False := by
    intro h21 h13 h20
    apply forbidden_request_enum 1439 80313433200 [27, 24, 14, 21, 13, 20] (List.range' 11 17) (by decide +kernel) ck_center21_13_20 _ row1439.1 row1439.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1439 27 (by decide)).2 pin38853
    · exact (confined_row_mem_iff xs 1439 24 (by decide)).2 pin34536
    · exact (confined_row_mem_iff xs 1439 14 (by decide)).2 pin20146
    · exact (confined_row_mem_iff xs 1439 21 (by decide)).2 h21
    · exact (confined_row_mem_iff xs 1439 13 (by decide)).2 h13
    · exact (confined_row_mem_iff xs 1439 20 (by decide)).2 h20
  have center21_13_26 : 30219 ∈ xs → 18707 ∈ xs → 37414 ∈ xs → False := by
    intro h21 h13 h26
    apply forbidden_request_enum 1439 80313433200 [27, 24, 14, 21, 13, 26] (List.range' 11 17) (by decide +kernel) ck_center21_13_26 _ row1439.1 row1439.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1439 27 (by decide)).2 pin38853
    · exact (confined_row_mem_iff xs 1439 24 (by decide)).2 pin34536
    · exact (confined_row_mem_iff xs 1439 14 (by decide)).2 pin20146
    · exact (confined_row_mem_iff xs 1439 21 (by decide)).2 h21
    · exact (confined_row_mem_iff xs 1439 13 (by decide)).2 h13
    · exact (confined_row_mem_iff xs 1439 26 (by decide)).2 h26
  have center21_19_20 : 30219 ∈ xs → 27341 ∈ xs → 28780 ∈ xs → False := by
    intro h21 h19 h20
    apply forbidden_request_enum 1439 80313433200 [27, 24, 14, 21, 19, 20] (List.range' 11 17) (by decide +kernel) ck_center21_19_20 _ row1439.1 row1439.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1439 27 (by decide)).2 pin38853
    · exact (confined_row_mem_iff xs 1439 24 (by decide)).2 pin34536
    · exact (confined_row_mem_iff xs 1439 14 (by decide)).2 pin20146
    · exact (confined_row_mem_iff xs 1439 21 (by decide)).2 h21
    · exact (confined_row_mem_iff xs 1439 19 (by decide)).2 h19
    · exact (confined_row_mem_iff xs 1439 20 (by decide)).2 h20
  have center21_19_26 : 30219 ∈ xs → 27341 ∈ xs → 37414 ∈ xs → False := by
    intro h21 h19 h26
    apply forbidden_request_enum 1439 80313433200 [27, 24, 14, 21, 19, 26] (List.range' 11 17) (by decide +kernel) ck_center21_19_26 _ row1439.1 row1439.2
    intro k hk _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (confined_row_mem_iff xs 1439 27 (by decide)).2 pin38853
    · exact (confined_row_mem_iff xs 1439 24 (by decide)).2 pin34536
    · exact (confined_row_mem_iff xs 1439 14 (by decide)).2 pin20146
    · exact (confined_row_mem_iff xs 1439 21 (by decide)).2 h21
    · exact (confined_row_mem_iff xs 1439 19 (by decide)).2 h19
    · exact (confined_row_mem_iff xs 1439 26 (by decide)).2 h26
  rcases cycle0 with h0 | h0 <;> rcases cycle1 with h1 | h1 <;> rcases cycle2 with h2 | h2
  · exact center11_13_20 h0 h1 h2
  · exact center11_13_26 h0 h1 h2
  · exact center11_19_20 h0 h1 h2
  · exact center11_19_26 h0 h1 h2
  · exact center21_13_20 h0 h1 h2
  · exact center21_13_26 h0 h1 h2
  · exact center21_19_20 h0 h1 h2
  · exact center21_19_26 h0 h1 h2
#print axioms rank3_wider_box
end Erdos287
