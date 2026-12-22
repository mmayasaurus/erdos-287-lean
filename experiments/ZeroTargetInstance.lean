module
public import ZeroTargetWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 150000
private theorem ztPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem ztPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons ztPrime3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem ztPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem ztPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons ztPrime5 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem ztPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons ztPrime11 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem ztPrime1289 : IsPrimeNat 1289 :=
  primeNatOfCompact 1289 6 11 [2, 2, 2, 7, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons ztPrime7 ((PrimeFactors.cons ztPrime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem ztPrime2579 : IsPrimeNat 2579 :=
  primeNatOfCompact 2579 2 12 [2, 1289] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons ztPrime1289 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem ztPrime139267 : IsPrimeNat 139267 :=
  primeNatOfCompact 139267 2 18 [2, 3, 3, 3, 2579] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons ztPrime3 ((PrimeFactors.cons ztPrime3 ((PrimeFactors.cons ztPrime3 ((PrimeFactors.cons ztPrime2579 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem ztPrime7103592093338000104625328625039352712343800522262014372690516444840701640616134138515188385466159109478102096222687397676342001527 : IsPrimeNat 7103592093338000104625328625039352712343800522262014372690516444840701640616134138515188385466159109478102096222687397676342001527 :=
  primeNatOfCompact 7103592093338000104625328625039352712343800522262014372690516444840701640616134138515188385466159109478102096222687397676342001527 5 432 [2, 3, 3, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267, 139267] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons ztPrime3 ((PrimeFactors.cons ztPrime3 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 ((PrimeFactors.cons ztPrime139267 (PrimeFactors.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem zero_target_window_139267_25 :
    intervalExcluded 7103592093338000104625328625039352712343800522262014372690516444840701640616134138515188385466159109478102096222687397676342001527 9866100129636111256424067534776878767144167392030575517625717284500974500855741859048872757591887652052919578087065830106030557674 :=
  bitset_zero_window 139267 24 18 24 5354228880 9866100129636111256424067534776878767144167392030575517625717284500974500855741859048872757591887652052919578087065830106030557674
    ztPrime139267 (by simpa only using ztPrime7103592093338000104625328625039352712343800522262014372690516444840701640616134138515188385466159109478102096222687397676342001527)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms zero_target_window_139267_25
end Erdos287
