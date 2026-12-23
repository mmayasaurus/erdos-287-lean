module
public import CompactPrime
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem rosaPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2, 2, 2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime9791 : IsPrimeNat 9791 :=
  primeNatOfCompact 9791 11 14 [2, 5, 11, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime89 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2, 3, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14741 : IsPrimeNat 14741 :=
  primeNatOfCompact 14741 2 14 [2, 2, 5, 11, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime67 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2, 2, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime19717 : IsPrimeNat 19717 :=
  primeNatOfCompact 19717 2 15 [2, 2, 3, 31, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime53 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2, 3, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime19739 : IsPrimeNat 19739 :=
  primeNatOfCompact 19739 2 15 [2, 71, 139] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime71 ((PrimeFactors.cons rosaPrime139 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2, 2, 2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1559 : IsPrimeNat 1559 :=
  primeNatOfCompact 1559 19 11 [2, 19, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime19 ((PrimeFactors.cons rosaPrime41 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime59243 : IsPrimeNat 59243 :=
  primeNatOfCompact 59243 2 16 [2, 19, 1559] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime19 ((PrimeFactors.cons rosaPrime1559 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2129 : IsPrimeNat 2129 :=
  primeNatOfCompact 2129 3 12 [2, 2, 2, 2, 7, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4259 : IsPrimeNat 4259 :=
  primeNatOfCompact 4259 2 13 [2, 2129] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2129 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime59627 : IsPrimeNat 59627 :=
  primeNatOfCompact 59627 2 16 [2, 7, 4259] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime4259 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime15101 : IsPrimeNat 15101 :=
  primeNatOfCompact 15101 2 14 [2, 2, 5, 5, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime151 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime30203 : IsPrimeNat 30203 :=
  primeNatOfCompact 30203 2 15 [2, 15101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime15101 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime20333 : IsPrimeNat 20333 :=
  primeNatOfCompact 20333 3 15 [2, 2, 13, 17, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime89 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime31147 : IsPrimeNat 31147 :=
  primeNatOfCompact 31147 2 15 [2, 3, 29, 179] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime29 ((PrimeFactors.cons rosaPrime179 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime557 : IsPrimeNat 557 :=
  primeNatOfCompact 557 2 10 [2, 2, 139] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime139 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime31193 : IsPrimeNat 31193 :=
  primeNatOfCompact 31193 5 15 [2, 2, 2, 7, 557] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime557 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2, 3, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime653 : IsPrimeNat 653 :=
  primeNatOfCompact 653 2 10 [2, 2, 163] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime163 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime20897 : IsPrimeNat 20897 :=
  primeNatOfCompact 20897 3 15 [2, 2, 2, 2, 2, 653] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime653 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime12547 : IsPrimeNat 12547 :=
  primeNatOfCompact 12547 2 14 [2, 3, 3, 17, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime41 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2, 5, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3931 : IsPrimeNat 3931 :=
  primeNatOfCompact 3931 2 12 [2, 3, 5, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime131 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime62897 : IsPrimeNat 62897 :=
  primeNatOfCompact 62897 3 16 [2, 2, 2, 2, 3931] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3931 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2, 2, 3, 3, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime63521 : IsPrimeNat 63521 :=
  primeNatOfCompact 63521 3 16 [2, 2, 2, 2, 2, 5, 397] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime397 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2, 2, 2, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime63853 : IsPrimeNat 63853 :=
  primeNatOfCompact 63853 2 16 [2, 2, 3, 17, 313] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime313 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1597 : IsPrimeNat 1597 :=
  primeNatOfCompact 1597 11 11 [2, 2, 3, 7, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime15971 : IsPrimeNat 15971 :=
  primeNatOfCompact 15971 2 14 [2, 5, 1597] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime1597 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime599 : IsPrimeNat 599 :=
  primeNatOfCompact 599 7 10 [2, 13, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime64693 : IsPrimeNat 64693 :=
  primeNatOfCompact 64693 2 16 [2, 2, 3, 3, 3, 599] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime599 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6481 : IsPrimeNat 6481 :=
  primeNatOfCompact 6481 7 13 [2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime64811 : IsPrimeNat 64811 :=
  primeNatOfCompact 64811 2 16 [2, 5, 6481] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime6481 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime331 : IsPrimeNat 331 :=
  primeNatOfCompact 331 3 9 [2, 3, 5, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13241 : IsPrimeNat 13241 :=
  primeNatOfCompact 13241 3 14 [2, 2, 2, 5, 331] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime331 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime9461 : IsPrimeNat 9461 :=
  primeNatOfCompact 9461 3 14 [2, 2, 5, 11, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime43 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2, 2, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime43 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4153 : IsPrimeNat 4153 :=
  primeNatOfCompact 4153 5 13 [2, 2, 2, 3, 173] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime173 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime66449 : IsPrimeNat 66449 :=
  primeNatOfCompact 66449 3 17 [2, 2, 2, 2, 4153] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime4153 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2, 2, 3, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1109 : IsPrimeNat 1109 :=
  primeNatOfCompact 1109 2 11 [2, 2, 277] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime277 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13309 : IsPrimeNat 13309 :=
  primeNatOfCompact 13309 6 14 [2, 2, 3, 1109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime1109 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime757 : IsPrimeNat 757 :=
  primeNatOfCompact 757 2 10 [2, 2, 3, 3, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime66617 : IsPrimeNat 66617 :=
  primeNatOfCompact 66617 3 17 [2, 2, 2, 11, 757] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime757 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime16763 : IsPrimeNat 16763 :=
  primeNatOfCompact 16763 2 15 [2, 17, 17, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2, 2, 3, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime33893 : IsPrimeNat 33893 :=
  primeNatOfCompact 33893 2 16 [2, 2, 37, 229] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime37 ((PrimeFactors.cons rosaPrime229 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4289 : IsPrimeNat 4289 :=
  primeNatOfCompact 4289 3 13 [2, 2, 2, 2, 2, 2, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime67 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime34313 : IsPrimeNat 34313 :=
  primeNatOfCompact 34313 3 16 [2, 2, 2, 4289] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime4289 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11471 : IsPrimeNat 11471 :=
  primeNatOfCompact 11471 11 14 [2, 5, 31, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime37 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime479 : IsPrimeNat 479 :=
  primeNatOfCompact 479 13 9 [2, 239] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime239 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11497 : IsPrimeNat 11497 :=
  primeNatOfCompact 11497 7 14 [2, 2, 2, 3, 479] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime479 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime443 : IsPrimeNat 443 :=
  primeNatOfCompact 443 2 9 [2, 13, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11519 : IsPrimeNat 11519 :=
  primeNatOfCompact 11519 7 14 [2, 13, 443] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime443 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime23039 : IsPrimeNat 23039 :=
  primeNatOfCompact 23039 7 15 [2, 11519] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11519 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime69259 : IsPrimeNat 69259 :=
  primeNatOfCompact 69259 2 17 [2, 3, 7, 17, 97] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime97 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime34841 : IsPrimeNat 34841 :=
  primeNatOfCompact 34841 3 16 [2, 2, 2, 5, 13, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime67 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime17579 : IsPrimeNat 17579 :=
  primeNatOfCompact 17579 2 15 [2, 11, 17, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime47 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime35159 : IsPrimeNat 35159 :=
  primeNatOfCompact 35159 11 16 [2, 17579] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17579 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2, 2, 2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2939 : IsPrimeNat 2939 :=
  primeNatOfCompact 2939 2 12 [2, 13, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime113 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5879 : IsPrimeNat 5879 :=
  primeNatOfCompact 5879 11 13 [2, 2939] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2939 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime70549 : IsPrimeNat 70549 :=
  primeNatOfCompact 70549 2 17 [2, 2, 3, 5879] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5879 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1327 : IsPrimeNat 1327 :=
  primeNatOfCompact 1327 3 11 [2, 3, 13, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime7963 : IsPrimeNat 7963 :=
  primeNatOfCompact 7963 5 13 [2, 3, 1327] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime1327 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime569 : IsPrimeNat 569 :=
  primeNatOfCompact 569 3 10 [2, 2, 2, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime71 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime23899 : IsPrimeNat 23899 :=
  primeNatOfCompact 23899 2 15 [2, 3, 7, 569] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime569 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime18013 : IsPrimeNat 18013 :=
  primeNatOfCompact 18013 2 15 [2, 2, 3, 19, 79] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime19 ((PrimeFactors.cons rosaPrime79 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime72053 : IsPrimeNat 72053 :=
  primeNatOfCompact 72053 2 17 [2, 2, 18013] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime18013 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2, 2, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime18181 : IsPrimeNat 18181 :=
  primeNatOfCompact 18181 2 15 [2, 2, 3, 3, 5, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime101 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4561 : IsPrimeNat 4561 :=
  primeNatOfCompact 4561 11 13 [2, 2, 2, 2, 3, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime72977 : IsPrimeNat 72977 :=
  primeNatOfCompact 72977 3 17 [2, 2, 2, 2, 4561] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime4561 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5279 : IsPrimeNat 5279 :=
  primeNatOfCompact 5279 7 13 [2, 7, 13, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime73907 : IsPrimeNat 73907 :=
  primeNatOfCompact 73907 2 17 [2, 7, 5279] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime5279 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2, 2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime12323 : IsPrimeNat 12323 :=
  primeNatOfCompact 12323 2 14 [2, 61, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime61 ((PrimeFactors.cons rosaPrime101 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime73939 : IsPrimeNat 73939 :=
  primeNatOfCompact 73939 2 17 [2, 3, 12323] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime12323 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3701 : IsPrimeNat 3701 :=
  primeNatOfCompact 3701 2 12 [2, 2, 5, 5, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime37 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime74021 : IsPrimeNat 74021 :=
  primeNatOfCompact 74021 2 17 [2, 2, 5, 3701] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime3701 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1543 : IsPrimeNat 1543 :=
  primeNatOfCompact 1543 5 11 [2, 3, 257] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime257 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime18517 : IsPrimeNat 18517 :=
  primeNatOfCompact 18517 6 15 [2, 2, 3, 1543] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime1543 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6173 : IsPrimeNat 6173 :=
  primeNatOfCompact 6173 2 13 [2, 2, 1543] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime1543 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime74077 : IsPrimeNat 74077 :=
  primeNatOfCompact 74077 5 17 [2, 2, 3, 6173] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime6173 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime74531 : IsPrimeNat 74531 :=
  primeNatOfCompact 74531 2 17 [2, 5, 29, 257] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime29 ((PrimeFactors.cons rosaPrime257 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime37493 : IsPrimeNat 37493 :=
  primeNatOfCompact 37493 2 16 [2, 2, 7, 13, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime103 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2, 2, 3, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1571 : IsPrimeNat 1571 :=
  primeNatOfCompact 1571 2 11 [2, 5, 157] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime157 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime12569 : IsPrimeNat 12569 :=
  primeNatOfCompact 12569 3 14 [2, 2, 2, 1571] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime1571 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime25339 : IsPrimeNat 25339 :=
  primeNatOfCompact 25339 3 15 [2, 3, 41, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime41 ((PrimeFactors.cons rosaPrime103 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5519 : IsPrimeNat 5519 :=
  primeNatOfCompact 5519 13 13 [2, 31, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime89 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime77267 : IsPrimeNat 77267 :=
  primeNatOfCompact 77267 2 17 [2, 7, 5519] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime5519 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime911 : IsPrimeNat 911 :=
  primeNatOfCompact 911 17 10 [2, 5, 7, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime78347 : IsPrimeNat 78347 :=
  primeNatOfCompact 78347 2 17 [2, 43, 911] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime43 ((PrimeFactors.cons rosaPrime911 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4357 : IsPrimeNat 4357 :=
  primeNatOfCompact 4357 2 13 [2, 2, 3, 3, 11, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime78427 : IsPrimeNat 78427 :=
  primeNatOfCompact 78427 3 17 [2, 3, 3, 4357] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime4357 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2, 2, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1091 : IsPrimeNat 1091 :=
  primeNatOfCompact 1091 2 11 [2, 5, 109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime109 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13093 : IsPrimeNat 13093 :=
  primeNatOfCompact 13093 6 14 [2, 2, 3, 1091] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime1091 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime131 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13151 : IsPrimeNat 13151 :=
  primeNatOfCompact 13151 13 14 [2, 5, 5, 263] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime263 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11353 : IsPrimeNat 11353 :=
  primeNatOfCompact 11353 7 14 [2, 2, 2, 3, 11, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime43 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime79561 : IsPrimeNat 79561 :=
  primeNatOfCompact 79561 7 17 [2, 2, 2, 3, 3, 5, 13, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4421 : IsPrimeNat 4421 :=
  primeNatOfCompact 4421 3 13 [2, 2, 5, 13, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime79579 : IsPrimeNat 79579 :=
  primeNatOfCompact 79579 10 17 [2, 3, 3, 4421] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime4421 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime953 : IsPrimeNat 953 :=
  primeNatOfCompact 953 3 10 [2, 2, 2, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11437 : IsPrimeNat 11437 :=
  primeNatOfCompact 11437 2 14 [2, 2, 3, 953] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime953 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13399 : IsPrimeNat 13399 :=
  primeNatOfCompact 13399 3 14 [2, 3, 7, 11, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime80657 : IsPrimeNat 80657 :=
  primeNatOfCompact 80657 3 17 [2, 2, 2, 2, 71, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime71 ((PrimeFactors.cons rosaPrime71 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime613 : IsPrimeNat 613 :=
  primeNatOfCompact 613 2 10 [2, 2, 3, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13487 : IsPrimeNat 13487 :=
  primeNatOfCompact 13487 5 14 [2, 11, 613] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime613 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime40493 : IsPrimeNat 40493 :=
  primeNatOfCompact 40493 2 16 [2, 2, 53, 191] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime53 ((PrimeFactors.cons rosaPrime191 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2, 2, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime40583 : IsPrimeNat 40583 :=
  primeNatOfCompact 40583 5 16 [2, 103, 197] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime103 ((PrimeFactors.cons rosaPrime197 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2711 : IsPrimeNat 2711 :=
  primeNatOfCompact 2711 7 12 [2, 5, 271] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime271 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime16267 : IsPrimeNat 16267 :=
  primeNatOfCompact 16267 3 14 [2, 3, 2711] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime2711 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13597 : IsPrimeNat 13597 :=
  primeNatOfCompact 13597 5 14 [2, 2, 3, 11, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime103 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime16381 : IsPrimeNat 16381 :=
  primeNatOfCompact 16381 2 14 [2, 2, 3, 3, 5, 7, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime9109 : IsPrimeNat 9109 :=
  primeNatOfCompact 9109 10 14 [2, 2, 3, 3, 11, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2, 3, 3, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime83059 : IsPrimeNat 83059 :=
  primeNatOfCompact 83059 2 17 [2, 3, 109, 127] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime109 ((PrimeFactors.cons rosaPrime127 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime41 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime41999 : IsPrimeNat 41999 :=
  primeNatOfCompact 41999 11 16 [2, 11, 23, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime23 ((PrimeFactors.cons rosaPrime83 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime42283 : IsPrimeNat 42283 :=
  primeNatOfCompact 42283 2 16 [2, 3, 3, 3, 3, 3, 3, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3529 : IsPrimeNat 3529 :=
  primeNatOfCompact 3529 17 12 [2, 2, 2, 3, 3, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime84697 : IsPrimeNat 84697 :=
  primeNatOfCompact 84697 11 17 [2, 2, 2, 3, 3529] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3529 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime607 : IsPrimeNat 607 :=
  primeNatOfCompact 607 3 10 [2, 3, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime101 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime42491 : IsPrimeNat 42491 :=
  primeNatOfCompact 42491 2 16 [2, 5, 7, 607] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime607 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime28393 : IsPrimeNat 28393 :=
  primeNatOfCompact 28393 15 15 [2, 2, 2, 3, 7, 13, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime509 : IsPrimeNat 509 :=
  primeNatOfCompact 509 2 9 [2, 2, 127] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime127 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime21379 : IsPrimeNat 21379 :=
  primeNatOfCompact 21379 2 15 [2, 3, 7, 509] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime509 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime85517 : IsPrimeNat 85517 :=
  primeNatOfCompact 85517 2 17 [2, 2, 21379] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime21379 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime617 : IsPrimeNat 617 :=
  primeNatOfCompact 617 3 10 [2, 2, 2, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime86381 : IsPrimeNat 86381 :=
  primeNatOfCompact 86381 3 17 [2, 2, 5, 7, 617] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime617 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime991 : IsPrimeNat 991 :=
  primeNatOfCompact 991 6 10 [2, 3, 3, 5, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime21803 : IsPrimeNat 21803 :=
  primeNatOfCompact 21803 2 15 [2, 11, 991] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime991 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14633 : IsPrimeNat 14633 :=
  primeNatOfCompact 14633 3 14 [2, 2, 2, 31, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime59 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime307 : IsPrimeNat 307 :=
  primeNatOfCompact 307 5 9 [2, 3, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime29473 : IsPrimeNat 29473 :=
  primeNatOfCompact 29473 5 15 [2, 2, 2, 2, 2, 3, 307] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime307 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2953 : IsPrimeNat 2953 :=
  primeNatOfCompact 2953 13 12 [2, 2, 2, 3, 3, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime41 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime29531 : IsPrimeNat 29531 :=
  primeNatOfCompact 29531 2 15 [2, 5, 2953] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime2953 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3697 : IsPrimeNat 3697 :=
  primeNatOfCompact 3697 5 12 [2, 2, 2, 2, 3, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime88729 : IsPrimeNat 88729 :=
  primeNatOfCompact 88729 17 17 [2, 2, 2, 3, 3697] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3697 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime12689 : IsPrimeNat 12689 :=
  primeNatOfCompact 12689 3 14 [2, 2, 2, 2, 13, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime61 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime22271 : IsPrimeNat 22271 :=
  primeNatOfCompact 22271 7 15 [2, 5, 17, 131] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime131 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2, 2, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime37 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime17881 : IsPrimeNat 17881 :=
  primeNatOfCompact 17881 7 15 [2, 2, 2, 3, 5, 149] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime149 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3739 : IsPrimeNat 3739 :=
  primeNatOfCompact 3739 7 12 [2, 3, 7, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime89 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14957 : IsPrimeNat 14957 :=
  primeNatOfCompact 14957 2 14 [2, 2, 3739] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3739 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime30013 : IsPrimeNat 30013 :=
  primeNatOfCompact 30013 2 15 [2, 2, 3, 41, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime41 ((PrimeFactors.cons rosaPrime61 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime30059 : IsPrimeNat 30059 :=
  primeNatOfCompact 30059 2 15 [2, 7, 19, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime19 ((PrimeFactors.cons rosaPrime113 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3761 : IsPrimeNat 3761 :=
  primeNatOfCompact 3761 3 12 [2, 2, 2, 2, 5, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime47 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime22567 : IsPrimeNat 22567 :=
  primeNatOfCompact 22567 3 15 [2, 3, 3761] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3761 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2, 5, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5021 : IsPrimeNat 5021 :=
  primeNatOfCompact 5021 3 13 [2, 2, 5, 251] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime251 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime90379 : IsPrimeNat 90379 :=
  primeNatOfCompact 90379 2 17 [2, 3, 3, 5021] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5021 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5039 : IsPrimeNat 5039 :=
  primeNatOfCompact 5039 11 13 [2, 11, 229] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime229 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime90703 : IsPrimeNat 90703 :=
  primeNatOfCompact 90703 3 17 [2, 3, 3, 5039] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5039 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13009 : IsPrimeNat 13009 :=
  primeNatOfCompact 13009 7 14 [2, 2, 2, 2, 3, 271] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime271 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3823 : IsPrimeNat 3823 :=
  primeNatOfCompact 3823 3 12 [2, 3, 7, 7, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime91753 : IsPrimeNat 91753 :=
  primeNatOfCompact 91753 10 17 [2, 2, 2, 3, 3823] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3823 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime7649 : IsPrimeNat 7649 :=
  primeNatOfCompact 7649 3 13 [2, 2, 2, 2, 2, 239] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime239 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2, 2, 2, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime23017 : IsPrimeNat 23017 :=
  primeNatOfCompact 23017 5 15 [2, 2, 2, 3, 7, 137] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime137 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime46133 : IsPrimeNat 46133 :=
  primeNatOfCompact 46133 2 16 [2, 2, 19, 607] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime19 ((PrimeFactors.cons rosaPrime607 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5147 : IsPrimeNat 5147 :=
  primeNatOfCompact 5147 2 13 [2, 31, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime83 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime92647 : IsPrimeNat 92647 :=
  primeNatOfCompact 92647 3 17 [2, 3, 3, 5147] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5147 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime46751 : IsPrimeNat 46751 :=
  primeNatOfCompact 46751 11 16 [2, 5, 5, 5, 11, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime941 : IsPrimeNat 941 :=
  primeNatOfCompact 941 2 10 [2, 2, 5, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime47 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime47051 : IsPrimeNat 47051 :=
  primeNatOfCompact 47051 2 16 [2, 5, 5, 941] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime941 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1097 : IsPrimeNat 1097 :=
  primeNatOfCompact 1097 3 11 [2, 2, 2, 137] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime137 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime94343 : IsPrimeNat 94343 :=
  primeNatOfCompact 94343 5 17 [2, 43, 1097] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime43 ((PrimeFactors.cons rosaPrime1097 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4751 : IsPrimeNat 4751 :=
  primeNatOfCompact 4751 19 13 [2, 5, 5, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime95021 : IsPrimeNat 95021 :=
  primeNatOfCompact 95021 2 17 [2, 2, 5, 4751] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime4751 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13807 : IsPrimeNat 13807 :=
  primeNatOfCompact 13807 5 14 [2, 3, 3, 13, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime59 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime32251 : IsPrimeNat 32251 :=
  primeNatOfCompact 32251 3 15 [2, 3, 5, 5, 5, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime43 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6053 : IsPrimeNat 6053 :=
  primeNatOfCompact 6053 2 13 [2, 2, 17, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime89 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime12107 : IsPrimeNat 12107 :=
  primeNatOfCompact 12107 2 14 [2, 6053] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime6053 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime96857 : IsPrimeNat 96857 :=
  primeNatOfCompact 96857 3 17 [2, 2, 2, 12107] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime12107 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime631 : IsPrimeNat 631 :=
  primeNatOfCompact 631 3 10 [2, 3, 3, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13883 : IsPrimeNat 13883 :=
  primeNatOfCompact 13883 2 14 [2, 11, 631] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime631 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime48799 : IsPrimeNat 48799 :=
  primeNatOfCompact 48799 3 16 [2, 3, 3, 2711] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime2711 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2347 : IsPrimeNat 2347 :=
  primeNatOfCompact 2347 3 12 [2, 3, 17, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14083 : IsPrimeNat 14083 :=
  primeNatOfCompact 14083 3 14 [2, 3, 2347] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime2347 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime499 : IsPrimeNat 499 :=
  primeNatOfCompact 499 7 9 [2, 3, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime83 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime10979 : IsPrimeNat 10979 :=
  primeNatOfCompact 10979 2 14 [2, 11, 499] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime499 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2069 : IsPrimeNat 2069 :=
  primeNatOfCompact 2069 2 12 [2, 2, 11, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime47 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4139 : IsPrimeNat 4139 :=
  primeNatOfCompact 4139 2 13 [2, 2069] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2069 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime33113 : IsPrimeNat 33113 :=
  primeNatOfCompact 33113 3 16 [2, 2, 2, 4139] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime4139 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime347 : IsPrimeNat 347 :=
  primeNatOfCompact 347 2 9 [2, 173] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime173 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime16657 : IsPrimeNat 16657 :=
  primeNatOfCompact 16657 5 15 [2, 2, 2, 2, 3, 347] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime347 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2, 2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2, 2, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime73 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime100207 : IsPrimeNat 100207 :=
  primeNatOfCompact 100207 3 17 [2, 3, 3, 19, 293] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime19 ((PrimeFactors.cons rosaPrime293 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime929 : IsPrimeNat 929 :=
  primeNatOfCompact 929 3 10 [2, 2, 2, 2, 2, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11149 : IsPrimeNat 11149 :=
  primeNatOfCompact 11149 10 14 [2, 2, 3, 929] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime929 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime523 : IsPrimeNat 523 :=
  primeNatOfCompact 523 2 10 [2, 3, 3, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime8369 : IsPrimeNat 8369 :=
  primeNatOfCompact 8369 3 14 [2, 2, 2, 2, 523] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime523 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime25169 : IsPrimeNat 25169 :=
  primeNatOfCompact 25169 3 15 [2, 2, 2, 2, 11, 11, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4621 : IsPrimeNat 4621 :=
  primeNatOfCompact 4621 2 13 [2, 2, 3, 5, 7, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime101663 : IsPrimeNat 101663 :=
  primeNatOfCompact 101663 5 17 [2, 11, 4621] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime4621 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime20441 : IsPrimeNat 20441 :=
  primeNatOfCompact 20441 3 15 [2, 2, 2, 5, 7, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime73 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime34127 : IsPrimeNat 34127 :=
  primeNatOfCompact 34127 5 16 [2, 113, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime113 ((PrimeFactors.cons rosaPrime151 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1987 : IsPrimeNat 1987 :=
  primeNatOfCompact 1987 2 11 [2, 3, 331] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime331 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime7949 : IsPrimeNat 7949 :=
  primeNatOfCompact 7949 2 13 [2, 2, 1987] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime1987 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime34693 : IsPrimeNat 34693 :=
  primeNatOfCompact 34693 6 16 [2, 2, 3, 7, 7, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime59 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime52153 : IsPrimeNat 52153 :=
  primeNatOfCompact 52153 5 16 [2, 2, 2, 3, 41, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime41 ((PrimeFactors.cons rosaPrime53 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime349 : IsPrimeNat 349 :=
  primeNatOfCompact 349 2 9 [2, 2, 3, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime104701 : IsPrimeNat 104701 :=
  primeNatOfCompact 104701 2 17 [2, 2, 3, 5, 5, 349] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime349 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11731 : IsPrimeNat 11731 :=
  primeNatOfCompact 11731 3 14 [2, 3, 5, 17, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1061 : IsPrimeNat 1061 :=
  primeNatOfCompact 1061 2 11 [2, 2, 5, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime53 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime53051 : IsPrimeNat 53051 :=
  primeNatOfCompact 53051 6 16 [2, 5, 5, 1061] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime1061 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime106103 : IsPrimeNat 106103 :=
  primeNatOfCompact 106103 5 17 [2, 53051] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime53051 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13267 : IsPrimeNat 13267 :=
  primeNatOfCompact 13267 3 14 [2, 3, 3, 11, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime67 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2969 : IsPrimeNat 2969 :=
  primeNatOfCompact 2969 3 12 [2, 2, 2, 7, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime53 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5939 : IsPrimeNat 5939 :=
  primeNatOfCompact 5939 2 13 [2, 2969] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2969 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime106903 : IsPrimeNat 106903 :=
  primeNatOfCompact 106903 5 17 [2, 3, 3, 5939] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5939 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2, 179] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime179 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime10771 : IsPrimeNat 10771 :=
  primeNatOfCompact 10771 3 14 [2, 3, 5, 359] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime359 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime409 : IsPrimeNat 409 :=
  primeNatOfCompact 409 21 9 [2, 2, 2, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime35993 : IsPrimeNat 35993 :=
  primeNatOfCompact 35993 3 16 [2, 2, 2, 11, 409] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime409 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13591 : IsPrimeNat 13591 :=
  primeNatOfCompact 13591 3 14 [2, 3, 3, 5, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime151 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime18233 : IsPrimeNat 18233 :=
  primeNatOfCompact 18233 3 15 [2, 2, 2, 43, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime43 ((PrimeFactors.cons rosaPrime53 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime421 : IsPrimeNat 421 :=
  primeNatOfCompact 421 2 9 [2, 2, 3, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime21893 : IsPrimeNat 21893 :=
  primeNatOfCompact 21893 2 15 [2, 2, 13, 421] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime421 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime9967 : IsPrimeNat 9967 :=
  primeNatOfCompact 9967 3 14 [2, 3, 11, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime151 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2741 : IsPrimeNat 2741 :=
  primeNatOfCompact 2741 2 12 [2, 2, 5, 137] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime137 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5483 : IsPrimeNat 5483 :=
  primeNatOfCompact 5483 2 13 [2, 2741] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2741 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime109661 : IsPrimeNat 109661 :=
  primeNatOfCompact 109661 3 17 [2, 2, 5, 5483] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5483 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime110069 : IsPrimeNat 110069 :=
  primeNatOfCompact 110069 2 17 [2, 2, 7, 3931] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime3931 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime55109 : IsPrimeNat 55109 :=
  primeNatOfCompact 55109 2 16 [2, 2, 23, 599] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime23 ((PrimeFactors.cons rosaPrime599 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime27631 : IsPrimeNat 27631 :=
  primeNatOfCompact 27631 6 15 [2, 3, 3, 5, 307] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime307 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6917 : IsPrimeNat 6917 :=
  primeNatOfCompact 6917 2 13 [2, 2, 7, 13, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime55337 : IsPrimeNat 55337 :=
  primeNatOfCompact 55337 3 16 [2, 2, 2, 6917] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime6917 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2, 2, 2, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime110909 : IsPrimeNat 110909 :=
  primeNatOfCompact 110909 2 17 [2, 2, 7, 17, 233] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime233 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime677 : IsPrimeNat 677 :=
  primeNatOfCompact 677 2 10 [2, 2, 13, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime111029 : IsPrimeNat 111029 :=
  primeNatOfCompact 111029 2 17 [2, 2, 41, 677] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime41 ((PrimeFactors.cons rosaPrime677 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime311 : IsPrimeNat 311 :=
  primeNatOfCompact 311 17 9 [2, 5, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime31 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1867 : IsPrimeNat 1867 :=
  primeNatOfCompact 1867 2 11 [2, 3, 311] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime311 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime18671 : IsPrimeNat 18671 :=
  primeNatOfCompact 18671 7 15 [2, 5, 1867] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime1867 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime467 : IsPrimeNat 467 :=
  primeNatOfCompact 467 2 9 [2, 233] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime233 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2803 : IsPrimeNat 2803 :=
  primeNatOfCompact 2803 2 12 [2, 3, 467] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime467 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11213 : IsPrimeNat 11213 :=
  primeNatOfCompact 11213 2 14 [2, 2, 2803] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2803 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4027 : IsPrimeNat 4027 :=
  primeNatOfCompact 4027 3 12 [2, 3, 11, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime61 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime112757 : IsPrimeNat 112757 :=
  primeNatOfCompact 112757 2 17 [2, 2, 7, 4027] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime4027 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2351 : IsPrimeNat 2351 :=
  primeNatOfCompact 2351 13 12 [2, 5, 5, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime47 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4703 : IsPrimeNat 4703 :=
  primeNatOfCompact 4703 5 13 [2, 2351] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2351 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime28219 : IsPrimeNat 28219 :=
  primeNatOfCompact 28219 3 15 [2, 3, 4703] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime4703 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime112877 : IsPrimeNat 112877 :=
  primeNatOfCompact 112877 2 17 [2, 2, 28219] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime28219 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime56501 : IsPrimeNat 56501 :=
  primeNatOfCompact 56501 3 16 [2, 2, 5, 5, 5, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime113 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14249 : IsPrimeNat 14249 :=
  primeNatOfCompact 14249 3 14 [2, 2, 2, 13, 137] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime137 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime28499 : IsPrimeNat 28499 :=
  primeNatOfCompact 28499 2 15 [2, 14249] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime14249 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime56999 : IsPrimeNat 56999 :=
  primeNatOfCompact 56999 13 16 [2, 28499] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime28499 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4759 : IsPrimeNat 4759 :=
  primeNatOfCompact 4759 3 13 [2, 3, 13, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime61 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime19037 : IsPrimeNat 19037 :=
  primeNatOfCompact 19037 2 15 [2, 2, 4759] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime4759 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime53 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime57139 : IsPrimeNat 57139 :=
  primeNatOfCompact 57139 2 16 [2, 3, 89, 107] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime89 ((PrimeFactors.cons rosaPrime107 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime683 : IsPrimeNat 683 :=
  primeNatOfCompact 683 5 10 [2, 11, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime31 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4099 : IsPrimeNat 4099 :=
  primeNatOfCompact 4099 2 13 [2, 3, 683] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime683 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime114773 : IsPrimeNat 114773 :=
  primeNatOfCompact 114773 2 17 [2, 2, 7, 4099] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime4099 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime821 : IsPrimeNat 821 :=
  primeNatOfCompact 821 2 10 [2, 2, 5, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime41 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime16421 : IsPrimeNat 16421 :=
  primeNatOfCompact 16421 2 15 [2, 2, 5, 821] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime821 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime449 : IsPrimeNat 449 :=
  primeNatOfCompact 449 3 9 [2, 2, 2, 2, 2, 2, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3593 : IsPrimeNat 3593 :=
  primeNatOfCompact 3593 3 12 [2, 2, 2, 449] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime449 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime7187 : IsPrimeNat 7187 :=
  primeNatOfCompact 7187 2 13 [2, 3593] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3593 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2, 2, 3, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1087 : IsPrimeNat 1087 :=
  primeNatOfCompact 1087 3 11 [2, 3, 181] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime181 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime115223 : IsPrimeNat 115223 :=
  primeNatOfCompact 115223 5 17 [2, 53, 1087] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime53 ((PrimeFactors.cons rosaPrime1087 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime23189 : IsPrimeNat 23189 :=
  primeNatOfCompact 23189 2 15 [2, 2, 11, 17, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime31 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1451 : IsPrimeNat 1451 :=
  primeNatOfCompact 1451 2 11 [2, 5, 5, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime29021 : IsPrimeNat 29021 :=
  primeNatOfCompact 29021 2 15 [2, 2, 5, 1451] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime1451 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime58043 : IsPrimeNat 58043 :=
  primeNatOfCompact 58043 2 16 [2, 29021] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime29021 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4481 : IsPrimeNat 4481 :=
  primeNatOfCompact 4481 3 13 [2, 2, 2, 2, 2, 2, 2, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime116507 : IsPrimeNat 116507 :=
  primeNatOfCompact 116507 2 17 [2, 13, 4481] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime4481 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime971 : IsPrimeNat 971 :=
  primeNatOfCompact 971 6 10 [2, 5, 97] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime97 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime19421 : IsPrimeNat 19421 :=
  primeNatOfCompact 19421 3 15 [2, 2, 5, 971] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime971 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime317 : IsPrimeNat 317 :=
  primeNatOfCompact 317 2 9 [2, 2, 79] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime79 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime116657 : IsPrimeNat 116657 :=
  primeNatOfCompact 116657 3 17 [2, 2, 2, 2, 23, 317] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime23 ((PrimeFactors.cons rosaPrime317 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime58411 : IsPrimeNat 58411 :=
  primeNatOfCompact 58411 2 16 [2, 3, 3, 5, 11, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime59 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2, 3, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime47 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14717 : IsPrimeNat 14717 :=
  primeNatOfCompact 14717 2 14 [2, 2, 13, 283] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime283 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime59113 : IsPrimeNat 59113 :=
  primeNatOfCompact 59113 7 16 [2, 2, 2, 3, 3, 821] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime821 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13159 : IsPrimeNat 13159 :=
  primeNatOfCompact 13159 3 14 [2, 3, 3, 17, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime43 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime16927 : IsPrimeNat 16927 :=
  primeNatOfCompact 16927 6 15 [2, 3, 7, 13, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime31 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1291 : IsPrimeNat 1291 :=
  primeNatOfCompact 1291 2 11 [2, 3, 5, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime43 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime59387 : IsPrimeNat 59387 :=
  primeNatOfCompact 59387 2 16 [2, 23, 1291] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime23 ((PrimeFactors.cons rosaPrime1291 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11887 : IsPrimeNat 11887 :=
  primeNatOfCompact 11887 3 14 [2, 3, 7, 283] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime283 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime59671 : IsPrimeNat 59671 :=
  primeNatOfCompact 59671 12 16 [2, 3, 3, 3, 5, 13, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4003 : IsPrimeNat 4003 :=
  primeNatOfCompact 4003 2 12 [2, 3, 23, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime23 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime120091 : IsPrimeNat 120091 :=
  primeNatOfCompact 120091 3 17 [2, 3, 5, 4003] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime4003 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6007 : IsPrimeNat 6007 :=
  primeNatOfCompact 6007 3 13 [2, 3, 7, 11, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime24029 : IsPrimeNat 24029 :=
  primeNatOfCompact 24029 2 15 [2, 2, 6007] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime6007 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2, 2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime30109 : IsPrimeNat 30109 :=
  primeNatOfCompact 30109 2 15 [2, 2, 3, 13, 193] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime193 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime120937 : IsPrimeNat 120937 :=
  primeNatOfCompact 120937 5 17 [2, 2, 2, 3, 5039] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5039 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime60493 : IsPrimeNat 60493 :=
  primeNatOfCompact 60493 2 16 [2, 2, 3, 71, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime71 ((PrimeFactors.cons rosaPrime71 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime20201 : IsPrimeNat 20201 :=
  primeNatOfCompact 20201 6 15 [2, 2, 2, 5, 5, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime101 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime121997 : IsPrimeNat 121997 :=
  primeNatOfCompact 121997 2 17 [2, 2, 7, 4357] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime4357 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime61001 : IsPrimeNat 61001 :=
  primeNatOfCompact 61001 3 16 [2, 2, 2, 5, 5, 5, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime61 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime61007 : IsPrimeNat 61007 :=
  primeNatOfCompact 61007 5 16 [2, 11, 47, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime47 ((PrimeFactors.cons rosaPrime59 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5563 : IsPrimeNat 5563 :=
  primeNatOfCompact 5563 2 13 [2, 3, 3, 3, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime103 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime122387 : IsPrimeNat 122387 :=
  primeNatOfCompact 122387 2 17 [2, 11, 5563] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime5563 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime122971 : IsPrimeNat 122971 :=
  primeNatOfCompact 122971 7 17 [2, 3, 5, 4099] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime4099 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime15439 : IsPrimeNat 15439 :=
  primeNatOfCompact 15439 3 14 [2, 3, 31, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime83 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime61757 : IsPrimeNat 61757 :=
  primeNatOfCompact 61757 2 16 [2, 2, 15439] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime15439 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime123527 : IsPrimeNat 123527 :=
  primeNatOfCompact 123527 5 17 [2, 13, 4751] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime4751 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1289 : IsPrimeNat 1289 :=
  primeNatOfCompact 1289 6 11 [2, 2, 2, 7, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime10313 : IsPrimeNat 10313 :=
  primeNatOfCompact 10313 3 14 [2, 2, 2, 1289] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime1289 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime20627 : IsPrimeNat 20627 :=
  primeNatOfCompact 20627 2 15 [2, 10313] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime10313 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime123787 : IsPrimeNat 123787 :=
  primeNatOfCompact 123787 3 17 [2, 3, 3, 13, 23, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime23 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime383 : IsPrimeNat 383 :=
  primeNatOfCompact 383 5 9 [2, 191] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime191 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime62047 : IsPrimeNat 62047 :=
  primeNatOfCompact 62047 3 16 [2, 3, 3, 3, 3, 383] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime383 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime577 : IsPrimeNat 577 :=
  primeNatOfCompact 577 5 10 [2, 2, 2, 2, 2, 2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3463 : IsPrimeNat 3463 :=
  primeNatOfCompact 3463 3 12 [2, 3, 577] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime577 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime124669 : IsPrimeNat 124669 :=
  primeNatOfCompact 124669 2 17 [2, 2, 3, 3, 3463] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3463 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime743 : IsPrimeNat 743 :=
  primeNatOfCompact 743 5 10 [2, 7, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime53 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime41609 : IsPrimeNat 41609 :=
  primeNatOfCompact 41609 3 16 [2, 2, 2, 7, 743] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime743 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime62987 : IsPrimeNat 62987 :=
  primeNatOfCompact 62987 2 16 [2, 7, 11, 409] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime409 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime18043 : IsPrimeNat 18043 :=
  primeNatOfCompact 18043 2 15 [2, 3, 31, 97] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime97 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime10529 : IsPrimeNat 10529 :=
  primeNatOfCompact 10529 3 14 [2, 2, 2, 2, 2, 7, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime47 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime21059 : IsPrimeNat 21059 :=
  primeNatOfCompact 21059 2 15 [2, 10529] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime10529 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1511 : IsPrimeNat 1511 :=
  primeNatOfCompact 1511 11 11 [2, 5, 151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime151 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime9067 : IsPrimeNat 9067 :=
  primeNatOfCompact 9067 3 14 [2, 3, 1511] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime1511 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime63493 : IsPrimeNat 63493 :=
  primeNatOfCompact 63493 2 16 [2, 2, 3, 11, 13, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime37 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime25409 : IsPrimeNat 25409 :=
  primeNatOfCompact 25409 3 15 [2, 2, 2, 2, 2, 2, 397] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime397 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2647 : IsPrimeNat 2647 :=
  primeNatOfCompact 2647 3 12 [2, 3, 3, 3, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime10589 : IsPrimeNat 10589 :=
  primeNatOfCompact 10589 2 14 [2, 2, 2647] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2647 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime42569 : IsPrimeNat 42569 :=
  primeNatOfCompact 42569 3 16 [2, 2, 2, 17, 313] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime313 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime18253 : IsPrimeNat 18253 :=
  primeNatOfCompact 18253 5 15 [2, 2, 3, 3, 3, 13, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2, 83] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime83 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime8017 : IsPrimeNat 8017 :=
  primeNatOfCompact 8017 5 13 [2, 2, 2, 2, 3, 167] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime167 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime32069 : IsPrimeNat 32069 :=
  primeNatOfCompact 32069 2 15 [2, 2, 8017] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime8017 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime21589 : IsPrimeNat 21589 :=
  primeNatOfCompact 21589 2 15 [2, 2, 3, 7, 257] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime257 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1019 : IsPrimeNat 1019 :=
  primeNatOfCompact 1019 2 10 [2, 509] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime509 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime32609 : IsPrimeNat 32609 :=
  primeNatOfCompact 32609 3 15 [2, 2, 2, 2, 2, 1019] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime1019 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime65287 : IsPrimeNat 65287 :=
  primeNatOfCompact 65287 3 16 [2, 3, 3, 3, 3, 13, 31] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime31 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1213 : IsPrimeNat 1213 :=
  primeNatOfCompact 1213 2 11 [2, 2, 3, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime101 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14557 : IsPrimeNat 14557 :=
  primeNatOfCompact 14557 2 14 [2, 2, 3, 1213] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime1213 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime65761 : IsPrimeNat 65761 :=
  primeNatOfCompact 65761 7 17 [2, 2, 2, 2, 2, 3, 5, 137] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime137 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime9473 : IsPrimeNat 9473 :=
  primeNatOfCompact 9473 3 14 [2, 2, 2, 2, 2, 2, 2, 2, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime37 (PrimeFactors.nil)))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime18947 : IsPrimeNat 18947 :=
  primeNatOfCompact 18947 2 15 [2, 9473] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime9473 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime33223 : IsPrimeNat 33223 :=
  primeNatOfCompact 33223 10 16 [2, 3, 7, 7, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime113 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime19013 : IsPrimeNat 19013 :=
  primeNatOfCompact 19013 2 15 [2, 2, 7, 7, 97] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime97 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4441 : IsPrimeNat 4441 :=
  primeNatOfCompact 4441 21 13 [2, 2, 2, 3, 5, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime37 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime26647 : IsPrimeNat 26647 :=
  primeNatOfCompact 26647 3 15 [2, 3, 4441] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime4441 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime26731 : IsPrimeNat 26731 :=
  primeNatOfCompact 26731 3 15 [2, 3, 3, 3, 3, 3, 5, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14869 : IsPrimeNat 14869 :=
  primeNatOfCompact 14869 2 14 [2, 2, 3, 3, 7, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime59 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime44701 : IsPrimeNat 44701 :=
  primeNatOfCompact 44701 2 16 [2, 2, 3, 5, 5, 149] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime149 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime44809 : IsPrimeNat 44809 :=
  primeNatOfCompact 44809 11 16 [2, 2, 2, 3, 1867] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime1867 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2251 : IsPrimeNat 2251 :=
  primeNatOfCompact 2251 7 12 [2, 3, 3, 5, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime22511 : IsPrimeNat 22511 :=
  primeNatOfCompact 22511 11 15 [2, 5, 2251] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime2251 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4519 : IsPrimeNat 4519 :=
  primeNatOfCompact 4519 3 13 [2, 3, 3, 251] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime251 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime135571 : IsPrimeNat 135571 :=
  primeNatOfCompact 135571 3 18 [2, 3, 5, 4519] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime4519 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime947 : IsPrimeNat 947 :=
  primeNatOfCompact 947 2 10 [2, 11, 43] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime43 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5683 : IsPrimeNat 5683 :=
  primeNatOfCompact 5683 2 13 [2, 3, 947] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime947 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime136393 : IsPrimeNat 136393 :=
  primeNatOfCompact 136393 5 18 [2, 2, 2, 3, 5683] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5683 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime8537 : IsPrimeNat 8537 :=
  primeNatOfCompact 8537 3 14 [2, 2, 2, 11, 97] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime97 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11399 : IsPrimeNat 11399 :=
  primeNatOfCompact 11399 11 14 [2, 41, 139] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime41 ((PrimeFactors.cons rosaPrime139 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime389 : IsPrimeNat 389 :=
  primeNatOfCompact 389 2 9 [2, 2, 97] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime97 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime17117 : IsPrimeNat 17117 :=
  primeNatOfCompact 17117 3 15 [2, 2, 11, 389] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime389 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1433 : IsPrimeNat 1433 :=
  primeNatOfCompact 1433 3 11 [2, 2, 2, 179] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime179 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime8599 : IsPrimeNat 8599 :=
  primeNatOfCompact 8599 3 14 [2, 3, 1433] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime1433 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime601 : IsPrimeNat 601 :=
  primeNatOfCompact 601 7 10 [2, 2, 2, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime27647 : IsPrimeNat 27647 :=
  primeNatOfCompact 27647 5 15 [2, 23, 601] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime23 ((PrimeFactors.cons rosaPrime601 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime15391 : IsPrimeNat 15391 :=
  primeNatOfCompact 15391 12 14 [2, 3, 3, 3, 3, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4951 : IsPrimeNat 4951 :=
  primeNatOfCompact 4951 6 13 [2, 3, 3, 5, 5, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime138629 : IsPrimeNat 138629 :=
  primeNatOfCompact 138629 2 18 [2, 2, 7, 4951] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime4951 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5801 : IsPrimeNat 5801 :=
  primeNatOfCompact 5801 3 13 [2, 2, 2, 5, 5, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime34807 : IsPrimeNat 34807 :=
  primeNatOfCompact 34807 3 16 [2, 3, 5801] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5801 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14009 : IsPrimeNat 14009 :=
  primeNatOfCompact 14009 3 14 [2, 2, 2, 17, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime103 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime439 : IsPrimeNat 439 :=
  primeNatOfCompact 439 15 9 [2, 3, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime73 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime28097 : IsPrimeNat 28097 :=
  primeNatOfCompact 28097 3 15 [2, 2, 2, 2, 2, 2, 439] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime439 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime140639 : IsPrimeNat 140639 :=
  primeNatOfCompact 140639 7 18 [2, 19, 3701] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime19 ((PrimeFactors.cons rosaPrime3701 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime141161 : IsPrimeNat 141161 :=
  primeNatOfCompact 141161 3 18 [2, 2, 2, 5, 3529] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime3529 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime15739 : IsPrimeNat 15739 :=
  primeNatOfCompact 15739 2 14 [2, 3, 43, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime43 ((PrimeFactors.cons rosaPrime61 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4729 : IsPrimeNat 4729 :=
  primeNatOfCompact 4729 17 13 [2, 2, 2, 3, 197] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime197 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime141871 : IsPrimeNat 141871 :=
  primeNatOfCompact 141871 6 18 [2, 3, 5, 4729] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime4729 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime70991 : IsPrimeNat 70991 :=
  primeNatOfCompact 70991 7 17 [2, 5, 31, 229] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime229 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime142559 : IsPrimeNat 142559 :=
  primeNatOfCompact 142559 7 18 [2, 13, 5483] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime5483 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4801 : IsPrimeNat 4801 :=
  primeNatOfCompact 4801 7 13 [2, 2, 2, 2, 2, 2, 3, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 (PrimeFactors.nil)))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime144031 : IsPrimeNat 144031 :=
  primeNatOfCompact 144031 6 18 [2, 3, 5, 4801] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime4801 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime72091 : IsPrimeNat 72091 :=
  primeNatOfCompact 72091 2 17 [2, 3, 3, 3, 3, 5, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime89 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6581 : IsPrimeNat 6581 :=
  primeNatOfCompact 6581 14 13 [2, 2, 5, 7, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime47 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime13163 : IsPrimeNat 13163 :=
  primeNatOfCompact 13163 2 14 [2, 6581] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime6581 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime28961 : IsPrimeNat 28961 :=
  primeNatOfCompact 28961 3 15 [2, 2, 2, 2, 2, 5, 181] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime181 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime72643 : IsPrimeNat 72643 :=
  primeNatOfCompact 72643 2 17 [2, 3, 12107] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime12107 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1013 : IsPrimeNat 1013 :=
  primeNatOfCompact 1013 3 10 [2, 2, 11, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2027 : IsPrimeNat 2027 :=
  primeNatOfCompact 2027 2 11 [2, 1013] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime1013 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime16217 : IsPrimeNat 16217 :=
  primeNatOfCompact 16217 3 14 [2, 2, 2, 2027] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2027 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime227 : IsPrimeNat 227 :=
  primeNatOfCompact 227 2 8 [2, 113] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime113 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11351 : IsPrimeNat 11351 :=
  primeNatOfCompact 11351 7 14 [2, 5, 5, 227] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime227 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime148139 : IsPrimeNat 148139 :=
  primeNatOfCompact 148139 2 18 [2, 17, 4357] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime4357 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime12409 : IsPrimeNat 12409 :=
  primeNatOfCompact 12409 7 14 [2, 2, 2, 3, 11, 47] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime47 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime691 : IsPrimeNat 691 :=
  primeNatOfCompact 691 3 10 [2, 3, 5, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime24877 : IsPrimeNat 24877 :=
  primeNatOfCompact 24877 5 15 [2, 2, 3, 3, 691] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime691 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime149969 : IsPrimeNat 149969 :=
  primeNatOfCompact 149969 3 18 [2, 2, 2, 2, 7, 13, 103] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime103 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6841 : IsPrimeNat 6841 :=
  primeNatOfCompact 6841 22 13 [2, 2, 2, 3, 3, 5, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime150503 : IsPrimeNat 150503 :=
  primeNatOfCompact 150503 5 18 [2, 11, 6841] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime6841 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1181 : IsPrimeNat 1181 :=
  primeNatOfCompact 1181 7 11 [2, 2, 5, 59] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime59 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime151169 : IsPrimeNat 151169 :=
  primeNatOfCompact 151169 3 18 [2, 2, 2, 2, 2, 2, 2, 1181] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime1181 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime151769 : IsPrimeNat 151769 :=
  primeNatOfCompact 151769 3 18 [2, 2, 2, 61, 311] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime61 ((PrimeFactors.cons rosaPrime311 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11701 : IsPrimeNat 11701 :=
  primeNatOfCompact 11701 6 14 [2, 2, 3, 3, 5, 5, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime8963 : IsPrimeNat 8963 :=
  primeNatOfCompact 8963 2 14 [2, 4481] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime4481 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime19163 : IsPrimeNat 19163 :=
  primeNatOfCompact 19163 2 15 [2, 11, 13, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime67 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime38327 : IsPrimeNat 38327 :=
  primeNatOfCompact 38327 5 16 [2, 19163] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime19163 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2843 : IsPrimeNat 2843 :=
  primeNatOfCompact 2843 2 12 [2, 7, 7, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime153523 : IsPrimeNat 153523 :=
  primeNatOfCompact 153523 3 18 [2, 3, 3, 3, 2843] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime2843 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11813 : IsPrimeNat 11813 :=
  primeNatOfCompact 11813 2 14 [2, 2, 2953] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2953 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime10243 : IsPrimeNat 10243 :=
  primeNatOfCompact 10243 7 14 [2, 3, 3, 569] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime569 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime76831 : IsPrimeNat 76831 :=
  primeNatOfCompact 76831 29 17 [2, 3, 5, 13, 197] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime197 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5153 : IsPrimeNat 5153 :=
  primeNatOfCompact 5153 5 13 [2, 2, 2, 2, 2, 7, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime154591 : IsPrimeNat 154591 :=
  primeNatOfCompact 154591 6 18 [2, 3, 5, 5153] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5153 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime15497 : IsPrimeNat 15497 :=
  primeNatOfCompact 15497 3 14 [2, 2, 2, 13, 149] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime149 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime155443 : IsPrimeNat 155443 :=
  primeNatOfCompact 155443 5 18 [2, 3, 7, 3701] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime3701 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime11131 : IsPrimeNat 11131 :=
  primeNatOfCompact 11131 2 14 [2, 3, 5, 7, 53] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime53 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime51977 : IsPrimeNat 51977 :=
  primeNatOfCompact 51977 3 16 [2, 2, 2, 73, 89] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime73 ((PrimeFactors.cons rosaPrime89 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3251 : IsPrimeNat 3251 :=
  primeNatOfCompact 3251 6 12 [2, 5, 5, 5, 13] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime13 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime19507 : IsPrimeNat 19507 :=
  primeNatOfCompact 19507 2 15 [2, 3, 3251] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3251 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1259 : IsPrimeNat 1259 :=
  primeNatOfCompact 1259 2 11 [2, 17, 37] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime37 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime78059 : IsPrimeNat 78059 :=
  primeNatOfCompact 78059 2 17 [2, 31, 1259] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime1259 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime39157 : IsPrimeNat 39157 :=
  primeNatOfCompact 39157 6 16 [2, 2, 3, 13, 251] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime251 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime39181 : IsPrimeNat 39181 :=
  primeNatOfCompact 39181 6 16 [2, 2, 3, 5, 653] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime653 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime7841 : IsPrimeNat 7841 :=
  primeNatOfCompact 7841 12 13 [2, 2, 2, 2, 2, 5, 7, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime15683 : IsPrimeNat 15683 :=
  primeNatOfCompact 15683 2 14 [2, 7841] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime7841 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime14293 : IsPrimeNat 14293 :=
  primeNatOfCompact 14293 6 14 [2, 2, 3, 3, 397] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime397 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1747 : IsPrimeNat 1747 :=
  primeNatOfCompact 1747 2 11 [2, 3, 3, 97] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime97 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime17471 : IsPrimeNat 17471 :=
  primeNatOfCompact 17471 11 15 [2, 5, 1747] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime1747 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime7879 : IsPrimeNat 7879 :=
  primeNatOfCompact 7879 3 13 [2, 3, 13, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime101 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime78791 : IsPrimeNat 78791 :=
  primeNatOfCompact 78791 11 17 [2, 5, 7879] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7879 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime157813 : IsPrimeNat 157813 :=
  primeNatOfCompact 157813 2 18 [2, 2, 3, 13151] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime13151 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2399 : IsPrimeNat 2399 :=
  primeNatOfCompact 2399 11 12 [2, 11, 109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime109 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4799 : IsPrimeNat 4799 :=
  primeNatOfCompact 4799 7 13 [2, 2399] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2399 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4831 : IsPrimeNat 4831 :=
  primeNatOfCompact 4831 3 13 [2, 3, 5, 7, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4937 : IsPrimeNat 4937 :=
  primeNatOfCompact 4937 3 13 [2, 2, 2, 617] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime617 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4967 : IsPrimeNat 4967 :=
  primeNatOfCompact 4967 5 13 [2, 13, 191] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime191 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime4999 : IsPrimeNat 4999 :=
  primeNatOfCompact 4999 3 13 [2, 3, 7, 7, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime281 : IsPrimeNat 281 :=
  primeNatOfCompact 281 3 9 [2, 2, 2, 5, 7] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5059 : IsPrimeNat 5059 :=
  primeNatOfCompact 5059 2 13 [2, 3, 3, 281] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime281 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime853 : IsPrimeNat 853 :=
  primeNatOfCompact 853 2 10 [2, 2, 3, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime71 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5119 : IsPrimeNat 5119 :=
  primeNatOfCompact 5119 3 13 [2, 3, 853] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime853 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2, 2, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime67 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5381 : IsPrimeNat 5381 :=
  primeNatOfCompact 5381 3 13 [2, 2, 5, 269] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime269 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime2699 : IsPrimeNat 2699 :=
  primeNatOfCompact 2699 2 12 [2, 19, 71] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime19 ((PrimeFactors.cons rosaPrime71 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5399 : IsPrimeNat 5399 :=
  primeNatOfCompact 5399 7 13 [2, 2699] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime2699 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5569 : IsPrimeNat 5569 :=
  primeNatOfCompact 5569 13 13 [2, 2, 2, 2, 2, 2, 3, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5669 : IsPrimeNat 5669 :=
  primeNatOfCompact 5669 3 13 [2, 2, 13, 109] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime13 ((PrimeFactors.cons rosaPrime109 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime5741 : IsPrimeNat 5741 :=
  primeNatOfCompact 5741 2 13 [2, 2, 5, 7, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime41 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3023 : IsPrimeNat 3023 :=
  primeNatOfCompact 3023 5 12 [2, 1511] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime1511 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6047 : IsPrimeNat 6047 :=
  primeNatOfCompact 6047 5 13 [2, 3023] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3023 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6091 : IsPrimeNat 6091 :=
  primeNatOfCompact 6091 7 13 [2, 3, 5, 7, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6121 : IsPrimeNat 6121 :=
  primeNatOfCompact 6121 7 13 [2, 2, 2, 3, 3, 5, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6133 : IsPrimeNat 6133 :=
  primeNatOfCompact 6133 5 13 [2, 2, 3, 7, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime7 ((PrimeFactors.cons rosaPrime73 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6151 : IsPrimeNat 6151 :=
  primeNatOfCompact 6151 3 13 [2, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime41 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6211 : IsPrimeNat 6211 :=
  primeNatOfCompact 6211 2 13 [2, 3, 3, 3, 5, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6257 : IsPrimeNat 6257 :=
  primeNatOfCompact 6257 3 13 [2, 2, 2, 2, 17, 23] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime23 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6263 : IsPrimeNat 6263 :=
  primeNatOfCompact 6263 5 13 [2, 31, 101] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime31 ((PrimeFactors.cons rosaPrime101 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime1567 : IsPrimeNat 1567 :=
  primeNatOfCompact 1567 3 11 [2, 3, 3, 3, 29] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime29 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6269 : IsPrimeNat 6269 :=
  primeNatOfCompact 6269 2 13 [2, 2, 1567] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime1567 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6271 : IsPrimeNat 6271 :=
  primeNatOfCompact 6271 11 13 [2, 3, 5, 11, 19] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime5 ((PrimeFactors.cons rosaPrime11 ((PrimeFactors.cons rosaPrime19 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6299 : IsPrimeNat 6299 :=
  primeNatOfCompact 6299 2 13 [2, 47, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime47 ((PrimeFactors.cons rosaPrime67 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6529 : IsPrimeNat 6529 :=
  primeNatOfCompact 6529 7 13 [2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3 ((PrimeFactors.cons rosaPrime17 (PrimeFactors.nil)))))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3299 : IsPrimeNat 3299 :=
  primeNatOfCompact 3299 2 12 [2, 17, 97] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime17 ((PrimeFactors.cons rosaPrime97 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6599 : IsPrimeNat 6599 :=
  primeNatOfCompact 6599 13 13 [2, 3299] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3299 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime3359 : IsPrimeNat 3359 :=
  primeNatOfCompact 3359 11 12 [2, 23, 73] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime23 ((PrimeFactors.cons rosaPrime73 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6719 : IsPrimeNat 6719 :=
  primeNatOfCompact 6719 11 13 [2, 3359] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime3359 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime857 : IsPrimeNat 857 :=
  primeNatOfCompact 857 3 10 [2, 2, 2, 107] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime107 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem rosaPrime6857 : IsPrimeNat 6857 :=
  primeNatOfCompact 6857 3 13 [2, 2, 2, 857] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons rosaPrime857 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Erdos287
