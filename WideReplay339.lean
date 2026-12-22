module

public import CompactPrime
public import WideReplay318

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6227401 : IsPrimeNat 6227401 :=
  primeNatOfCompact 6227401 7 23 [2,2,2,3,5,5,97,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime107 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74728813 : IsPrimeNat 74728813 :=
  primeNatOfCompact 74728813 23 27 [2,2,3,6227401]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6227401 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw318 : intervalExcluded (runQ 74728813 472 1) 4556339133780954577507189668486944405081793273737459976229467378388534271987248158785144380441219114058673825158896012096004889175118793862195435274235 :=
  replay_one_prime 74728813 472 1 3 2 500 6 4556339133780954577507189668486944405081793273737459976229467378388534271987248158785144380441219114058673825158896012096004889175118793862195435274235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74728813.2 (lucasChecks_of_half (74728813) (runP 74728813 472) 3 500 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74728813 472) (runQ 74728813 472 1) 2 500 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain318 : intervalExcluded (runQ 95357623 52 1) 4556339133780954577507189668486944405081793273737459976229467378388534271987248158785144380441219114058673825158896012096004889175118793862195435274235 :=
  intervalExcluded_join _ 1825477996027114282387749090000180207592443447430522310385559281627620141567451642037519406039454278767470387604963440701189225698538572982233302302730 _ _ widereplayChain317 rw318 (by decide +kernel)
private theorem smallPrime39367 : IsPrimeNat 39367 :=
  primeNatOfCompact 39367 3 16 [2,3,3,3,3,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92512451 : IsPrimeNat 92512451 :=
  primeNatOfCompact 92512451 2 27 [2,5,5,47,39367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime39367 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw319 : intervalExcluded (runQ 92512451 473 1) 11281273820133955696174635782147501484196023593436880976963725239400436771263607998549391893150869174641285239603496298894164413010912078487194917928955 :=
  replay_one_prime 92512451 473 1 3 2 501 6 11281273820133955696174635782147501484196023593436880976963725239400436771263607998549391893150869174641285239603496298894164413010912078487194917928955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92512451.2 (lucasChecks_of_half (92512451) (runP 92512451 473) 3 501 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92512451 473) (runQ 92512451 473 1) 2 501 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain319 : intervalExcluded (runQ 95357623 52 1) 11281273820133955696174635782147501484196023593436880976963725239400436771263607998549391893150869174641285239603496298894164413010912078487194917928955 :=
  intervalExcluded_join _ 4556339133780954577507189668486944405081793273737459976229467378388534271987248158785144380441219114058673825158896012096004889175118793862195435274235 _ _ widereplayChain318 rw319 (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime227 : IsPrimeNat 227 :=
  primeNatOfCompact 227 2 8 [2,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94433 : IsPrimeNat 94433 :=
  primeNatOfCompact 94433 5 17 [2,2,2,2,2,13,227]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime227 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115585993 : IsPrimeNat 115585993 :=
  primeNatOfCompact 115585993 5 27 [2,2,2,3,3,17,94433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime94433 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw320 : intervalExcluded (runQ 115585993 474 1) 28189875475358158269103724822788461880007290990459871624094410962590585970751504471005184405199536057346559182953936567511475738182061405499598370242555 :=
  replay_one_prime 115585993 474 1 3 2 502 6 28189875475358158269103724822788461880007290990459871624094410962590585970751504471005184405199536057346559182953936567511475738182061405499598370242555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115585993.2 (lucasChecks_of_half (115585993) (runP 115585993 474) 3 502 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115585993 474) (runQ 115585993 474 1) 2 502 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain320 : intervalExcluded (runQ 95357623 52 1) 28189875475358158269103724822788461880007290990459871624094410962590585970751504471005184405199536057346559182953936567511475738182061405499598370242555 :=
  intervalExcluded_join _ 11281273820133955696174635782147501484196023593436880976963725239400436771263607998549391893150869174641285239603496298894164413010912078487194917928955 _ _ widereplayChain319 rw320 (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime499 : IsPrimeNat 499 :=
  primeNatOfCompact 499 7 9 [2,3,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1997 : IsPrimeNat 1997 :=
  primeNatOfCompact 1997 2 11 [2,2,499]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime499 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71820109 : IsPrimeNat 71820109 :=
  primeNatOfCompact 71820109 2 27 [2,2,3,3,3,3,3,37,1997]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime1997 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw321 : intervalExcluded (runQ 71820109 474 3) 70063850360714545781556104261826016104372389126061180792675030152625874202360968184841555448557883527913633316960911215522802880348698029100268383109130 :=
  replay_one_prime 71820109 474 3 3 3 504 24 70063850360714545781556104261826016104372389126061180792675030152625874202360968184841555448557883527913633316960911215522802880348698029100268383109130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71820109.2 (lucasChecks_of_half (71820109) (runP 71820109 474) 3 504 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71820109 474) (runQ 71820109 474 3) 3 504 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain321 : intervalExcluded (runQ 95357623 52 1) 70063850360714545781556104261826016104372389126061180792675030152625874202360968184841555448557883527913633316960911215522802880348698029100268383109130 :=
  intervalExcluded_join _ 28189875475358158269103724822788461880007290990459871624094410962590585970751504471005184405199536057346559182953936567511475738182061405499598370242555 _ _ widereplayChain320 rw321 (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4013 : IsPrimeNat 4013 :=
  primeNatOfCompact 4013 2 12 [2,2,17,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89530031 : IsPrimeNat 89530031 :=
  primeNatOfCompact 89530031 13 27 [2,5,23,97,4013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime4013 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw322 : intervalExcluded (runQ 89530031 477 1) 174681402802497402669595983008060189338642168699585806094078749518203300101910949613815768210477269466369006936208999819646729388408703900880627470172155 :=
  replay_one_prime 89530031 477 1 3 2 505 6 174681402802497402669595983008060189338642168699585806094078749518203300101910949613815768210477269466369006936208999819646729388408703900880627470172155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89530031.2 (lucasChecks_of_half (89530031) (runP 89530031 477) 3 505 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89530031 477) (runQ 89530031 477 1) 2 505 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain322 : intervalExcluded (runQ 95357623 52 1) 174681402802497402669595983008060189338642168699585806094078749518203300101910949613815768210477269466369006936208999819646729388408703900880627470172155 :=
  intervalExcluded_join _ 70063850360714545781556104261826016104372389126061180792675030152625874202360968184841555448557883527913633316960911215522802880348698029100268383109130 _ _ widereplayChain321 rw322 (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime907 : IsPrimeNat 907 :=
  primeNatOfCompact 907 2 10 [2,3,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime151 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79817 : IsPrimeNat 79817 :=
  primeNatOfCompact 79817 3 17 [2,2,2,11,907]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime907 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime111584167 : IsPrimeNat 111584167 :=
  primeNatOfCompact 111584167 3 27 [2,3,233,79817]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime233 (PrimeFactors.cons smallPrime79817 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw323 : intervalExcluded (runQ 111584167 478 1) 435422139463084474896483482519972555649280793958772457434562954577562171926931387320453495369194874641321639966685667355089613072512053085950911436554235 :=
  replay_one_prime 111584167 478 1 3 2 506 6 435422139463084474896483482519972555649280793958772457434562954577562171926931387320453495369194874641321639966685667355089613072512053085950911436554235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime111584167.2 (lucasChecks_of_half (111584167) (runP 111584167 478) 3 506 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111584167 478) (runQ 111584167 478 1) 2 506 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain323 : intervalExcluded (runQ 95357623 52 1) 435422139463084474896483482519972555649280793958772457434562954577562171926931387320453495369194874641321639966685667355089613072512053085950911436554235 :=
  intervalExcluded_join _ 174681402802497402669595983008060189338642168699585806094078749518203300101910949613815768210477269466369006936208999819646729388408703900880627470172155 _ _ widereplayChain322 rw323 (by decide +kernel)
private theorem smallPrime631 : IsPrimeNat 631 :=
  primeNatOfCompact 631 3 10 [2,3,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime22717 : IsPrimeNat 22717 :=
  primeNatOfCompact 22717 2 15 [2,2,3,3,631]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime631 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69650323 : IsPrimeNat 69650323 :=
  primeNatOfCompact 69650323 2 27 [2,3,7,73,22717]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime22717 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw324 : intervalExcluded (runQ 69650323 480 1) 1087153974271453054906094916554996281940533087169076607215110048728025503019341571128373094686217526495943151883523617495035733678792867408496323450634235 :=
  replay_one_prime 69650323 480 1 3 2 508 6 1087153974271453054906094916554996281940533087169076607215110048728025503019341571128373094686217526495943151883523617495035733678792867408496323450634235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69650323.2 (lucasChecks_of_half (69650323) (runP 69650323 480) 3 508 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69650323 480) (runQ 69650323 480 1) 2 508 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain324 : intervalExcluded (runQ 95357623 52 1) 1087153974271453054906094916554996281940533087169076607215110048728025503019341571128373094686217526495943151883523617495035733678792867408496323450634235 :=
  intervalExcluded_join _ 435422139463084474896483482519972555649280793958772457434562954577562171926931387320453495369194874641321639966685667355089613072512053085950911436554235 _ _ widereplayChain323 rw324 (by decide +kernel)
private theorem smallPrime521 : IsPrimeNat 521 :=
  primeNatOfCompact 521 3 10 [2,2,2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16673 : IsPrimeNat 16673 :=
  primeNatOfCompact 16673 3 15 [2,2,2,2,2,521]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime521 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8703307 : IsPrimeNat 8703307 :=
  primeNatOfCompact 8703307 5 24 [2,3,3,29,16673]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime16673 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87033071 : IsPrimeNat 87033071 :=
  primeNatOfCompact 87033071 11 27 [2,5,8703307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime8703307 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw325 : intervalExcluded (runQ 87033071 481 1) 2716953632237988243092829797939919584030254503010285633856767186672191119460941174192896296096582142338831696440014922303297492441017705645306096344104955 :=
  replay_one_prime 87033071 481 1 3 2 509 6 2716953632237988243092829797939919584030254503010285633856767186672191119460941174192896296096582142338831696440014922303297492441017705645306096344104955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87033071.2 (lucasChecks_of_half (87033071) (runP 87033071 481) 3 509 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87033071 481) (runQ 87033071 481 1) 2 509 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain325 : intervalExcluded (runQ 95357623 52 1) 2716953632237988243092829797939919584030254503010285633856767186672191119460941174192896296096582142338831696440014922303297492441017705645306096344104955 :=
  intervalExcluded_join _ 1087153974271453054906094916554996281940533087169076607215110048728025503019341571128373094686217526495943151883523617495035733678792867408496323450634235 _ _ widereplayChain324 rw325 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4271 : IsPrimeNat 4271 :=
  primeNatOfCompact 4271 7 13 [2,5,7,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8543 : IsPrimeNat 8543 :=
  primeNatOfCompact 8543 5 14 [2,4271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4271 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108103123 : IsPrimeNat 108103123 :=
  primeNatOfCompact 108103123 2 27 [2,3,3,19,37,8543]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime8543 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw326 : intervalExcluded (runQ 108103123 480 3) 6749415350197627941121785305375798434195926241881658482255580009653751900047139953260734509142466987356064467874598961757624573099182201178499591396392970 :=
  replay_one_prime 108103123 480 3 3 3 510 24 6749415350197627941121785305375798434195926241881658482255580009653751900047139953260734509142466987356064467874598961757624573099182201178499591396392970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108103123.2 (lucasChecks_of_half (108103123) (runP 108103123 480) 3 510 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108103123 480) (runQ 108103123 480 3) 3 510 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain326 : intervalExcluded (runQ 95357623 52 1) 6749415350197627941121785305375798434195926241881658482255580009653751900047139953260734509142466987356064467874598961757624573099182201178499591396392970 :=
  intervalExcluded_join _ 2716953632237988243092829797939919584030254503010285633856767186672191119460941174192896296096582142338831696440014922303297492441017705645306096344104955 _ _ widereplayChain325 rw326 (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2687 : IsPrimeNat 2687 :=
  primeNatOfCompact 2687 5 12 [2,17,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime79 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime854467 : IsPrimeNat 854467 :=
  primeNatOfCompact 854467 5 20 [2,3,53,2687]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime2687 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime66648427 : IsPrimeNat 66648427 :=
  primeNatOfCompact 66648427 2 26 [2,3,13,854467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime854467 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw327 : intervalExcluded (runQ 66648427 484 1) 16644770429447298813264279369061765570203609893099353216411400792410682854607377207175836202214529680394546444118327795469103443148705655615316274876252155 :=
  replay_one_prime 66648427 484 1 3 2 511 6 16644770429447298813264279369061765570203609893099353216411400792410682854607377207175836202214529680394546444118327795469103443148705655615316274876252155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime66648427.2 (lucasChecks_of_half (66648427) (runP 66648427 484) 3 511 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 66648427 484) (runQ 66648427 484 1) 2 511 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain327 : intervalExcluded (runQ 95357623 52 1) 16644770429447298813264279369061765570203609893099353216411400792410682854607377207175836202214529680394546444118327795469103443148705655615316274876252155 :=
  intervalExcluded_join _ 6749415350197627941121785305375798434195926241881658482255580009653751900047139953260734509142466987356064467874598961757624573099182201178499591396392970 _ _ widereplayChain326 rw327 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1811 : IsPrimeNat 1811 :=
  primeNatOfCompact 1811 6 11 [2,5,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3623 : IsPrimeNat 3623 :=
  primeNatOfCompact 3623 5 12 [2,1811]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1811 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7247 : IsPrimeNat 7247 :=
  primeNatOfCompact 7247 5 13 [2,3623]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3623 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83195561 : IsPrimeNat 83195561 :=
  primeNatOfCompact 83195561 3 27 [2,2,2,5,7,41,7247]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime7247 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw328 : intervalExcluded (runQ 83195561 483 3) 41554499511116112153829405857390141563688343590811249591126911238893944263144940584707480597774565305542019551608605296144358189272439196285578883377397770 :=
  replay_one_prime 83195561 483 3 3 3 513 24 41554499511116112153829405857390141563688343590811249591126911238893944263144940584707480597774565305542019551608605296144358189272439196285578883377397770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83195561.2 (lucasChecks_of_half (83195561) (runP 83195561 483) 3 513 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83195561 483) (runQ 83195561 483 3) 3 513 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain328 : intervalExcluded (runQ 95357623 52 1) 41554499511116112153829405857390141563688343590811249591126911238893944263144940584707480597774565305542019551608605296144358189272439196285578883377397770 :=
  intervalExcluded_join _ 16644770429447298813264279369061765570203609893099353216411400792410682854607377207175836202214529680394546444118327795469103443148705655615316274876252155 _ _ widereplayChain327 rw328 (by decide +kernel)
private theorem smallPrime367 : IsPrimeNat 367 :=
  primeNatOfCompact 367 6 9 [2,3,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103198933 : IsPrimeNat 103198933 :=
  primeNatOfCompact 103198933 2 27 [2,2,3,3,73,107,367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime367 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw329 : intervalExcluded (runQ 103198933 486 1) 103091558235810307556758383984131383502338270262018175758223050084115981815857437218079654870252928856883491762045970221421952527076000397762791792506306555 :=
  replay_one_prime 103198933 486 1 3 2 514 6 103091558235810307556758383984131383502338270262018175758223050084115981815857437218079654870252928856883491762045970221421952527076000397762791792506306555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103198933.2 (lucasChecks_of_half (103198933) (runP 103198933 486) 3 514 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103198933 486) (runQ 103198933 486 1) 2 514 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain329 : intervalExcluded (runQ 95357623 52 1) 103091558235810307556758383984131383502338270262018175758223050084115981815857437218079654870252928856883491762045970221421952527076000397762791792506306555 :=
  intervalExcluded_join _ 41554499511116112153829405857390141563688343590811249591126911238893944263144940584707480597774565305542019551608605296144358189272439196285578883377397770 _ _ widereplayChain328 rw329 (by decide +kernel)
private theorem smallPrime953 : IsPrimeNat 953 :=
  primeNatOfCompact 953 3 10 [2,2,2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1907 : IsPrimeNat 1907 :=
  primeNatOfCompact 1907 2 11 [2,953]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime953 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime381401 : IsPrimeNat 381401 :=
  primeNatOfCompact 381401 3 19 [2,2,2,5,5,1907]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1907 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128913539 : IsPrimeNat 128913539 :=
  primeNatOfCompact 128913539 2 27 [2,13,13,381401]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime381401 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw330 : intervalExcluded (runQ 128913539 487 1) 257558818233186641180101477353749316153349011750251726329700361101943542426777388313752489925896634688191503563756650505914000342529908390448361951419432955 :=
  replay_one_prime 128913539 487 1 3 2 515 6 257558818233186641180101477353749316153349011750251726329700361101943542426777388313752489925896634688191503563756650505914000342529908390448361951419432955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128913539.2 (lucasChecks_of_half (128913539) (runP 128913539 487) 3 515 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128913539 487) (runQ 128913539 487 1) 2 515 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain330 : intervalExcluded (runQ 95357623 52 1) 257558818233186641180101477353749316153349011750251726329700361101943542426777388313752489925896634688191503563756650505914000342529908390448361951419432955 :=
  intervalExcluded_join _ 103091558235810307556758383984131383502338270262018175758223050084115981815857437218079654870252928856883491762045970221421952527076000397762791792506306555 _ _ widereplayChain329 rw330 (by decide +kernel)
private theorem smallPrime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2,2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1820999 : IsPrimeNat 1820999 :=
  primeNatOfCompact 1820999 11 21 [2,19,173,277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime173 (PrimeFactors.cons smallPrime277 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80123957 : IsPrimeNat 80123957 :=
  primeNatOfCompact 80123957 2 27 [2,2,11,1820999]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1820999 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw331 : intervalExcluded (runQ 80123957 487 3) 640324727322447098776456056400042946497662797806510115578059789540541494554137936119290217033463805355661345680930677842918628093604711327961410281846865930 :=
  replay_one_prime 80123957 487 3 3 3 517 24 640324727322447098776456056400042946497662797806510115578059789540541494554137936119290217033463805355661345680930677842918628093604711327961410281846865930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80123957.2 (lucasChecks_of_half (80123957) (runP 80123957 487) 3 517 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80123957 487) (runQ 80123957 487 3) 3 517 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain331 : intervalExcluded (runQ 95357623 52 1) 640324727322447098776456056400042946497662797806510115578059789540541494554137936119290217033463805355661345680930677842918628093604711327961410281846865930 :=
  intervalExcluded_join _ 257558818233186641180101477353749316153349011750251726329700361101943542426777388313752489925896634688191503563756650505914000342529908390448361951419432955 _ _ widereplayChain330 rw331 (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2683 : IsPrimeNat 2683 :=
  primeNatOfCompact 2683 2 12 [2,3,3,149]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime149 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123419 : IsPrimeNat 123419 :=
  primeNatOfCompact 123419 2 17 [2,23,2683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime2683 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99969391 : IsPrimeNat 99969391 :=
  primeNatOfCompact 99969391 6 27 [2,3,3,3,3,5,123419]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime123419 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw332 : intervalExcluded (runQ 99969391 488 3) 1597846023322739716771580741988914644722724635780855208877870325899059204497525902367561461027023496654015805284382551829629904900307257320980876103694417930 :=
  replay_one_prime 99969391 488 3 3 3 518 24 1597846023322739716771580741988914644722724635780855208877870325899059204497525902367561461027023496654015805284382551829629904900307257320980876103694417930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99969391.2 (lucasChecks_of_half (99969391) (runP 99969391 488) 3 518 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99969391 488) (runQ 99969391 488 3) 3 518 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain332 : intervalExcluded (runQ 95357623 52 1) 1597846023322739716771580741988914644722724635780855208877870325899059204497525902367561461027023496654015805284382551829629904900307257320980876103694417930 :=
  intervalExcluded_join _ 640324727322447098776456056400042946497662797806510115578059789540541494554137936119290217033463805355661345680930677842918628093604711327961410281846865930 _ _ widereplayChain331 rw332 (by decide +kernel)
private theorem smallPrime1013 : IsPrimeNat 1013 :=
  primeNatOfCompact 1013 3 10 [2,2,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime20261 : IsPrimeNat 20261 :=
  primeNatOfCompact 20261 2 15 [2,2,5,1013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1013 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime62403881 : IsPrimeNat 62403881 :=
  primeNatOfCompact 62403881 3 26 [2,2,2,5,7,11,20261]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime20261 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124807763 : IsPrimeNat 124807763 :=
  primeNatOfCompact 124807763 2 27 [2,62403881]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime62403881 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw333 : intervalExcluded (runQ 124807763 489 3) 3989692960905542999286943228083016082508355323616971855854253139934453399198875722050797522929683250062525590941878702253726154008682253528922590161267589130 :=
  replay_one_prime 124807763 489 3 3 3 519 24 3989692960905542999286943228083016082508355323616971855854253139934453399198875722050797522929683250062525590941878702253726154008682253528922590161267589130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124807763.2 (lucasChecks_of_half (124807763) (runP 124807763 489) 3 519 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124807763 489) (runQ 124807763 489 3) 3 519 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain333 : intervalExcluded (runQ 95357623 52 1) 3989692960905542999286943228083016082508355323616971855854253139934453399198875722050797522929683250062525590941878702253726154008682253528922590161267589130 :=
  intervalExcluded_join _ 1597846023322739716771580741988914644722724635780855208877870325899059204497525902367561461027023496654015805284382551829629904900307257320980876103694417930 _ _ widereplayChain332 rw333 (by decide +kernel)
private theorem smallPrime281 : IsPrimeNat 281 :=
  primeNatOfCompact 281 3 9 [2,2,2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime563 : IsPrimeNat 563 :=
  primeNatOfCompact 563 2 10 [2,281]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime281 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19447147 : IsPrimeNat 19447147 :=
  primeNatOfCompact 19447147 2 25 [2,3,3,19,101,563]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime563 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77788589 : IsPrimeNat 77788589 :=
  primeNatOfCompact 77788589 2 27 [2,2,19447147]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19447147 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw334 : intervalExcluded (runQ 77788589 493 1) 9946579556019263070787009293185809152676906526553243875370596664065541577247379165178618757341086427109442783483265388146360014888884315676907340415044157435 :=
  replay_one_prime 77788589 493 1 3 2 521 6 9946579556019263070787009293185809152676906526553243875370596664065541577247379165178618757341086427109442783483265388146360014888884315676907340415044157435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77788589.2 (lucasChecks_of_half (77788589) (runP 77788589 493) 3 521 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77788589 493) (runQ 77788589 493 1) 2 521 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain334 : intervalExcluded (runQ 95357623 52 1) 9946579556019263070787009293185809152676906526553243875370596664065541577247379165178618757341086427109442783483265388146360014888884315676907340415044157435 :=
  intervalExcluded_join _ 3989692960905542999286943228083016082508355323616971855854253139934453399198875722050797522929683250062525590941878702253726154008682253528922590161267589130 _ _ widereplayChain333 rw334 (by decide +kernel)
private theorem smallPrime42751 : IsPrimeNat 42751 :=
  primeNatOfCompact 42751 6 16 [2,3,3,5,5,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1795543 : IsPrimeNat 1795543 :=
  primeNatOfCompact 1795543 14 21 [2,3,7,42751]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime42751 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96959323 : IsPrimeNat 96959323 :=
  primeNatOfCompact 96959323 3 27 [2,3,3,3,1795543]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1795543 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw335 : intervalExcluded (runQ 96959323 494 1) 24795760723138153908471318287107754805804653290442999283862300848620697798188834287250641576411497065643404823650239853662939996453622355159346635285368668155 :=
  replay_one_prime 96959323 494 1 3 2 522 6 24795760723138153908471318287107754805804653290442999283862300848620697798188834287250641576411497065643404823650239853662939996453622355159346635285368668155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96959323.2 (lucasChecks_of_half (96959323) (runP 96959323 494) 3 522 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96959323 494) (runQ 96959323 494 1) 2 522 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain335 : intervalExcluded (runQ 95357623 52 1) 24795760723138153908471318287107754805804653290442999283862300848620697798188834287250641576411497065643404823650239853662939996453622355159346635285368668155 :=
  intervalExcluded_join _ 9946579556019263070787009293185809152676906526553243875370596664065541577247379165178618757341086427109442783483265388146360014888884315676907340415044157435 _ _ widereplayChain334 rw335 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3083 : IsPrimeNat 3083 :=
  primeNatOfCompact 3083 2 12 [2,23,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime307 : IsPrimeNat 307 :=
  primeNatOfCompact 307 5 9 [2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121149569 : IsPrimeNat 121149569 :=
  primeNatOfCompact 121149569 3 27 [2,2,2,2,2,2,2,307,3083]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime307 (PrimeFactors.cons smallPrime3083 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw336 : intervalExcluded (runQ 121149569 493 3) 61964040830510247549211243138422547593095559141468039794527575304104212500118761235839846405605233777209092148420788066308760259046319389344741427008986152970 :=
  replay_one_prime 121149569 493 3 3 3 523 24 61964040830510247549211243138422547593095559141468039794527575304104212500118761235839846405605233777209092148420788066308760259046319389344741427008986152970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121149569.2 (lucasChecks_of_half (121149569) (runP 121149569 493) 3 523 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121149569 493) (runQ 121149569 493 3) 3 523 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain336 : intervalExcluded (runQ 95357623 52 1) 61964040830510247549211243138422547593095559141468039794527575304104212500118761235839846405605233777209092148420788066308760259046319389344741427008986152970 :=
  intervalExcluded_join _ 24795760723138153908471318287107754805804653290442999283862300848620697798188834287250641576411497065643404823650239853662939996453622355159346635285368668155 _ _ widereplayChain335 rw336 (by decide +kernel)
private theorem smallPrime9203 : IsPrimeNat 9203 :=
  primeNatOfCompact 9203 2 14 [2,43,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74728361 : IsPrimeNat 74728361 :=
  primeNatOfCompact 74728361 3 27 [2,2,2,5,7,29,9203]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime9203 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw337 : intervalExcluded (runQ 74728361 497 1) 152884446900545212605975446516258365131336985640302979459310250514544855651268138890519575199895934691857619750985799397226513421619085447947516538310843432955 :=
  replay_one_prime 74728361 497 1 3 2 525 6 152884446900545212605975446516258365131336985640302979459310250514544855651268138890519575199895934691857619750985799397226513421619085447947516538310843432955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74728361.2 (lucasChecks_of_half (74728361) (runP 74728361 497) 3 525 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74728361 497) (runQ 74728361 497 1) 2 525 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain337 : intervalExcluded (runQ 95357623 52 1) 152884446900545212605975446516258365131336985640302979459310250514544855651268138890519575199895934691857619750985799397226513421619085447947516538310843432955 :=
  intervalExcluded_join _ 61964040830510247549211243138422547593095559141468039794527575304104212500118761235839846405605233777209092148420788066308760259046319389344741427008986152970 _ _ widereplayChain336 rw337 (by decide +kernel)
private theorem smallPrime10303 : IsPrimeNat 10303 :=
  primeNatOfCompact 10303 3 14 [2,3,17,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93159727 : IsPrimeNat 93159727 :=
  primeNatOfCompact 93159727 3 27 [2,3,11,137,10303]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime137 (PrimeFactors.cons smallPrime10303 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw338 : intervalExcluded (runQ 93159727 498 1) 381185219244960776204622798194589878857417272332616682539469868641615417785666328820964948335432532885427126626573411739149117629379557737669727589422795325435 :=
  replay_one_prime 93159727 498 1 3 2 526 6 381185219244960776204622798194589878857417272332616682539469868641615417785666328820964948335432532885427126626573411739149117629379557737669727589422795325435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93159727.2 (lucasChecks_of_half (93159727) (runP 93159727 498) 3 526 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93159727 498) (runQ 93159727 498 1) 2 526 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain338 : intervalExcluded (runQ 95357623 52 1) 381185219244960776204622798194589878857417272332616682539469868641615417785666328820964948335432532885427126626573411739149117629379557737669727589422795325435 :=
  intervalExcluded_join _ 152884446900545212605975446516258365131336985640302979459310250514544855651268138890519575199895934691857619750985799397226513421619085447947516538310843432955 _ _ widereplayChain337 rw338 (by decide +kernel)
#print axioms widereplayChain338
end Erdos287
