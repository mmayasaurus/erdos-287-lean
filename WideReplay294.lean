module

public import CompactPrime
public import WideReplay270

@[expose] public section

namespace Erdos287
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime401 : IsPrimeNat 401 :=
  primeNatOfCompact 401 3 9 [2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3209 : IsPrimeNat 3209 :=
  primeNatOfCompact 3209 3 12 [2,2,2,401]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime401 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime385081 : IsPrimeNat 385081 :=
  primeNatOfCompact 385081 19 19 [2,2,2,3,5,3209]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3209 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129387217 : IsPrimeNat 129387217 :=
  primeNatOfCompact 129387217 10 27 [2,2,2,2,3,7,385081]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime385081 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw270 : intervalExcluded (runQ 129387217 408 1) 427660960415045614782687192630289948207967197392578286843037192214790583283746571909229002186110534893960480387873533454907615477755 :=
  replay_one_prime 129387217 408 1 3 2 436 6 427660960415045614782687192630289948207967197392578286843037192214790583283746571909229002186110534893960480387873533454907615477755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129387217.2 (lucasChecks_of_half (129387217) (runP 129387217 408) 3 436 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129387217 408) (runQ 129387217 408 1) 2 436 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain270 : intervalExcluded (runQ 95357623 52 1) 427660960415045614782687192630289948207967197392578286843037192214790583283746571909229002186110534893960480387873533454907615477755 :=
  intervalExcluded_join _ 171263047019454982187902002972189565750774750531772130904218567038142881202301234376428697124127793733990087232756415489182395269130 _ _ widereplayChain269 rw270 (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6991 : IsPrimeNat 6991 :=
  primeNatOfCompact 6991 6 13 [2,3,5,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime233 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80620213 : IsPrimeNat 80620213 :=
  primeNatOfCompact 80620213 2 27 [2,2,3,31,31,6991]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime6991 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw271 : intervalExcluded (runQ 80620213 408 3) 1065889460175823887409099777831252244223949379815556465812561870104319766758099080694868298219033398475369521007710889529288750530570 :=
  replay_one_prime 80620213 408 3 3 3 438 24 1065889460175823887409099777831252244223949379815556465812561870104319766758099080694868298219033398475369521007710889529288750530570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80620213.2 (lucasChecks_of_half (80620213) (runP 80620213 408) 3 438 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80620213 408) (runQ 80620213 408 3) 3 438 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain271 : intervalExcluded (runQ 95357623 52 1) 1065889460175823887409099777831252244223949379815556465812561870104319766758099080694868298219033398475369521007710889529288750530570 :=
  intervalExcluded_join _ 427660960415045614782687192630289948207967197392578286843037192214790583283746571909229002186110534893960480387873533454907615477755 _ _ widereplayChain270 rw271 (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16567 : IsPrimeNat 16567 :=
  primeNatOfCompact 16567 3 15 [2,3,11,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime251 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime662681 : IsPrimeNat 662681 :=
  primeNatOfCompact 662681 3 20 [2,2,2,5,16567]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime16567 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100727513 : IsPrimeNat 100727513 :=
  primeNatOfCompact 100727513 3 27 [2,2,2,19,662681]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime662681 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw272 : intervalExcluded (runQ 100727513 409 3) 2663460947601894400966433422590797973613566018901820602046012489057481916161233486346169676881046282831377873117451865955824167813130 :=
  replay_one_prime 100727513 409 3 3 3 439 24 2663460947601894400966433422590797973613566018901820602046012489057481916161233486346169676881046282831377873117451865955824167813130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100727513.2 (lucasChecks_of_half (100727513) (runP 100727513 409) 3 439 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100727513 409) (runQ 100727513 409 3) 3 439 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain272 : intervalExcluded (runQ 95357623 52 1) 2663460947601894400966433422590797973613566018901820602046012489057481916161233486346169676881046282831377873117451865955824167813130 :=
  intervalExcluded_join _ 1065889460175823887409099777831252244223949379815556465812561870104319766758099080694868298219033398475369521007710889529288750530570 _ _ widereplayChain271 rw272 (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime691 : IsPrimeNat 691 :=
  primeNatOfCompact 691 3 10 [2,3,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6911 : IsPrimeNat 6911 :=
  primeNatOfCompact 6911 7 13 [2,5,691]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime691 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41467 : IsPrimeNat 41467 :=
  primeNatOfCompact 41467 14 16 [2,3,6911]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6911 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1907483 : IsPrimeNat 1907483 :=
  primeNatOfCompact 1907483 2 21 [2,23,41467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime41467 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125893879 : IsPrimeNat 125893879 :=
  primeNatOfCompact 125893879 3 27 [2,3,11,1907483]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1907483 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw273 : intervalExcluded (runQ 125893879 410 3) 6657832011768586679709756208618032425828908793611086491407523359181745158304275278211482048896244229204254519051330851402372003921930 :=
  replay_one_prime 125893879 410 3 3 3 440 24 6657832011768586679709756208618032425828908793611086491407523359181745158304275278211482048896244229204254519051330851402372003921930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125893879.2 (lucasChecks_of_half (125893879) (runP 125893879 410) 3 440 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125893879 410) (runQ 125893879 410 3) 3 440 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain273 : intervalExcluded (runQ 95357623 52 1) 6657832011768586679709756208618032425828908793611086491407523359181745158304275278211482048896244229204254519051330851402372003921930 :=
  intervalExcluded_join _ 2663460947601894400966433422590797973613566018901820602046012489057481916161233486346169676881046282831377873117451865955824167813130 _ _ widereplayChain272 rw273 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime374441 : IsPrimeNat 374441 :=
  primeNatOfCompact 374441 3 19 [2,2,2,5,11,23,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78632611 : IsPrimeNat 78632611 :=
  primeNatOfCompact 78632611 10 27 [2,3,5,7,374441]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime374441 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw274 : intervalExcluded (runQ 78632611 412 3) 16633778189795762775897908518875539336605584699554768643396955836937916428298265321970744699489046702135946899898298879824698141573130 :=
  replay_one_prime 78632611 412 3 3 3 442 24 16633778189795762775897908518875539336605584699554768643396955836937916428298265321970744699489046702135946899898298879824698141573130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78632611.2 (lucasChecks_of_half (78632611) (runP 78632611 412) 3 442 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78632611 412) (runQ 78632611 412 3) 3 442 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain274 : intervalExcluded (runQ 95357623 52 1) 16633778189795762775897908518875539336605584699554768643396955836937916428298265321970744699489046702135946899898298879824698141573130 :=
  intervalExcluded_join _ 6657832011768586679709756208618032425828908793611086491407523359181745158304275278211482048896244229204254519051330851402372003921930 _ _ widereplayChain273 rw274 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16349 : IsPrimeNat 16349 :=
  primeNatOfCompact 16349 2 14 [2,2,61,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime67 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime48883511 : IsPrimeNat 48883511 :=
  primeNatOfCompact 48883511 17 26 [2,5,13,23,16349]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime16349 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97767023 : IsPrimeNat 97767023 :=
  primeNatOfCompact 97767023 5 27 [2,48883511]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime48883511 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw275 : intervalExcluded (runQ 97767023 413 3) 41362863427202250847647795081274887042968036283313017692332993481289678274005535860769425610503349994973440973214934557996439903928330 :=
  replay_one_prime 97767023 413 3 3 3 443 24 41362863427202250847647795081274887042968036283313017692332993481289678274005535860769425610503349994973440973214934557996439903928330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97767023.2 (lucasChecks_of_half (97767023) (runP 97767023 413) 3 443 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97767023 413) (runQ 97767023 413 3) 3 443 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain275 : intervalExcluded (runQ 95357623 52 1) 41362863427202250847647795081274887042968036283313017692332993481289678274005535860769425610503349994973440973214934557996439903928330 :=
  intervalExcluded_join _ 16633778189795762775897908518875539336605584699554768643396955836937916428298265321970744699489046702135946899898298879824698141573130 _ _ widereplayChain274 rw275 (by decide +kernel)
private theorem smallPrime547 : IsPrimeNat 547 :=
  primeNatOfCompact 547 2 10 [2,3,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8753 : IsPrimeNat 8753 :=
  primeNatOfCompact 8753 3 14 [2,2,2,2,547]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime547 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122051833 : IsPrimeNat 122051833 :=
  primeNatOfCompact 122051833 5 27 [2,2,2,3,7,83,8753]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime8753 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw276 : intervalExcluded (runQ 122051833 416 1) 103274358664244011555536822023883941734877180187615227316692907807338194951945133973326388103667182737620010319802550718528277121597435 :=
  replay_one_prime 122051833 416 1 3 2 444 6 103274358664244011555536822023883941734877180187615227316692907807338194951945133973326388103667182737620010319802550718528277121597435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122051833.2 (lucasChecks_of_half (122051833) (runP 122051833 416) 3 444 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122051833 416) (runQ 122051833 416 1) 2 444 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain276 : intervalExcluded (runQ 95357623 52 1) 103274358664244011555536822023883941734877180187615227316692907807338194951945133973326388103667182737620010319802550718528277121597435 :=
  intervalExcluded_join _ 41362863427202250847647795081274887042968036283313017692332993481289678274005535860769425610503349994973440973214934557996439903928330 _ _ widereplayChain275 rw276 (by decide +kernel)
private theorem smallPrime706267 : IsPrimeNat 706267 :=
  primeNatOfCompact 706267 3 20 [2,3,3,3,11,29,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime41 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12712807 : IsPrimeNat 12712807 :=
  primeNatOfCompact 12712807 6 24 [2,3,3,706267]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime706267 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76276843 : IsPrimeNat 76276843 :=
  primeNatOfCompact 76276843 2 27 [2,3,12712807]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime12712807 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw277 : intervalExcluded (runQ 76276843 416 3) 258167103209608664643713067520575055154882411227808016236665489752499161376885229694088513792021113584742368295999584116257183456296970 :=
  replay_one_prime 76276843 416 3 3 3 446 24 258167103209608664643713067520575055154882411227808016236665489752499161376885229694088513792021113584742368295999584116257183456296970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76276843.2 (lucasChecks_of_half (76276843) (runP 76276843 416) 3 446 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76276843 416) (runQ 76276843 416 3) 3 446 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain277 : intervalExcluded (runQ 95357623 52 1) 258167103209608664643713067520575055154882411227808016236665489752499161376885229694088513792021113584742368295999584116257183456296970 :=
  intervalExcluded_join _ 103274358664244011555536822023883941734877180187615227316692907807338194951945133973326388103667182737620010319802550718528277121597435 _ _ widereplayChain276 rw277 (by decide +kernel)
private theorem smallPrime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2,2,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7487 : IsPrimeNat 7487 :=
  primeNatOfCompact 7487 5 13 [2,19,197]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime197 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6337 : IsPrimeNat 6337 :=
  primeNatOfCompact 6337 10 13 [2,2,2,2,2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94890239 : IsPrimeNat 94890239 :=
  primeNatOfCompact 94890239 11 27 [2,6337,7487]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime6337 (PrimeFactors.cons smallPrime7487 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw278 : intervalExcluded (runQ 94890239 417 3) 642332250837844279541374905210759821328341394997246703217988948118020465801192336217741889524181795544483928917546398208752502345564170 :=
  replay_one_prime 94890239 417 3 3 3 447 24 642332250837844279541374905210759821328341394997246703217988948118020465801192336217741889524181795544483928917546398208752502345564170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94890239.2 (lucasChecks_of_half (94890239) (runP 94890239 417) 3 447 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94890239 417) (runQ 94890239 417 3) 3 447 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain278 : intervalExcluded (runQ 95357623 52 1) 642332250837844279541374905210759821328341394997246703217988948118020465801192336217741889524181795544483928917546398208752502345564170 :=
  intervalExcluded_join _ 258167103209608664643713067520575055154882411227808016236665489752499161376885229694088513792021113584742368295999584116257183456296970 _ _ widereplayChain277 rw278 (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime383 : IsPrimeNat 383 :=
  primeNatOfCompact 383 5 9 [2,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4597 : IsPrimeNat 4597 :=
  primeNatOfCompact 4597 5 13 [2,2,3,383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime383 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime118161289 : IsPrimeNat 118161289 :=
  primeNatOfCompact 118161289 31 27 [2,2,2,3,3,3,7,17,4597]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime4597 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw279 : intervalExcluded (runQ 118161289 418 3) 1599717895647222683291696369991358060707730148407210185301314755828139970591691821630036495860715824140155825314796754377517939629752330 :=
  replay_one_prime 118161289 418 3 3 3 448 24 1599717895647222683291696369991358060707730148407210185301314755828139970591691821630036495860715824140155825314796754377517939629752330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime118161289.2 (lucasChecks_of_half (118161289) (runP 118161289 418) 3 448 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 118161289 418) (runQ 118161289 418 3) 3 448 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain279 : intervalExcluded (runQ 95357623 52 1) 1599717895647222683291696369991358060707730148407210185301314755828139970591691821630036495860715824140155825314796754377517939629752330 :=
  intervalExcluded_join _ 642332250837844279541374905210759821328341394997246703217988948118020465801192336217741889524181795544483928917546398208752502345564170 _ _ widereplayChain278 rw279 (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime317 : IsPrimeNat 317 :=
  primeNatOfCompact 317 2 9 [2,2,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime79 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73242217 : IsPrimeNat 73242217 :=
  primeNatOfCompact 73242217 15 27 [2,2,2,3,3,317,3209]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime317 (PrimeFactors.cons smallPrime3209 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw280 : intervalExcluded (runQ 73242217 422 1) 3966337410275788010977866019353236243286233788701580354508458543700099359357879408270586037623545226119093246232966777977984612397219835 :=
  replay_one_prime 73242217 422 1 3 2 450 6 3966337410275788010977866019353236243286233788701580354508458543700099359357879408270586037623545226119093246232966777977984612397219835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73242217.2 (lucasChecks_of_half (73242217) (runP 73242217 422) 3 450 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73242217 422) (runQ 73242217 422 1) 2 450 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain280 : intervalExcluded (runQ 95357623 52 1) 3966337410275788010977866019353236243286233788701580354508458543700099359357879408270586037623545226119093246232966777977984612397219835 :=
  intervalExcluded_join _ 1599717895647222683291696369991358060707730148407210185301314755828139970591691821630036495860715824140155825314796754377517939629752330 _ _ widereplayChain279 rw280 (by decide +kernel)
private theorem smallPrime5521 : IsPrimeNat 5521 :=
  primeNatOfCompact 5521 11 13 [2,2,2,2,3,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime154589 : IsPrimeNat 154589 :=
  primeNatOfCompact 154589 2 18 [2,2,7,5521]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime5521 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91207511 : IsPrimeNat 91207511 :=
  primeNatOfCompact 91207511 13 27 [2,5,59,154589]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime154589 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw281 : intervalExcluded (runQ 91207511 423 1) 9878449282261361587264127619640091111527327045044828883353275125944666394238905659191418714236788191986451872854122533321501977283133435 :=
  replay_one_prime 91207511 423 1 3 2 451 6 9878449282261361587264127619640091111527327045044828883353275125944666394238905659191418714236788191986451872854122533321501977283133435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91207511.2 (lucasChecks_of_half (91207511) (runP 91207511 423) 3 451 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91207511 423) (runQ 91207511 423 1) 2 451 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain281 : intervalExcluded (runQ 95357623 52 1) 9878449282261361587264127619640091111527327045044828883353275125944666394238905659191418714236788191986451872854122533321501977283133435 :=
  intervalExcluded_join _ 3966337410275788010977866019353236243286233788701580354508458543700099359357879408270586037623545226119093246232966777977984612397219835 _ _ widereplayChain280 rw281 (by decide +kernel)
private theorem smallPrime3911 : IsPrimeNat 3911 :=
  primeNatOfCompact 3911 13 12 [2,5,17,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7823 : IsPrimeNat 7823 :=
  primeNatOfCompact 7823 5 13 [2,3911]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3911 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113683837 : IsPrimeNat 113683837 :=
  primeNatOfCompact 113683837 2 27 [2,2,3,7,173,7823]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime173 (PrimeFactors.cons smallPrime7823 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw282 : intervalExcluded (runQ 113683837 422 3) 24625603871974263656522681783485180657720644713889144161998363113626638169789185235367179286540219439193171293138188824298663284005928970 :=
  replay_one_prime 113683837 422 3 3 3 452 24 24625603871974263656522681783485180657720644713889144161998363113626638169789185235367179286540219439193171293138188824298663284005928970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113683837.2 (lucasChecks_of_half (113683837) (runP 113683837 422) 3 452 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113683837 422) (runQ 113683837 422 3) 3 452 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain282 : intervalExcluded (runQ 95357623 52 1) 24625603871974263656522681783485180657720644713889144161998363113626638169789185235367179286540219439193171293138188824298663284005928970 :=
  intervalExcluded_join _ 9878449282261361587264127619640091111527327045044828883353275125944666394238905659191418714236788191986451872854122533321501977283133435 _ _ widereplayChain281 rw282 (by decide +kernel)
private theorem smallPrime3461 : IsPrimeNat 3461 :=
  primeNatOfCompact 3461 2 12 [2,2,5,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime173 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime207661 : IsPrimeNat 207661 :=
  primeNatOfCompact 207661 2 18 [2,2,3,5,3461]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3461 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71020063 : IsPrimeNat 71020063 :=
  primeNatOfCompact 71020063 3 27 [2,3,3,19,207661]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime207661 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw283 : intervalExcluded (runQ 71020063 424 3) 61535992610828437793310977749354814260102836746476950576578654861082495000468101094597885574969867936646919980664116324912115598135132170 :=
  replay_one_prime 71020063 424 3 3 3 454 24 61535992610828437793310977749354814260102836746476950576578654861082495000468101094597885574969867936646919980664116324912115598135132170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71020063.2 (lucasChecks_of_half (71020063) (runP 71020063 424) 3 454 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71020063 424) (runQ 71020063 424 3) 3 454 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain283 : intervalExcluded (runQ 95357623 52 1) 61535992610828437793310977749354814260102836746476950576578654861082495000468101094597885574969867936646919980664116324912115598135132170 :=
  intervalExcluded_join _ 24625603871974263656522681783485180657720644713889144161998363113626638169789185235367179286540219439193171293138188824298663284005928970 _ _ widereplayChain282 rw283 (by decide +kernel)
private theorem smallPrime1429 : IsPrimeNat 1429 :=
  primeNatOfCompact 1429 6 11 [2,2,3,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5717 : IsPrimeNat 5717 :=
  primeNatOfCompact 5717 2 13 [2,2,1429]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1429 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3877 : IsPrimeNat 3877 :=
  primeNatOfCompact 3877 2 12 [2,2,3,17,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime44329619 : IsPrimeNat 44329619 :=
  primeNatOfCompact 44329619 2 26 [2,3877,5717]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3877 (PrimeFactors.cons smallPrime5717 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88659239 : IsPrimeNat 88659239 :=
  primeNatOfCompact 88659239 7 27 [2,44329619]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime44329619 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw284 : intervalExcluded (runQ 88659239 427 1) 153639240674446387193821288995582292662485122483878460348875634301457173389519704786015623390418731089934857905704061906399179364588584955 :=
  replay_one_prime 88659239 427 1 3 2 455 6 153639240674446387193821288995582292662485122483878460348875634301457173389519704786015623390418731089934857905704061906399179364588584955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88659239.2 (lucasChecks_of_half (88659239) (runP 88659239 427) 3 455 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88659239 427) (runQ 88659239 427 1) 2 455 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain284 : intervalExcluded (runQ 95357623 52 1) 153639240674446387193821288995582292662485122483878460348875634301457173389519704786015623390418731089934857905704061906399179364588584955 :=
  intervalExcluded_join _ 61535992610828437793310977749354814260102836746476950576578654861082495000468101094597885574969867936646919980664116324912115598135132170 _ _ widereplayChain283 rw284 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1753 : IsPrimeNat 1753 :=
  primeNatOfCompact 1753 7 11 [2,2,2,3,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7013 : IsPrimeNat 7013 :=
  primeNatOfCompact 7013 2 13 [2,2,1753]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1753 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110538907 : IsPrimeNat 110538907 :=
  primeNatOfCompact 110538907 2 27 [2,3,37,71,7013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime7013 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw285 : intervalExcluded (runQ 110538907 428 1) 383109846825174000658945480885591505234219872857899223064785189383698284479680531027540985198407146422908455013849962519838492921388072955 :=
  replay_one_prime 110538907 428 1 3 2 456 6 383109846825174000658945480885591505234219872857899223064785189383698284479680531027540985198407146422908455013849962519838492921388072955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110538907.2 (lucasChecks_of_half (110538907) (runP 110538907 428) 3 456 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110538907 428) (runQ 110538907 428 1) 2 456 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain285 : intervalExcluded (runQ 95357623 52 1) 383109846825174000658945480885591505234219872857899223064785189383698284479680531027540985198407146422908455013849962519838492921388072955 :=
  intervalExcluded_join _ 153639240674446387193821288995582292662485122483878460348875634301457173389519704786015623390418731089934857905704061906399179364588584955 _ _ widereplayChain284 rw285 (by decide +kernel)
private theorem smallPrime1783 : IsPrimeNat 1783 :=
  primeNatOfCompact 1783 10 11 [2,3,3,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime285281 : IsPrimeNat 285281 :=
  primeNatOfCompact 285281 3 19 [2,2,2,2,2,5,1783]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1783 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2282249 : IsPrimeNat 2282249 :=
  primeNatOfCompact 2282249 3 22 [2,2,2,285281]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime285281 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68467471 : IsPrimeNat 68467471 :=
  primeNatOfCompact 68467471 13 27 [2,3,5,2282249]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2282249 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw286 : intervalExcluded (runQ 68467471 428 3) 949188409373978809472770726894026216578034279008092677309020653709118732840818729911731897453386997716676839560773905867483525552820715530 :=
  replay_one_prime 68467471 428 3 3 3 458 24 949188409373978809472770726894026216578034279008092677309020653709118732840818729911731897453386997716676839560773905867483525552820715530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68467471.2 (lucasChecks_of_half (68467471) (runP 68467471 428) 3 458 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68467471 428) (runQ 68467471 428 3) 3 458 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain286 : intervalExcluded (runQ 95357623 52 1) 949188409373978809472770726894026216578034279008092677309020653709118732840818729911731897453386997716676839560773905867483525552820715530 :=
  intervalExcluded_join _ 383109846825174000658945480885591505234219872857899223064785189383698284479680531027540985198407146422908455013849962519838492921388072955 _ _ widereplayChain285 rw286 (by decide +kernel)
private theorem smallPrime3301 : IsPrimeNat 3301 :=
  primeNatOfCompact 3301 6 12 [2,2,3,5,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime495151 : IsPrimeNat 495151 :=
  primeNatOfCompact 495151 3 19 [2,3,5,5,3301]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3301 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85165973 : IsPrimeNat 85165973 :=
  primeNatOfCompact 85165973 2 27 [2,2,43,495151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime495151 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw287 : intervalExcluded (runQ 85165973 429 3) 2361371123074115770688540137895468948236076071776557592939215343596761617057986010599306381909561864964738112431762006404899737429365227530 :=
  replay_one_prime 85165973 429 3 3 3 459 24 2361371123074115770688540137895468948236076071776557592939215343596761617057986010599306381909561864964738112431762006404899737429365227530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85165973.2 (lucasChecks_of_half (85165973) (runP 85165973 429) 3 459 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85165973 429) (runQ 85165973 429 3) 3 459 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain287 : intervalExcluded (runQ 95357623 52 1) 2361371123074115770688540137895468948236076071776557592939215343596761617057986010599306381909561864964738112431762006404899737429365227530 :=
  intervalExcluded_join _ 949188409373978809472770726894026216578034279008092677309020653709118732840818729911731897453386997716676839560773905867483525552820715530 _ _ widereplayChain286 rw287 (by decide +kernel)
private theorem smallPrime977 : IsPrimeNat 977 :=
  primeNatOfCompact 977 3 10 [2,2,2,2,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17703241 : IsPrimeNat 17703241 :=
  primeNatOfCompact 17703241 7 25 [2,2,2,3,5,151,977]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime977 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106219447 : IsPrimeNat 106219447 :=
  primeNatOfCompact 106219447 6 27 [2,3,17703241]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17703241 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw288 : intervalExcluded (runQ 106219447 432 1) 5890228832463442111476036155532690397074606915934331075760845435553539908590606743366730806210702607926364131419612514869968272427120066555 :=
  replay_one_prime 106219447 432 1 3 2 460 6 5890228832463442111476036155532690397074606915934331075760845435553539908590606743366730806210702607926364131419612514869968272427120066555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106219447.2 (lucasChecks_of_half (106219447) (runP 106219447 432) 3 460 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106219447 432) (runQ 106219447 432 1) 2 460 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain288 : intervalExcluded (runQ 95357623 52 1) 5890228832463442111476036155532690397074606915934331075760845435553539908590606743366730806210702607926364131419612514869968272427120066555 :=
  intervalExcluded_join _ 2361371123074115770688540137895468948236076071776557592939215343596761617057986010599306381909561864964738112431762006404899737429365227530 _ _ widereplayChain287 rw288 (by decide +kernel)
private theorem smallPrime20441 : IsPrimeNat 20441 :=
  primeNatOfCompact 20441 3 15 [2,2,2,5,7,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime40883 : IsPrimeNat 40883 :=
  primeNatOfCompact 40883 2 16 [2,20441]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime20441 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime245299 : IsPrimeNat 245299 :=
  primeNatOfCompact 245299 2 18 [2,3,40883]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime40883 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13246147 : IsPrimeNat 13246147 :=
  primeNatOfCompact 13246147 2 24 [2,3,3,3,245299]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime245299 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime132461471 : IsPrimeNat 132461471 :=
  primeNatOfCompact 132461471 14 27 [2,5,13246147]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13246147 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw289 : intervalExcluded (runQ 132461471 431 3) 14690876251214527520736607307154309673332728400128741654930552040947032901595078084126660065396228308163992842656753653964803094654127964170 :=
  replay_one_prime 132461471 431 3 3 3 461 24 14690876251214527520736607307154309673332728400128741654930552040947032901595078084126660065396228308163992842656753653964803094654127964170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime132461471.2 (lucasChecks_of_half (132461471) (runP 132461471 431) 3 461 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 132461471 431) (runQ 132461471 431 3) 3 461 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain289 : intervalExcluded (runQ 95357623 52 1) 14690876251214527520736607307154309673332728400128741654930552040947032901595078084126660065396228308163992842656753653964803094654127964170 :=
  intervalExcluded_join _ 5890228832463442111476036155532690397074606915934331075760845435553539908590606743366730806210702607926364131419612514869968272427120066555 _ _ widereplayChain288 rw289 (by decide +kernel)
private theorem smallPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1879 : IsPrimeNat 1879 :=
  primeNatOfCompact 1879 6 11 [2,3,313]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime313 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7517 : IsPrimeNat 7517 :=
  primeNatOfCompact 7517 2 13 [2,2,1879]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1879 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82190879 : IsPrimeNat 82190879 :=
  primeNatOfCompact 82190879 11 27 [2,7,11,71,7517]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime7517 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw290 : intervalExcluded (runQ 82190879 433 3) 36462105493832144880801828995326065816962573416532419144965006653162733686507828976412503772032351594002196997726751142778083791974285967370 :=
  replay_one_prime 82190879 433 3 3 3 463 24 36462105493832144880801828995326065816962573416532419144965006653162733686507828976412503772032351594002196997726751142778083791974285967370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82190879.2 (lucasChecks_of_half (82190879) (runP 82190879 433) 3 463 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82190879 433) (runQ 82190879 433 3) 3 463 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain290 : intervalExcluded (runQ 95357623 52 1) 36462105493832144880801828995326065816962573416532419144965006653162733686507828976412503772032351594002196997726751142778083791974285967370 :=
  intervalExcluded_join _ 14690876251214527520736607307154309673332728400128741654930552040947032901595078084126660065396228308163992842656753653964803094654127964170 _ _ widereplayChain289 rw290 (by decide +kernel)
private theorem smallPrime1291 : IsPrimeNat 1291 :=
  primeNatOfCompact 1291 2 11 [2,3,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12911 : IsPrimeNat 12911 :=
  primeNatOfCompact 12911 23 14 [2,5,1291]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1291 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102719917 : IsPrimeNat 102719917 :=
  primeNatOfCompact 102719917 5 27 [2,2,3,3,13,17,12911]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime12911 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw291 : intervalExcluded (runQ 102719917 434 3) 91138688271521756911443635195776087725133897970664519170795495478697187111752101162156626776685283461945293794075156832568244379784377794570 :=
  replay_one_prime 102719917 434 3 3 3 464 24 91138688271521756911443635195776087725133897970664519170795495478697187111752101162156626776685283461945293794075156832568244379784377794570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102719917.2 (lucasChecks_of_half (102719917) (runP 102719917 434) 3 464 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102719917 434) (runQ 102719917 434 3) 3 464 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain291 : intervalExcluded (runQ 95357623 52 1) 91138688271521756911443635195776087725133897970664519170795495478697187111752101162156626776685283461945293794075156832568244379784377794570 :=
  intervalExcluded_join _ 36462105493832144880801828995326065816962573416532419144965006653162733686507828976412503772032351594002196997726751142778083791974285967370 _ _ widereplayChain290 rw291 (by decide +kernel)
private theorem smallPrime12703 : IsPrimeNat 12703 :=
  primeNatOfCompact 12703 3 14 [2,3,29,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1009 : IsPrimeNat 1009 :=
  primeNatOfCompact 1009 11 10 [2,2,2,2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128173271 : IsPrimeNat 128173271 :=
  primeNatOfCompact 128173271 13 27 [2,5,1009,12703]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1009 (PrimeFactors.cons smallPrime12703 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw292 : intervalExcluded (runQ 128173271 435 3) 227444572222741958232045457263625836989594931543418857430795360311093890206556715716125749367455959273793656368367456353537965044974286274570 :=
  replay_one_prime 128173271 435 3 3 3 465 24 227444572222741958232045457263625836989594931543418857430795360311093890206556715716125749367455959273793656368367456353537965044974286274570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128173271.2 (lucasChecks_of_half (128173271) (runP 128173271 435) 3 465 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128173271 435) (runQ 128173271 435 3) 3 465 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain292 : intervalExcluded (runQ 95357623 52 1) 227444572222741958232045457263625836989594931543418857430795360311093890206556715716125749367455959273793656368367456353537965044974286274570 :=
  intervalExcluded_join _ 91138688271521756911443635195776087725133897970664519170795495478697187111752101162156626776685283461945293794075156832568244379784377794570 _ _ widereplayChain291 rw292 (by decide +kernel)
private theorem smallPrime337 : IsPrimeNat 337 :=
  primeNatOfCompact 337 10 9 [2,2,2,2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1081097 : IsPrimeNat 1081097 :=
  primeNatOfCompact 1081097 3 21 [2,2,2,337,401]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime337 (PrimeFactors.cons smallPrime401 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80001179 : IsPrimeNat 80001179 :=
  primeNatOfCompact 80001179 2 27 [2,37,1081097]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime1081097 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw293 : intervalExcluded (runQ 80001179 437 3) 567851121938520466449900998865330690484739373028805616899534060658163838113208198850067242542479265352585916674944023657290544605317310709770 :=
  replay_one_prime 80001179 437 3 3 3 467 24 567851121938520466449900998865330690484739373028805616899534060658163838113208198850067242542479265352585916674944023657290544605317310709770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80001179.2 (lucasChecks_of_half (80001179) (runP 80001179 437) 3 467 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80001179 437) (runQ 80001179 437 3) 3 467 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain293 : intervalExcluded (runQ 95357623 52 1) 567851121938520466449900998865330690484739373028805616899534060658163838113208198850067242542479265352585916674944023657290544605317310709770 :=
  intervalExcluded_join _ 227444572222741958232045457263625836989594931543418857430795360311093890206556715716125749367455959273793656368367456353537965044974286274570 _ _ widereplayChain292 rw293 (by decide +kernel)
#print axioms widereplayChain293
end Erdos287
