module

public import CompactPrime
public import MidReplay48

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime433 : IsPrimeNat 433 :=
  primeNatOfCompact 433 5 9 [2,2,2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1733 : IsPrimeNat 1733 :=
  primeNatOfCompact 1733 2 11 [2,2,433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime433 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3467 : IsPrimeNat 3467 :=
  primeNatOfCompact 3467 2 12 [2,1733]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1733 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime499 : IsPrimeNat 499 :=
  primeNatOfCompact 499 7 9 [2,3,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124562377 : IsPrimeNat 124562377 :=
  primeNatOfCompact 124562377 15 27 [2,2,2,3,3,499,3467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime499 (PrimeFactors.cons smallPrime3467 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw48 : intervalExcluded (runQ 124562377 562 1) 9401874606889099832780046335662755643355308334736254992748770140019412590324001343073387072227098467597114937283187852927495015523661950030878796977753445494309288730816455639035 :=
  replay_one_prime 124562377 562 1 3 2 590 6 9401874606889099832780046335662755643355308334736254992748770140019412590324001343073387072227098467597114937283187852927495015523661950030878796977753445494309288730816455639035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124562377.2 (lucasChecks_of_half (124562377) (runP 124562377 562) 3 590 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124562377 562) (runQ 124562377 562 1) 2 590 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain48 : intervalExcluded (runQ 116063459 497 3) 9401874606889099832780046335662755643355308334736254992748770140019412590324001343073387072227098467597114937283187852927495015523661950030878796977753445494309288730816455639035 :=
  intervalExcluded_join _ 3760775860452596652818100887542383590467857315149395548039821281573998929462576068703541110648482761818389405796252603256944745227875218713871927669629107574730240411257966428170 _ _ midreplayChain47 rw48 (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3227519 : IsPrimeNat 3227519 :=
  primeNatOfCompact 3227519 7 22 [2,7,17,71,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime191 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77460457 : IsPrimeNat 77460457 :=
  primeNatOfCompact 77460457 10 27 [2,2,2,3,3227519]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3227519 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw49 : intervalExcluded (runQ 77460457 564 1) 23386628330200378927122303378703585594344629341316416471623736635464420789531045063569342359373988345905512542474428518801067894447292025035875342215314363222653928784098031042555 :=
  replay_one_prime 77460457 564 1 3 2 592 6 23386628330200378927122303378703585594344629341316416471623736635464420789531045063569342359373988345905512542474428518801067894447292025035875342215314363222653928784098031042555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77460457.2 (lucasChecks_of_half (77460457) (runP 77460457 564) 3 592 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77460457 564) (runQ 77460457 564 1) 2 592 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain49 : intervalExcluded (runQ 116063459 497 3) 23386628330200378927122303378703585594344629341316416471623736635464420789531045063569342359373988345905512542474428518801067894447292025035875342215314363222653928784098031042555 :=
  intervalExcluded_join _ 9401874606889099832780046335662755643355308334736254992748770140019412590324001343073387072227098467597114937283187852927495015523661950030878796977753445494309288730816455639035 _ _ midreplayChain48 rw49 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime947 : IsPrimeNat 947 :=
  primeNatOfCompact 947 2 10 [2,11,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime755707 : IsPrimeNat 755707 :=
  primeNatOfCompact 755707 3 20 [2,3,7,19,947]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime947 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime48365249 : IsPrimeNat 48365249 :=
  primeNatOfCompact 48365249 3 26 [2,2,2,2,2,2,755707]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime755707 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96730499 : IsPrimeNat 96730499 :=
  primeNatOfCompact 96730499 2 27 [2,48365249]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime48365249 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw50 : intervalExcluded (runQ 96730499 565 1) 58409162969638028952233654904756986074331257151131403270496671223952487647143934743130916656587327397761798257511188330930146181883896883811070589327484184514805086564265062563835 :=
  replay_one_prime 96730499 565 1 3 2 593 6 58409162969638028952233654904756986074331257151131403270496671223952487647143934743130916656587327397761798257511188330930146181883896883811070589327484184514805086564265062563835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96730499.2 (lucasChecks_of_half (96730499) (runP 96730499 565) 3 593 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96730499 565) (runQ 96730499 565 1) 2 593 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain50 : intervalExcluded (runQ 116063459 497 3) 58409162969638028952233654904756986074331257151131403270496671223952487647143934743130916656587327397761798257511188330930146181883896883811070589327484184514805086564265062563835 :=
  intervalExcluded_join _ 23386628330200378927122303378703585594344629341316416471623736635464420789531045063569342359373988345905512542474428518801067894447292025035875342215314363222653928784098031042555 _ _ midreplayChain49 rw50 (by decide +kernel)
private theorem smallPrime307 : IsPrimeNat 307 :=
  primeNatOfCompact 307 5 9 [2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime120361807 : IsPrimeNat 120361807 :=
  primeNatOfCompact 120361807 3 27 [2,3,3,23,307,947]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime307 (PrimeFactors.cons smallPrime947 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw51 : intervalExcluded (runQ 120361807 566 1) 145357099840519158297925443154200284644046887989109779989508565152751317769081753104019818327480129693018905936658053427969318864481335780913722004804522123102525470723899905802235 :=
  replay_one_prime 120361807 566 1 3 2 594 6 145357099840519158297925443154200284644046887989109779989508565152751317769081753104019818327480129693018905936658053427969318864481335780913722004804522123102525470723899905802235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120361807.2 (lucasChecks_of_half (120361807) (runP 120361807 566) 3 594 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120361807 566) (runQ 120361807 566 1) 2 594 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain51 : intervalExcluded (runQ 116063459 497 3) 145357099840519158297925443154200284644046887989109779989508565152751317769081753104019818327480129693018905936658053427969318864481335780913722004804522123102525470723899905802235 :=
  intervalExcluded_join _ 58409162969638028952233654904756986074331257151131403270496671223952487647143934743130916656587327397761798257511188330930146181883896883811070589327484184514805086564265062563835 _ _ midreplayChain50 rw51 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime208207 : IsPrimeNat 208207 :=
  primeNatOfCompact 208207 5 18 [2,3,3,43,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime269 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2082071 : IsPrimeNat 2082071 :=
  primeNatOfCompact 2082071 31 21 [2,5,208207]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime208207 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74954557 : IsPrimeNat 74954557 :=
  primeNatOfCompact 74954557 5 27 [2,2,3,3,2082071]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2082071 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw52 : intervalExcluded (runQ 74954557 566 3) 362080872559544878226491751179899285651915716966673469217060828896665280359167459182302917800386763799343028710324179668581137372885787872115847781888978364502263155265735973928970 :=
  replay_one_prime 74954557 566 3 3 3 596 24 362080872559544878226491751179899285651915716966673469217060828896665280359167459182302917800386763799343028710324179668581137372885787872115847781888978364502263155265735973928970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74954557.2 (lucasChecks_of_half (74954557) (runP 74954557 566) 3 596 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74954557 566) (runQ 74954557 566 3) 3 596 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain52 : intervalExcluded (runQ 116063459 497 3) 362080872559544878226491751179899285651915716966673469217060828896665280359167459182302917800386763799343028710324179668581137372885787872115847781888978364502263155265735973928970 :=
  intervalExcluded_join _ 145357099840519158297925443154200284644046887989109779989508565152751317769081753104019818327480129693018905936658053427969318864481335780913722004804522123102525470723899905802235 _ _ midreplayChain51 rw52 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1213 : IsPrimeNat 1213 :=
  primeNatOfCompact 1213 2 11 [2,2,3,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93570821 : IsPrimeNat 93570821 :=
  primeNatOfCompact 93570821 3 27 [2,2,5,7,19,29,1213]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime1213 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw53 : intervalExcluded (runQ 93570821 569 1) 904019872035078151205612678296021277419150749149922029518728500171150219603124971632400487385382148445960569336741051454433782567608432678101823323760839155322177937660691884277755 :=
  replay_one_prime 93570821 569 1 3 2 597 6 904019872035078151205612678296021277419150749149922029518728500171150219603124971632400487385382148445960569336741051454433782567608432678101823323760839155322177937660691884277755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93570821.2 (lucasChecks_of_half (93570821) (runP 93570821 569) 3 597 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93570821 569) (runQ 93570821 569 1) 2 597 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain53 : intervalExcluded (runQ 116063459 497 3) 904019872035078151205612678296021277419150749149922029518728500171150219603124971632400487385382148445960569336741051454433782567608432678101823323760839155322177937660691884277755 :=
  intervalExcluded_join _ 362080872559544878226491751179899285651915716966673469217060828896665280359167459182302917800386763799343028710324179668581137372885787872115847781888978364502263155265735973928970 _ _ midreplayChain52 rw53 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1069 : IsPrimeNat 1069 :=
  primeNatOfCompact 1069 6 11 [2,2,3,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116895151 : IsPrimeNat 116895151 :=
  primeNatOfCompact 116895151 3 27 [2,3,3,3,3,3,3,3,5,5,1069]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1069 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw54 : intervalExcluded (runQ 116895151 568 3) 2258728486491341949045866041443150956709560496720302524198611559804741496586643257748912376549262968106157283640042338789884223261047489297546016632820720488240633127964435934085130 :=
  replay_one_prime 116895151 568 3 3 3 598 24 2258728486491341949045866041443150956709560496720302524198611559804741496586643257748912376549262968106157283640042338789884223261047489297546016632820720488240633127964435934085130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116895151.2 (lucasChecks_of_half (116895151) (runP 116895151 568) 3 598 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116895151 568) (runQ 116895151 568 3) 3 598 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain54 : intervalExcluded (runQ 116063459 497 3) 2258728486491341949045866041443150956709560496720302524198611559804741496586643257748912376549262968106157283640042338789884223261047489297546016632820720488240633127964435934085130 :=
  intervalExcluded_join _ 904019872035078151205612678296021277419150749149922029518728500171150219603124971632400487385382148445960569336741051454433782567608432678101823323760839155322177937660691884277755 _ _ midreplayChain53 rw54 (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12028351 : IsPrimeNat 12028351 :=
  primeNatOfCompact 12028351 3 24 [2,3,5,5,17,53,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime89 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72170107 : IsPrimeNat 72170107 :=
  primeNatOfCompact 72170107 3 27 [2,3,12028351]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime12028351 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw55 : intervalExcluded (runQ 72170107 572 1) 5578081730833409951666128567424277127213988507402753848832750488428560836231716016434850590139007534345336823052008549952467914100617783014292897669106945572222024319655073923727355 :=
  replay_one_prime 72170107 572 1 3 2 600 6 5578081730833409951666128567424277127213988507402753848832750488428560836231716016434850590139007534345336823052008549952467914100617783014292897669106945572222024319655073923727355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72170107.2 (lucasChecks_of_half (72170107) (runP 72170107 572) 3 600 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72170107 572) (runQ 72170107 572 1) 2 600 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain55 : intervalExcluded (runQ 116063459 497 3) 5578081730833409951666128567424277127213988507402753848832750488428560836231716016434850590139007534345336823052008549952467914100617783014292897669106945572222024319655073923727355 :=
  intervalExcluded_join _ 2258728486491341949045866041443150956709560496720302524198611559804741496586643257748912376549262968106157283640042338789884223261047489297546016632820720488240633127964435934085130 _ _ midreplayChain54 rw55 (by decide +kernel)
private theorem smallPrime1609 : IsPrimeNat 1609 :=
  primeNatOfCompact 1609 7 11 [2,2,2,3,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89962409 : IsPrimeNat 89962409 :=
  primeNatOfCompact 89962409 3 27 [2,2,2,29,241,1609]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime241 (PrimeFactors.cons smallPrime1609 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw56 : intervalExcluded (runQ 89962409 573 1) 13906524209661020370565849088437873466025756747853126211244665940011976349999305253693547957299738038599741538921798229904823309952876864882715789957283718654012160205131925306736635 :=
  replay_one_prime 89962409 573 1 3 2 601 6 13906524209661020370565849088437873466025756747853126211244665940011976349999305253693547957299738038599741538921798229904823309952876864882715789957283718654012160205131925306736635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89962409.2 (lucasChecks_of_half (89962409) (runP 89962409 573) 3 601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89962409 573) (runQ 89962409 573 1) 2 601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain56 : intervalExcluded (runQ 116063459 497 3) 13906524209661020370565849088437873466025756747853126211244665940011976349999305253693547957299738038599741538921798229904823309952876864882715789957283718654012160205131925306736635 :=
  intervalExcluded_join _ 5578081730833409951666128567424277127213988507402753848832750488428560836231716016434850590139007534345336823052008549952467914100617783014292897669106945572222024319655073923727355 _ _ midreplayChain55 rw56 (by decide +kernel)
private theorem smallPrime761 : IsPrimeNat 761 :=
  primeNatOfCompact 761 6 10 [2,2,2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime523 : IsPrimeNat 523 :=
  primeNatOfCompact 523 2 10 [2,3,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112236847 : IsPrimeNat 112236847 :=
  primeNatOfCompact 112236847 3 27 [2,3,47,523,761]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime523 (PrimeFactors.cons smallPrime761 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw57 : intervalExcluded (runQ 112236847 574 1) 34699480535731760255443637743495532077441202317470375988778985468813654551257969845273906059376716587889488049247556563201825295745795733275240440969511816122251878806021757720330235 :=
  replay_one_prime 112236847 574 1 3 2 602 6 34699480535731760255443637743495532077441202317470375988778985468813654551257969845273906059376716587889488049247556563201825295745795733275240440969511816122251878806021757720330235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112236847.2 (lucasChecks_of_half (112236847) (runP 112236847 574) 3 602 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112236847 574) (runQ 112236847 574 1) 2 602 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain57 : intervalExcluded (runQ 116063459 497 3) 34699480535731760255443637743495532077441202317470375988778985468813654551257969845273906059376716587889488049247556563201825295745795733275240440969511816122251878806021757720330235 :=
  intervalExcluded_join _ 13906524209661020370565849088437873466025756747853126211244665940011976349999305253693547957299738038599741538921798229904823309952876864882715789957283718654012160205131925306736635 _ _ midreplayChain56 rw57 (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime827 : IsPrimeNat 827 :=
  primeNatOfCompact 827 2 10 [2,7,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69954277 : IsPrimeNat 69954277 :=
  primeNatOfCompact 69954277 2 27 [2,2,3,7,19,53,827]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime827 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw58 : intervalExcluded (runQ 69954277 574 3) 86509097075853813128121640573033609869946090632049370425140116106945351088168423726797598487406449667628888127452590089077911949690044885560774423721413989464229115194829922747023370 :=
  replay_one_prime 69954277 574 3 3 3 604 24 86509097075853813128121640573033609869946090632049370425140116106945351088168423726797598487406449667628888127452590089077911949690044885560774423721413989464229115194829922747023370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69954277.2 (lucasChecks_of_half (69954277) (runP 69954277 574) 3 604 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69954277 574) (runQ 69954277 574 3) 3 604 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain58 : intervalExcluded (runQ 116063459 497 3) 86509097075853813128121640573033609869946090632049370425140116106945351088168423726797598487406449667628888127452590089077911949690044885560774423721413989464229115194829922747023370 :=
  intervalExcluded_join _ 34699480535731760255443637743495532077441202317470375988778985468813654551257969845273906059376716587889488049247556563201825295745795733275240440969511816122251878806021757720330235 _ _ midreplayChain57 rw58 (by decide +kernel)
private theorem smallPrime353 : IsPrimeNat 353 :=
  primeNatOfCompact 353 3 9 [2,2,2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4943 : IsPrimeNat 4943 :=
  primeNatOfCompact 4943 7 13 [2,7,353]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime353 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9887 : IsPrimeNat 9887 :=
  primeNatOfCompact 9887 5 14 [2,4943]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4943 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime21790949 : IsPrimeNat 21790949 :=
  primeNatOfCompact 21790949 2 25 [2,2,19,29,9887]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime9887 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43581899 : IsPrimeNat 43581899 :=
  primeNatOfCompact 43581899 2 26 [2,21790949]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime21790949 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87163799 : IsPrimeNat 87163799 :=
  primeNatOfCompact 87163799 7 27 [2,43581899]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43581899 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw59 : intervalExcluded (runQ 87163799 577 1) 215582574005909875128382955811498027231369918516568594706895694946070190568434972571281575485055754636212485230453141401312151722259417668086179895865242406077563614496080096017776635 :=
  replay_one_prime 87163799 577 1 3 2 605 6 215582574005909875128382955811498027231369918516568594706895694946070190568434972571281575485055754636212485230453141401312151722259417668086179895865242406077563614496080096017776635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87163799.2 (lucasChecks_of_half (87163799) (runP 87163799 577) 3 605 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87163799 577) (runQ 87163799 577 1) 2 605 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain59 : intervalExcluded (runQ 116063459 497 3) 215582574005909875128382955811498027231369918516568594706895694946070190568434972571281575485055754636212485230453141401312151722259417668086179895865242406077563614496080096017776635 :=
  intervalExcluded_join _ 86509097075853813128121640573033609869946090632049370425140116106945351088168423726797598487406449667628888127452590089077911949690044885560774423721413989464229115194829922747023370 _ _ midreplayChain58 rw59 (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime44017 : IsPrimeNat 44017 :=
  primeNatOfCompact 44017 11 16 [2,2,2,2,3,7,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime131 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108281821 : IsPrimeNat 108281821 :=
  primeNatOfCompact 108281821 6 27 [2,2,3,5,41,44017]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime44017 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw60 : intervalExcluded (runQ 108281821 576 3) 535627725203376829428554743021963490290741529097318626653104624451281134007643791434639541061554588701171238387373886861094055295009249872184784971519628655389379148583864504544133130 :=
  replay_one_prime 108281821 576 3 3 3 606 24 535627725203376829428554743021963490290741529097318626653104624451281134007643791434639541061554588701171238387373886861094055295009249872184784971519628655389379148583864504544133130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108281821.2 (lucasChecks_of_half (108281821) (runP 108281821 576) 3 606 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108281821 576) (runQ 108281821 576 3) 3 606 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain60 : intervalExcluded (runQ 116063459 497 3) 535627725203376829428554743021963490290741529097318626653104624451281134007643791434639541061554588701171238387373886861094055295009249872184784971519628655389379148583864504544133130 :=
  intervalExcluded_join _ 215582574005909875128382955811498027231369918516568594706895694946070190568434972571281575485055754636212485230453141401312151722259417668086179895865242406077563614496080096017776635 _ _ midreplayChain59 rw60 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime683 : IsPrimeNat 683 :=
  primeNatOfCompact 683 5 10 [2,11,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1367 : IsPrimeNat 1367 :=
  primeNatOfCompact 1367 5 11 [2,683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime683 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5626573 : IsPrimeNat 5626573 :=
  primeNatOfCompact 5626573 2 23 [2,2,3,7,7,7,1367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1367 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67518877 : IsPrimeNat 67518877 :=
  primeNatOfCompact 67518877 2 27 [2,2,3,5626573]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5626573 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw61 : intervalExcluded (runQ 67518877 578 3) 1335957676433853107469870421993237856590212739104702621608105124366434265248738962884234490746939089740648916519967864965482086042676665217231993827051811781736137512486003413887221770 :=
  replay_one_prime 67518877 578 3 3 3 608 24 1335957676433853107469870421993237856590212739104702621608105124366434265248738962884234490746939089740648916519967864965482086042676665217231993827051811781736137512486003413887221770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67518877.2 (lucasChecks_of_half (67518877) (runP 67518877 578) 3 608 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67518877 578) (runQ 67518877 578 3) 3 608 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain61 : intervalExcluded (runQ 116063459 497 3) 1335957676433853107469870421993237856590212739104702621608105124366434265248738962884234490746939089740648916519967864965482086042676665217231993827051811781736137512486003413887221770 :=
  intervalExcluded_join _ 535627725203376829428554743021963490290741529097318626653104624451281134007643791434639541061554588701171238387373886861094055295009249872184784971519628655389379148583864504544133130 _ _ midreplayChain60 rw61 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11243 : IsPrimeNat 11243 :=
  primeNatOfCompact 11243 5 14 [2,7,11,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8364793 : IsPrimeNat 8364793 :=
  primeNatOfCompact 8364793 5 23 [2,2,2,3,31,11243]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime11243 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83647931 : IsPrimeNat 83647931 :=
  primeNatOfCompact 83647931 2 27 [2,5,8364793]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime8364793 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw62 : intervalExcluded (runQ 83647931 579 3) 3310188217059927427340810352572399647424408746488812800242334791313247468128423243898206650262269600243161877952651140535111770743280601287285090083404553228681557924932337130862018570 :=
  replay_one_prime 83647931 579 3 3 3 609 24 3310188217059927427340810352572399647424408746488812800242334791313247468128423243898206650262269600243161877952651140535111770743280601287285090083404553228681557924932337130862018570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83647931.2 (lucasChecks_of_half (83647931) (runP 83647931 579) 3 609 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83647931 579) (runQ 83647931 579 3) 3 609 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain62 : intervalExcluded (runQ 116063459 497 3) 3310188217059927427340810352572399647424408746488812800242334791313247468128423243898206650262269600243161877952651140535111770743280601287285090083404553228681557924932337130862018570 :=
  intervalExcluded_join _ 1335957676433853107469870421993237856590212739104702621608105124366434265248738962884234490746939089740648916519967864965482086042676665217231993827051811781736137512486003413887221770 _ _ midreplayChain61 rw62 (by decide +kernel)
private theorem smallPrime72161 : IsPrimeNat 72161 :=
  primeNatOfCompact 72161 6 17 [2,2,2,2,2,5,11,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime144323 : IsPrimeNat 144323 :=
  primeNatOfCompact 144323 2 18 [2,72161]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime72161 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103912561 : IsPrimeNat 103912561 :=
  primeNatOfCompact 103912561 17 27 [2,2,2,2,3,3,5,144323]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime144323 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw63 : intervalExcluded (runQ 103912561 580 3) 8224235337673108721580334689954518666561337106077430556477539863711873462596231726649408132664602447458339967204434901147151494259413560901624463315949099208517646119652736012879134730 :=
  replay_one_prime 103912561 580 3 3 3 610 24 8224235337673108721580334689954518666561337106077430556477539863711873462596231726649408132664602447458339967204434901147151494259413560901624463315949099208517646119652736012879134730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103912561.2 (lucasChecks_of_half (103912561) (runP 103912561 580) 3 610 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103912561 580) (runQ 103912561 580 3) 3 610 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain63 : intervalExcluded (runQ 116063459 497 3) 8224235337673108721580334689954518666561337106077430556477539863711873462596231726649408132664602447458339967204434901147151494259413560901624463315949099208517646119652736012879134730 :=
  intervalExcluded_join _ 3310188217059927427340810352572399647424408746488812800242334791313247468128423243898206650262269600243161877952651140535111770743280601287285090083404553228681557924932337130862018570 _ _ midreplayChain62 rw63 (by decide +kernel)
private theorem smallPrime419 : IsPrimeNat 419 :=
  primeNatOfCompact 419 2 9 [2,11,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime839 : IsPrimeNat 839 :=
  primeNatOfCompact 839 11 10 [2,419]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime419 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129305003 : IsPrimeNat 129305003 :=
  primeNatOfCompact 129305003 2 27 [2,263,293,839]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime263 (PrimeFactors.cons smallPrime293 (PrimeFactors.cons smallPrime839 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw64 : intervalExcluded (runQ 129305003 581 3) 20467877314861431165444403623649947498517906688592796328783003654579996141498738178594152800110870474309799598421779952206877615241682923600068598712376807285207259150405029265009541130 :=
  replay_one_prime 129305003 581 3 3 3 611 24 20467877314861431165444403623649947498517906688592796328783003654579996141498738178594152800110870474309799598421779952206877615241682923600068598712376807285207259150405029265009541130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129305003.2 (lucasChecks_of_half (129305003) (runP 129305003 581) 3 611 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129305003 581) (runQ 129305003 581 3) 3 611 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain64 : intervalExcluded (runQ 116063459 497 3) 20467877314861431165444403623649947498517906688592796328783003654579996141498738178594152800110870474309799598421779952206877615241682923600068598712376807285207259150405029265009541130 :=
  intervalExcluded_join _ 8224235337673108721580334689954518666561337106077430556477539863711873462596231726649408132664602447458339967204434901147151494259413560901624463315949099208517646119652736012879134730 _ _ midreplayChain63 rw64 (by decide +kernel)
private theorem smallPrime631 : IsPrimeNat 631 :=
  primeNatOfCompact 631 3 10 [2,3,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7573 : IsPrimeNat 7573 :=
  primeNatOfCompact 7573 2 13 [2,2,3,631]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime631 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1063 : IsPrimeNat 1063 :=
  primeNatOfCompact 1063 3 11 [2,3,3,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80500991 : IsPrimeNat 80500991 :=
  primeNatOfCompact 80500991 7 27 [2,5,1063,7573]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1063 (PrimeFactors.cons smallPrime7573 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw65 : intervalExcluded (runQ 80500991 585 1) 50970476602912703586467089664204618926575099949605151779879502981035045586498293453544540336597803042611704937181906940958387667108972724205661550909291791343145601319120588310640066555 :=
  replay_one_prime 80500991 585 1 3 2 613 6 50970476602912703586467089664204618926575099949605151779879502981035045586498293453544540336597803042611704937181906940958387667108972724205661550909291791343145601319120588310640066555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80500991.2 (lucasChecks_of_half (80500991) (runP 80500991 585) 3 613 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80500991 585) (runQ 80500991 585 1) 2 613 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain65 : intervalExcluded (runQ 116063459 497 3) 50970476602912703586467089664204618926575099949605151779879502981035045586498293453544540336597803042611704937181906940958387667108972724205661550909291791343145601319120588310640066555 :=
  intervalExcluded_join _ 20467877314861431165444403623649947498517906688592796328783003654579996141498738178594152800110870474309799598421779952206877615241682923600068598712376807285207259150405029265009541130 _ _ midreplayChain64 rw65 (by decide +kernel)
private theorem smallPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1879 : IsPrimeNat 1879 :=
  primeNatOfCompact 1879 6 11 [2,3,313]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime313 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78919 : IsPrimeNat 78919 :=
  primeNatOfCompact 78919 3 17 [2,3,7,1879]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1879 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime315677 : IsPrimeNat 315677 :=
  primeNatOfCompact 315677 2 19 [2,2,78919]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime78919 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100385287 : IsPrimeNat 100385287 :=
  primeNatOfCompact 100385287 3 27 [2,3,53,315677]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime315677 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw66 : intervalExcluded (runQ 100385287 586 1) 127121066678798445735243883196317776949351426878578394099564929136550843411572772149955019782860736757937532214437526600769419124790518099200969633104128306711796545988048739553341603835 :=
  replay_one_prime 100385287 586 1 3 2 614 6 127121066678798445735243883196317776949351426878578394099564929136550843411572772149955019782860736757937532214437526600769419124790518099200969633104128306711796545988048739553341603835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100385287.2 (lucasChecks_of_half (100385287) (runP 100385287 586) 3 614 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100385287 586) (runQ 100385287 586 1) 2 614 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain66 : intervalExcluded (runQ 116063459 497 3) 127121066678798445735243883196317776949351426878578394099564929136550843411572772149955019782860736757937532214437526600769419124790518099200969633104128306711796545988048739553341603835 :=
  intervalExcluded_join _ 50970476602912703586467089664204618926575099949605151779879502981035045586498293453544540336597803042611704937181906940958387667108972724205661550909291791343145601319120588310640066555 _ _ midreplayChain65 rw66 (by decide +kernel)
private theorem smallPrime57271 : IsPrimeNat 57271 :=
  primeNatOfCompact 57271 3 16 [2,3,5,23,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4467139 : IsPrimeNat 4467139 :=
  primeNatOfCompact 4467139 14 23 [2,3,13,57271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime57271 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125079893 : IsPrimeNat 125079893 :=
  primeNatOfCompact 125079893 2 27 [2,2,7,4467139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime4467139 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw67 : intervalExcluded (runQ 125079893 585 3) 316785255955486284780569711158965467416011728758018284613469555213850449677536456158754695381866153106360963635356222718352992541645104850128498755099711503774107729750371000525541867530 :=
  replay_one_prime 125079893 585 3 3 3 615 24 316785255955486284780569711158965467416011728758018284613469555213850449677536456158754695381866153106360963635356222718352992541645104850128498755099711503774107729750371000525541867530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125079893.2 (lucasChecks_of_half (125079893) (runP 125079893 585) 3 615 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125079893 585) (runQ 125079893 585 3) 3 615 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain67 : intervalExcluded (runQ 116063459 497 3) 316785255955486284780569711158965467416011728758018284613469555213850449677536456158754695381866153106360963635356222718352992541645104850128498755099711503774107729750371000525541867530 :=
  intervalExcluded_join _ 127121066678798445735243883196317776949351426878578394099564929136550843411572772149955019782860736757937532214437526600769419124790518099200969633104128306711796545988048739553341603835 _ _ midreplayChain66 rw67 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime243461 : IsPrimeNat 243461 :=
  primeNatOfCompact 243461 3 18 [2,2,5,7,37,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77907521 : IsPrimeNat 77907521 :=
  primeNatOfCompact 77907521 3 27 [2,2,2,2,2,2,5,243461]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime243461 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw68 : intervalExcluded (runQ 77907521 589 1) 789254080377009046426165879885459655485562319579586254583951595023629046408350051481216433861558878766326799080384607105820368805434119796011909586823987163923233519612600035762252021755 :=
  replay_one_prime 77907521 589 1 3 2 617 6 789254080377009046426165879885459655485562319579586254583951595023629046408350051481216433861558878766326799080384607105820368805434119796011909586823987163923233519612600035762252021755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77907521.2 (lucasChecks_of_half (77907521) (runP 77907521 589) 3 617 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77907521 589) (runQ 77907521 589 1) 2 617 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain68 : intervalExcluded (runQ 116063459 497 3) 789254080377009046426165879885459655485562319579586254583951595023629046408350051481216433861558878766326799080384607105820368805434119796011909586823987163923233519612600035762252021755 :=
  intervalExcluded_join _ 316785255955486284780569711158965467416011728758018284613469555213850449677536456158754695381866153106360963635356222718352992541645104850128498755099711503774107729750371000525541867530 _ _ midreplayChain67 rw68 (by decide +kernel)
private theorem smallPrime271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1627 : IsPrimeNat 1627 :=
  primeNatOfCompact 1627 3 11 [2,3,271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime271 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95521171 : IsPrimeNat 95521171 :=
  primeNatOfCompact 95521171 3 27 [2,3,5,19,103,1627]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime103 (PrimeFactors.cons smallPrime1627 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw69 : intervalExcluded (runQ 95521171 588 3) 1935383721788298862499314536959902810031331541398122698150366616439376095217788821579782477404207380317147332074397818437141198317603721116202342869555647259958797043480488148779684331530 :=
  replay_one_prime 95521171 588 3 3 3 618 24 1935383721788298862499314536959902810031331541398122698150366616439376095217788821579782477404207380317147332074397818437141198317603721116202342869555647259958797043480488148779684331530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95521171.2 (lucasChecks_of_half (95521171) (runP 95521171 588) 3 618 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95521171 588) (runQ 95521171 588 3) 3 618 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain69 : intervalExcluded (runQ 116063459 497 3) 1935383721788298862499314536959902810031331541398122698150366616439376095217788821579782477404207380317147332074397818437141198317603721116202342869555647259958797043480488148779684331530 :=
  intervalExcluded_join _ 789254080377009046426165879885459655485562319579586254583951595023629046408350051481216433861558878766326799080384607105820368805434119796011909586823987163923233519612600035762252021755 _ _ midreplayChain68 rw69 (by decide +kernel)
private theorem smallPrime4001 : IsPrimeNat 4001 :=
  primeNatOfCompact 4001 3 12 [2,2,2,2,2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime32009 : IsPrimeNat 32009 :=
  primeNatOfCompact 32009 3 15 [2,2,2,4001]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4001 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime118753391 : IsPrimeNat 118753391 :=
  primeNatOfCompact 118753391 14 27 [2,5,7,53,32009]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime32009 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw70 : intervalExcluded (runQ 118753391 591 1) 4812197703241328020219440911996007455177647200038700351347775323972363304286780698793844272158901906256737600723881519886577555587523877335367533505308551448138458629115474516176105635835 :=
  replay_one_prime 118753391 591 1 3 2 619 6 4812197703241328020219440911996007455177647200038700351347775323972363304286780698793844272158901906256737600723881519886577555587523877335367533505308551448138458629115474516176105635835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime118753391.2 (lucasChecks_of_half (118753391) (runP 118753391 591) 3 619 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 118753391 591) (runQ 118753391 591 1) 2 619 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain70 : intervalExcluded (runQ 116063459 497 3) 4812197703241328020219440911996007455177647200038700351347775323972363304286780698793844272158901906256737600723881519886577555587523877335367533505308551448138458629115474516176105635835 :=
  intervalExcluded_join _ 1935383721788298862499314536959902810031331541398122698150366616439376095217788821579782477404207380317147332074397818437141198317603721116202342869555647259958797043480488148779684331530 _ _ midreplayChain69 rw70 (by decide +kernel)
private theorem smallPrime3353533 : IsPrimeNat 3353533 :=
  primeNatOfCompact 3353533 5 22 [2,2,3,7,13,37,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73777727 : IsPrimeNat 73777727 :=
  primeNatOfCompact 73777727 5 27 [2,11,3353533]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime3353533 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw71 : intervalExcluded (runQ 73777727 591 3) 11958665110279359139923857557814832020015704364240668258695543267791639748914219589888813263171682077174172773452558778874347760240839311376977296812282433585621613413622040665092175953930 :=
  replay_one_prime 73777727 591 3 3 3 621 24 11958665110279359139923857557814832020015704364240668258695543267791639748914219589888813263171682077174172773452558778874347760240839311376977296812282433585621613413622040665092175953930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73777727.2 (lucasChecks_of_half (73777727) (runP 73777727 591) 3 621 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73777727 591) (runQ 73777727 591 3) 3 621 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain71 : intervalExcluded (runQ 116063459 497 3) 11958665110279359139923857557814832020015704364240668258695543267791639748914219589888813263171682077174172773452558778874347760240839311376977296812282433585621613413622040665092175953930 :=
  intervalExcluded_join _ 4812197703241328020219440911996007455177647200038700351347775323972363304286780698793844272158901906256737600723881519886577555587523877335367533505308551448138458629115474516176105635835 _ _ midreplayChain70 rw71 (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime344353 : IsPrimeNat 344353 :=
  primeNatOfCompact 344353 10 19 [2,2,2,2,2,3,17,211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime211 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90909193 : IsPrimeNat 90909193 :=
  primeNatOfCompact 90909193 5 27 [2,2,2,3,11,344353]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime344353 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw72 : intervalExcluded (runQ 90909193 594 1) 29471024352180233038831678076173239177460360931957071791564602448961889588181927294712751816890055127029537445010848392565208827451466143432603306754789789751721607763555928576566556098555 :=
  replay_one_prime 90909193 594 1 3 2 622 6 29471024352180233038831678076173239177460360931957071791564602448961889588181927294712751816890055127029537445010848392565208827451466143432603306754789789751721607763555928576566556098555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90909193.2 (lucasChecks_of_half (90909193) (runP 90909193 594) 3 622 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90909193 594) (runQ 90909193 594 1) 2 622 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain72 : intervalExcluded (runQ 116063459 497 3) 29471024352180233038831678076173239177460360931957071791564602448961889588181927294712751816890055127029537445010848392565208827451466143432603306754789789751721607763555928576566556098555 :=
  intervalExcluded_join _ 11958665110279359139923857557814832020015704364240668258695543267791639748914219589888813263171682077174172773452558778874347760240839311376977296812282433585621613413622040665092175953930 _ _ midreplayChain71 rw72 (by decide +kernel)
private theorem smallPrime39043 : IsPrimeNat 39043 :=
  primeNatOfCompact 39043 2 16 [2,3,3,3,3,241]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime241 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime234259 : IsPrimeNat 234259 :=
  primeNatOfCompact 234259 2 18 [2,3,39043]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime39043 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110570249 : IsPrimeNat 110570249 :=
  primeNatOfCompact 110570249 3 27 [2,2,2,59,234259]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime234259 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw73 : intervalExcluded (runQ 110570249 593 3) 71689526512585631685931813605920273057276997187212199437391864041026652239136764931491259676427570994264190325607077261530302854812640277082047408474971040508642648474433430470275534684170 :=
  replay_one_prime 110570249 593 3 3 3 623 24 71689526512585631685931813605920273057276997187212199437391864041026652239136764931491259676427570994264190325607077261530302854812640277082047408474971040508642648474433430470275534684170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110570249.2 (lucasChecks_of_half (110570249) (runP 110570249 593) 3 623 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110570249 593) (runQ 110570249 593 3) 3 623 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain73 : intervalExcluded (runQ 116063459 497 3) 71689526512585631685931813605920273057276997187212199437391864041026652239136764931491259676427570994264190325607077261530302854812640277082047408474971040508642648474433430470275534684170 :=
  intervalExcluded_join _ 29471024352180233038831678076173239177460360931957071791564602448961889588181927294712751816890055127029537445010848392565208827451466143432603306754789789751721607763555928576566556098555 _ _ midreplayChain72 rw73 (by decide +kernel)
private theorem smallPrime14621 : IsPrimeNat 14621 :=
  primeNatOfCompact 14621 2 14 [2,2,5,17,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68718701 : IsPrimeNat 68718701 :=
  primeNatOfCompact 68718701 2 27 [2,2,5,5,47,14621]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime14621 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw74 : intervalExcluded (runQ 68718701 595 3) 178218324795486162311949725484401037174525087445027863026355298335918995651433139033066059490117744034785111499296176345555654281625656399538663183468688794085009325659118197441742357135370 :=
  replay_one_prime 68718701 595 3 3 3 625 24 178218324795486162311949725484401037174525087445027863026355298335918995651433139033066059490117744034785111499296176345555654281625656399538663183468688794085009325659118197441742357135370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68718701.2 (lucasChecks_of_half (68718701) (runP 68718701 595) 3 625 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68718701 595) (runQ 68718701 595 3) 3 625 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain74 : intervalExcluded (runQ 116063459 497 3) 178218324795486162311949725484401037174525087445027863026355298335918995651433139033066059490117744034785111499296176345555654281625656399538663183468688794085009325659118197441742357135370 :=
  intervalExcluded_join _ 71689526512585631685931813605920273057276997187212199437391864041026652239136764931491259676427570994264190325607077261530302854812640277082047408474971040508642648474433430470275534684170 _ _ midreplayChain73 rw74 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16349 : IsPrimeNat 16349 :=
  primeNatOfCompact 16349 2 14 [2,2,61,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime67 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85636063 : IsPrimeNat 85636063 :=
  primeNatOfCompact 85636063 6 27 [2,3,3,3,97,16349]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime16349 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw75 : intervalExcluded (runQ 85636063 596 3) 444185220845216940622156182620939611089067949160532447051941013514750643336603651297873170031472830244003942967890263617966637060485600676510056012709122429356104562213181604831776064143370 :=
  replay_one_prime 85636063 596 3 3 3 626 24 444185220845216940622156182620939611089067949160532447051941013514750643336603651297873170031472830244003942967890263617966637060485600676510056012709122429356104562213181604831776064143370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85636063.2 (lucasChecks_of_half (85636063) (runP 85636063 596) 3 626 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85636063 596) (runQ 85636063 596 3) 3 626 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain75 : intervalExcluded (runQ 116063459 497 3) 444185220845216940622156182620939611089067949160532447051941013514750643336603651297873170031472830244003942967890263617966637060485600676510056012709122429356104562213181604831776064143370 :=
  intervalExcluded_join _ 178218324795486162311949725484401037174525087445027863026355298335918995651433139033066059490117744034785111499296176345555654281625656399538663183468688794085009325659118197441742357135370 _ _ midreplayChain74 rw75 (by decide +kernel)
private theorem smallPrime8429 : IsPrimeNat 8429 :=
  primeNatOfCompact 8429 2 14 [2,2,7,7,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106626851 : IsPrimeNat 106626851 :=
  primeNatOfCompact 106626851 2 27 [2,5,5,11,23,8429]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime8429 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw76 : intervalExcluded (runQ 106626851 599 1) 1106124445713134682298379237332564375164981508877064288031847136849957783538138141007119374879331357887755817785545160410834148992101052823498832319481798307699208150088010122892703894077435 :=
  replay_one_prime 106626851 599 1 3 2 627 6 1106124445713134682298379237332564375164981508877064288031847136849957783538138141007119374879331357887755817785545160410834148992101052823498832319481798307699208150088010122892703894077435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106626851.2 (lucasChecks_of_half (106626851) (runP 106626851 599) 3 627 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106626851 599) (runQ 106626851 599 1) 2 627 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain76 : intervalExcluded (runQ 116063459 497 3) 1106124445713134682298379237332564375164981508877064288031847136849957783538138141007119374879331357887755817785545160410834148992101052823498832319481798307699208150088010122892703894077435 :=
  intervalExcluded_join _ 444185220845216940622156182620939611089067949160532447051941013514750643336603651297873170031472830244003942967890263617966637060485600676510056012709122429356104562213181604831776064143370 _ _ midreplayChain75 rw76 (by decide +kernel)
private theorem smallPrime133243657 : IsPrimeNat 133243657 :=
  primeNatOfCompact 133243657 11 27 [2,2,2,3,7,13,13,13,19,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw77 : intervalExcluded (runQ 133243657 598 3) 2764483145880694497917212518168839151686137942499268015735823333634186296549936092156941754651950545547675991758805273388241849741776738614425740725993064382146177231135360841280838078300170 :=
  replay_one_prime 133243657 598 3 3 3 628 24 2764483145880694497917212518168839151686137942499268015735823333634186296549936092156941754651950545547675991758805273388241849741776738614425740725993064382146177231135360841280838078300170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime133243657.2 (lucasChecks_of_half (133243657) (runP 133243657 598) 3 628 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 133243657 598) (runQ 133243657 598 3) 3 628 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain77 : intervalExcluded (runQ 116063459 497 3) 2764483145880694497917212518168839151686137942499268015735823333634186296549936092156941754651950545547675991758805273388241849741776738614425740725993064382146177231135360841280838078300170 :=
  intervalExcluded_join _ 1106124445713134682298379237332564375164981508877064288031847136849957783538138141007119374879331357887755817785545160410834148992101052823498832319481798307699208150088010122892703894077435 _ _ midreplayChain76 rw77 (by decide +kernel)
private theorem smallPrime367 : IsPrimeNat 367 :=
  primeNatOfCompact 367 6 9 [2,3,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2203 : IsPrimeNat 2203 :=
  primeNatOfCompact 2203 5 12 [2,3,367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime367 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82348141 : IsPrimeNat 82348141 :=
  primeNatOfCompact 82348141 2 27 [2,2,3,5,7,89,2203]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime2203 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw78 : intervalExcluded (runQ 82348141 600 3) 6834097862958144407351738260174970378345904301752378800488905783460987281925531385195434368507800095873590284051388191620063012369486210122283735617779365835419881495462835717385723649720330 :=
  replay_one_prime 82348141 600 3 3 3 630 24 6834097862958144407351738260174970378345904301752378800488905783460987281925531385195434368507800095873590284051388191620063012369486210122283735617779365835419881495462835717385723649720330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82348141.2 (lucasChecks_of_half (82348141) (runP 82348141 600) 3 630 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82348141 600) (runQ 82348141 600 3) 3 630 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain78 : intervalExcluded (runQ 116063459 497 3) 6834097862958144407351738260174970378345904301752378800488905783460987281925531385195434368507800095873590284051388191620063012369486210122283735617779365835419881495462835717385723649720330 :=
  intervalExcluded_join _ 2764483145880694497917212518168839151686137942499268015735823333634186296549936092156941754651950545547675991758805273388241849741776738614425740725993064382146177231135360841280838078300170 _ _ midreplayChain77 rw78 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1811 : IsPrimeNat 1811 :=
  primeNatOfCompact 1811 6 11 [2,5,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime709 : IsPrimeNat 709 :=
  primeNatOfCompact 709 2 10 [2,2,3,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102719921 : IsPrimeNat 102719921 :=
  primeNatOfCompact 102719921 3 27 [2,2,2,2,5,709,1811]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime709 (PrimeFactors.cons smallPrime1811 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw79 : intervalExcluded (runQ 102719921 603 1) 17049516456949026203998032531125393673210701879707630848601552849955792449070472927137373699639585397123357525803190990882131380369974504083835618395882978197271732680481623582148378063011835 :=
  replay_one_prime 102719921 603 1 3 2 631 6 17049516456949026203998032531125393673210701879707630848601552849955792449070472927137373699639585397123357525803190990882131380369974504083835618395882978197271732680481623582148378063011835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102719921.2 (lucasChecks_of_half (102719921) (runP 102719921 603) 3 631 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102719921 603) (runQ 102719921 603 1) 2 631 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain79 : intervalExcluded (runQ 116063459 497 3) 17049516456949026203998032531125393673210701879707630848601552849955792449070472927137373699639585397123357525803190990882131380369974504083835618395882978197271732680481623582148378063011835 :=
  intervalExcluded_join _ 6834097862958144407351738260174970378345904301752378800488905783460987281925531385195434368507800095873590284051388191620063012369486210122283735617779365835419881495462835717385723649720330 _ _ midreplayChain78 rw79 (by decide +kernel)
private theorem smallPrime739 : IsPrimeNat 739 :=
  primeNatOfCompact 739 3 10 [2,3,3,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime375413 : IsPrimeNat 375413 :=
  primeNatOfCompact 375413 2 19 [2,2,127,739]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime127 (PrimeFactors.cons smallPrime739 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128391247 : IsPrimeNat 128391247 :=
  primeNatOfCompact 128391247 3 27 [2,3,3,19,375413]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime375413 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw80 : intervalExcluded (runQ 128391247 604 1) 42620918266763606443330184847353136244515462742244646392740539131493843096108728705017355875920695454967456323583161009216945911466040709621072383590784795031560231762594291954267316824309755 :=
  replay_one_prime 128391247 604 1 3 2 632 6 42620918266763606443330184847353136244515462742244646392740539131493843096108728705017355875920695454967456323583161009216945911466040709621072383590784795031560231762594291954267316824309755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128391247.2 (lucasChecks_of_half (128391247) (runP 128391247 604) 3 632 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128391247 604) (runQ 128391247 604 1) 2 632 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain80 : intervalExcluded (runQ 116063459 497 3) 42620918266763606443330184847353136244515462742244646392740539131493843096108728705017355875920695454967456323583161009216945911466040709621072383590784795031560231762594291954267316824309755 :=
  intervalExcluded_join _ 17049516456949026203998032531125393673210701879707630848601552849955792449070472927137373699639585397123357525803190990882131380369974504083835618395882978197271732680481623582148378063011835 _ _ midreplayChain79 rw80 (by decide +kernel)
private theorem smallPrime2801 : IsPrimeNat 2801 :=
  primeNatOfCompact 2801 3 12 [2,2,2,2,5,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13360771 : IsPrimeNat 13360771 :=
  primeNatOfCompact 13360771 2 24 [2,3,3,5,53,2801]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime2801 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80164627 : IsPrimeNat 80164627 :=
  primeNatOfCompact 80164627 2 27 [2,3,13360771]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13360771 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw81 : intervalExcluded (runQ 80164627 606 1) 106446197699212034530807568404694008597697095860886504850940214865429506564293479853246050716196901887807396506362630959875949520822090828468659673367178487828737396943638189505019466366320635 :=
  replay_one_prime 80164627 606 1 3 2 634 6 106446197699212034530807568404694008597697095860886504850940214865429506564293479853246050716196901887807396506362630959875949520822090828468659673367178487828737396943638189505019466366320635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80164627.2 (lucasChecks_of_half (80164627) (runP 80164627 606) 3 634 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80164627 606) (runQ 80164627 606 1) 2 634 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain81 : intervalExcluded (runQ 116063459 497 3) 106446197699212034530807568404694008597697095860886504850940214865429506564293479853246050716196901887807396506362630959875949520822090828468659673367178487828737396943638189505019466366320635 :=
  intervalExcluded_join _ 42620918266763606443330184847353136244515462742244646392740539131493843096108728705017355875920695454967456323583161009216945911466040709621072383590784795031560231762594291954267316824309755 _ _ midreplayChain80 rw81 (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19739 : IsPrimeNat 19739 :=
  primeNatOfCompact 19739 2 15 [2,71,139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime139 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime317 : IsPrimeNat 317 :=
  primeNatOfCompact 317 2 9 [2,2,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime79 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100116209 : IsPrimeNat 100116209 :=
  primeNatOfCompact 100116209 3 27 [2,2,2,2,317,19739]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime317 (PrimeFactors.cons smallPrime19739 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw82 : intervalExcluded (runQ 100116209 605 3) 265877611483419767783652195055710592798363282296605664863537490119482433416865470260963627808743342984736144543574586605855751722017600036982682693919356107719825838858459160568816354470133770 :=
  replay_one_prime 100116209 605 3 3 3 635 24 265877611483419767783652195055710592798363282296605664863537490119482433416865470260963627808743342984736144543574586605855751722017600036982682693919356107719825838858459160568816354470133770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100116209.2 (lucasChecks_of_half (100116209) (runP 100116209 605) 3 635 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100116209 605) (runQ 100116209 605 3) 3 635 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain82 : intervalExcluded (runQ 116063459 497 3) 265877611483419767783652195055710592798363282296605664863537490119482433416865470260963627808743342984736144543574586605855751722017600036982682693919356107719825838858459160568816354470133770 :=
  intervalExcluded_join _ 106446197699212034530807568404694008597697095860886504850940214865429506564293479853246050716196901887807396506362630959875949520822090828468659673367178487828737396943638189505019466366320635 _ _ midreplayChain81 rw82 (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime653 : IsPrimeNat 653 :=
  primeNatOfCompact 653 2 10 [2,2,163]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime163 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1307 : IsPrimeNat 1307 :=
  primeNatOfCompact 1307 2 11 [2,653]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime653 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime141157 : IsPrimeNat 141157 :=
  primeNatOfCompact 141157 2 18 [2,2,3,3,3,1307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1307 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123653533 : IsPrimeNat 123653533 :=
  primeNatOfCompact 123653533 5 27 [2,2,3,73,141157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime141157 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw83 : intervalExcluded (runQ 123653533 608 1) 656770893223218733911272520553464956409645444594324269073959313246201622025713682056710408662161042280244337769754547594356917545655571771676639792085735084209691541946762329775160221226762235 :=
  replay_one_prime 123653533 608 1 3 2 636 6 656770893223218733911272520553464956409645444594324269073959313246201622025713682056710408662161042280244337769754547594356917545655571771676639792085735084209691541946762329775160221226762235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123653533.2 (lucasChecks_of_half (123653533) (runP 123653533 608) 3 636 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123653533 608) (runQ 123653533 608 1) 2 636 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain83 : intervalExcluded (runQ 116063459 497 3) 656770893223218733911272520553464956409645444594324269073959313246201622025713682056710408662161042280244337769754547594356917545655571771676639792085735084209691541946762329775160221226762235 :=
  intervalExcluded_join _ 265877611483419767783652195055710592798363282296605664863537490119482433416865470260963627808743342984736144543574586605855751722017600036982682693919356107719825838858459160568816354470133770 _ _ midreplayChain82 rw83 (by decide +kernel)
private theorem smallPrime4637 : IsPrimeNat 4637 :=
  primeNatOfCompact 4637 2 13 [2,2,19,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime461 : IsPrimeNat 461 :=
  primeNatOfCompact 461 2 9 [2,2,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76955653 : IsPrimeNat 76955653 :=
  primeNatOfCompact 76955653 2 27 [2,2,3,3,461,4637]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime461 (PrimeFactors.cons smallPrime4637 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw84 : intervalExcluded (runQ 76955653 610 1) 1634962842812944857142908189453764079126499383959584696066362915689372032504658939060270361397387954934916805413850160184046361369814862913063477775301154570015134190758301627294346632348303355 :=
  replay_one_prime 76955653 610 1 3 2 638 6 1634962842812944857142908189453764079126499383959584696066362915689372032504658939060270361397387954934916805413850160184046361369814862913063477775301154570015134190758301627294346632348303355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76955653.2 (lucasChecks_of_half (76955653) (runP 76955653 610) 3 638 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76955653 610) (runQ 76955653 610 1) 2 638 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain84 : intervalExcluded (runQ 116063459 497 3) 1634962842812944857142908189453764079126499383959584696066362915689372032504658939060270361397387954934916805413850160184046361369814862913063477775301154570015134190758301627294346632348303355 :=
  intervalExcluded_join _ 656770893223218733911272520553464956409645444594324269073959313246201622025713682056710408662161042280244337769754547594356917545655571771676639792085735084209691541946762329775160221226762235 _ _ midreplayChain83 rw84 (by decide +kernel)
private theorem smallPrime491 : IsPrimeNat 491 :=
  primeNatOfCompact 491 2 9 [2,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime983 : IsPrimeNat 983 :=
  primeNatOfCompact 983 5 10 [2,491]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime491 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4779347 : IsPrimeNat 4779347 :=
  primeNatOfCompact 4779347 5 23 [2,11,13,17,983]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime983 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95586941 : IsPrimeNat 95586941 :=
  primeNatOfCompact 95586941 2 27 [2,2,5,4779347]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime4779347 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw85 : intervalExcluded (runQ 95586941 611 1) 4061588478578779237854627617122130566792384391854388363838543845676625700208740122914080359475107046456341589850512368320829885896002272430696852883894643038528098799943820187150869895934115835 :=
  replay_one_prime 95586941 611 1 3 2 639 6 4061588478578779237854627617122130566792384391854388363838543845676625700208740122914080359475107046456341589850512368320829885896002272430696852883894643038528098799943820187150869895934115835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95586941.2 (lucasChecks_of_half (95586941) (runP 95586941 611) 3 639 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95586941 611) (runQ 95586941 611 1) 2 639 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain85 : intervalExcluded (runQ 116063459 497 3) 4061588478578779237854627617122130566792384391854388363838543845676625700208740122914080359475107046456341589850512368320829885896002272430696852883894643038528098799943820187150869895934115835 :=
  intervalExcluded_join _ 1634962842812944857142908189453764079126499383959584696066362915689372032504658939060270361397387954934916805413850160184046361369814862913063477775301154570015134190758301627294346632348303355 _ _ midreplayChain84 rw85 (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119216689 : IsPrimeNat 119216689 :=
  primeNatOfCompact 119216689 17 27 [2,2,2,2,3,79,149,211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime149 (PrimeFactors.cons smallPrime211 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw86 : intervalExcluded (runQ 119216689 610 3) 10131282064915321150385431161381346324257440514016632268982402687473684939267856815613959064482501642124821787004860622221561180177723006234997325911664455668483404493385254973762306138932510730 :=
  replay_one_prime 119216689 610 3 3 3 640 24 10131282064915321150385431161381346324257440514016632268982402687473684939267856815613959064482501642124821787004860622221561180177723006234997325911664455668483404493385254973762306138932510730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119216689.2 (lucasChecks_of_half (119216689) (runP 119216689 610) 3 640 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119216689 610) (runQ 119216689 610 3) 3 640 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain86 : intervalExcluded (runQ 116063459 497 3) 10131282064915321150385431161381346324257440514016632268982402687473684939267856815613959064482501642124821787004860622221561180177723006234997325911664455668483404493385254973762306138932510730 :=
  intervalExcluded_join _ 4061588478578779237854627617122130566792384391854388363838543845676625700208740122914080359475107046456341589850512368320829885896002272430696852883894643038528098799943820187150869895934115835 _ _ midreplayChain85 rw86 (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5791 : IsPrimeNat 5791 :=
  primeNatOfCompact 5791 6 13 [2,3,5,193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime193 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1061 : IsPrimeNat 1061 :=
  primeNatOfCompact 1061 2 11 [2,2,5,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime53 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73731013 : IsPrimeNat 73731013 :=
  primeNatOfCompact 73731013 5 27 [2,2,3,1061,5791]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1061 (PrimeFactors.cons smallPrime5791 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw87 : intervalExcluded (runQ 73731013 614 1) 25063259042026855405730759054058719707987446686619085555733259101713760945501935936307421480723295942165499422663503416042900378016002014050622355122047344647555967167853374907225724171541544955 :=
  replay_one_prime 73731013 614 1 3 2 642 6 25063259042026855405730759054058719707987446686619085555733259101713760945501935936307421480723295942165499422663503416042900378016002014050622355122047344647555967167853374907225724171541544955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73731013.2 (lucasChecks_of_half (73731013) (runP 73731013 614) 3 642 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73731013 614) (runQ 73731013 614 1) 2 642 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain87 : intervalExcluded (runQ 116063459 497 3) 25063259042026855405730759054058719707987446686619085555733259101713760945501935936307421480723295942165499422663503416042900378016002014050622355122047344647555967167853374907225724171541544955 :=
  intervalExcluded_join _ 10131282064915321150385431161381346324257440514016632268982402687473684939267856815613959064482501642124821787004860622221561180177723006234997325911664455668483404493385254973762306138932510730 _ _ midreplayChain86 rw87 (by decide +kernel)
private theorem smallPrime40993 : IsPrimeNat 40993 :=
  primeNatOfCompact 40993 5 16 [2,2,2,2,2,3,7,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11478041 : IsPrimeNat 11478041 :=
  primeNatOfCompact 11478041 3 24 [2,2,2,5,7,40993]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime40993 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91824329 : IsPrimeNat 91824329 :=
  primeNatOfCompact 91824329 3 27 [2,2,2,11478041]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11478041 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw88 : intervalExcluded (runQ 91824329 613 3) 62427378939912267246653716931832108797556415844227470731991668688941215249195635913815960054356043760249700934828159595944983488160287074934043556175790247951525314731106882289585235281953423370 :=
  replay_one_prime 91824329 613 3 3 3 643 24 62427378939912267246653716931832108797556415844227470731991668688941215249195635913815960054356043760249700934828159595944983488160287074934043556175790247951525314731106882289585235281953423370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91824329.2 (lucasChecks_of_half (91824329) (runP 91824329 613) 3 643 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91824329 613) (runQ 91824329 613 3) 3 643 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain88 : intervalExcluded (runQ 116063459 497 3) 62427378939912267246653716931832108797556415844227470731991668688941215249195635913815960054356043760249700934828159595944983488160287074934043556175790247951525314731106882289585235281953423370 :=
  intervalExcluded_join _ 25063259042026855405730759054058719707987446686619085555733259101713760945501935936307421480723295942165499422663503416042900378016002014050622355122047344647555967167853374907225724171541544955 _ _ midreplayChain87 rw88 (by decide +kernel)
private theorem smallPrime217057 : IsPrimeNat 217057 :=
  primeNatOfCompact 217057 10 18 [2,2,2,2,2,3,7,17,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114606097 : IsPrimeNat 114606097 :=
  primeNatOfCompact 114606097 10 27 [2,2,2,2,3,11,217057]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime217057 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw89 : intervalExcluded (runQ 114606097 616 1) 155831429952367906147398448358933133038572031541136998687467635836612750900628834903121928789431263335960167366056260252865045914084408110572466353689501313064570534853105526511340748582902824955 :=
  replay_one_prime 114606097 616 1 3 2 644 6 155831429952367906147398448358933133038572031541136998687467635836612750900628834903121928789431263335960167366056260252865045914084408110572466353689501313064570534853105526511340748582902824955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114606097.2 (lucasChecks_of_half (114606097) (runP 114606097 616) 3 644 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114606097 616) (runQ 114606097 616 1) 2 644 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain89 : intervalExcluded (runQ 116063459 497 3) 155831429952367906147398448358933133038572031541136998687467635836612750900628834903121928789431263335960167366056260252865045914084408110572466353689501313064570534853105526511340748582902824955 :=
  intervalExcluded_join _ 62427378939912267246653716931832108797556415844227470731991668688941215249195635913815960054356043760249700934828159595944983488160287074934043556175790247951525314731106882289585235281953423370 _ _ midreplayChain88 rw89 (by decide +kernel)
private theorem smallPrime22189 : IsPrimeNat 22189 :=
  primeNatOfCompact 22189 2 15 [2,2,3,43,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71226691 : IsPrimeNat 71226691 :=
  primeNatOfCompact 71226691 2 27 [2,3,5,107,22189]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime22189 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw90 : intervalExcluded (runQ 71226691 616 3) 387391505333453719115057194038854228029430621717196033442432399394421150039131399068050648551754612474764375905424059163149077139353334209074021396335967011240053957467441814276794558147219947530 :=
  replay_one_prime 71226691 616 3 3 3 646 24 387391505333453719115057194038854228029430621717196033442432399394421150039131399068050648551754612474764375905424059163149077139353334209074021396335967011240053957467441814276794558147219947530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71226691.2 (lucasChecks_of_half (71226691) (runP 71226691 616) 3 646 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71226691 616) (runQ 71226691 616 3) 3 646 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain90 : intervalExcluded (runQ 116063459 497 3) 387391505333453719115057194038854228029430621717196033442432399394421150039131399068050648551754612474764375905424059163149077139353334209074021396335967011240053957467441814276794558147219947530 :=
  intervalExcluded_join _ 155831429952367906147398448358933133038572031541136998687467635836612750900628834903121928789431263335960167366056260252865045914084408110572466353689501313064570534853105526511340748582902824955 _ _ midreplayChain89 rw90 (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime467 : IsPrimeNat 467 :=
  primeNatOfCompact 467 2 9 [2,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime233 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2803 : IsPrimeNat 2803 :=
  primeNatOfCompact 2803 2 12 [2,3,467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime467 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6317963 : IsPrimeNat 6317963 :=
  primeNatOfCompact 6317963 5 23 [2,7,7,23,2803]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime2803 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88451483 : IsPrimeNat 88451483 :=
  primeNatOfCompact 88451483 2 27 [2,7,6317963]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime6317963 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw91 : intervalExcluded (runQ 88451483 617 3) 962149235554025413523485358671383908316709704694775046048418586613404591476155484449892464708615980082051239033531005304185051164519212939071653610291879160391164080274742868203523624435995115530 :=
  replay_one_prime 88451483 617 3 3 3 647 24 962149235554025413523485358671383908316709704694775046048418586613404591476155484449892464708615980082051239033531005304185051164519212939071653610291879160391164080274742868203523624435995115530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88451483.2 (lucasChecks_of_half (88451483) (runP 88451483 617) 3 647 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88451483 617) (runQ 88451483 617 3) 3 647 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain91 : intervalExcluded (runQ 116063459 497 3) 962149235554025413523485358671383908316709704694775046048418586613404591476155484449892464708615980082051239033531005304185051164519212939071653610291879160391164080274742868203523624435995115530 :=
  intervalExcluded_join _ 387391505333453719115057194038854228029430621717196033442432399394421150039131399068050648551754612474764375905424059163149077139353334209074021396335967011240053957467441814276794558147219947530 _ _ midreplayChain90 rw91 (by decide +kernel)
private theorem smallPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5039 : IsPrimeNat 5039 :=
  primeNatOfCompact 5039 11 13 [2,11,229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime229 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime241873 : IsPrimeNat 241873 :=
  primeNatOfCompact 241873 10 18 [2,2,2,2,3,5039]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5039 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110294089 : IsPrimeNat 110294089 :=
  primeNatOfCompact 110294089 14 27 [2,2,2,3,19,241873]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime241873 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw92 : intervalExcluded (runQ 110294089 618 3) 2399493367849528159237784577099708741730221083048867292905498891436179868352907873342373593510047761980248237568261974381577256440325273327795318947240349516659394526679120447483163278271913656330 :=
  replay_one_prime 110294089 618 3 3 3 648 24 2399493367849528159237784577099708741730221083048867292905498891436179868352907873342373593510047761980248237568261974381577256440325273327795318947240349516659394526679120447483163278271913656330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110294089.2 (lucasChecks_of_half (110294089) (runP 110294089 618) 3 648 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110294089 618) (runQ 110294089 618 3) 3 648 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain92 : intervalExcluded (runQ 116063459 497 3) 2399493367849528159237784577099708741730221083048867292905498891436179868352907873342373593510047761980248237568261974381577256440325273327795318947240349516659394526679120447483163278271913656330 :=
  intervalExcluded_join _ 962149235554025413523485358671383908316709704694775046048418586613404591476155484449892464708615980082051239033531005304185051164519212939071653610291879160391164080274742868203523624435995115530 _ _ midreplayChain91 rw92 (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime200227 : IsPrimeNat 200227 :=
  primeNatOfCompact 200227 2 18 [2,3,13,17,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime151 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67276273 : IsPrimeNat 67276273 :=
  primeNatOfCompact 67276273 10 27 [2,2,2,2,3,7,200227]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime200227 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw93 : intervalExcluded (runQ 67276273 620 3) 5854492197750843360683405875872443301259012926197750029497276381564121678376228863210645797889422758749009696735833185911313803040535791440296546286052169149271289568077226355249534927029361704970 :=
  replay_one_prime 67276273 620 3 3 3 650 24 5854492197750843360683405875872443301259012926197750029497276381564121678376228863210645797889422758749009696735833185911313803040535791440296546286052169149271289568077226355249534927029361704970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67276273.2 (lucasChecks_of_half (67276273) (runP 67276273 620) 3 650 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67276273 620) (runQ 67276273 620 3) 3 650 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain93 : intervalExcluded (runQ 116063459 497 3) 5854492197750843360683405875872443301259012926197750029497276381564121678376228863210645797889422758749009696735833185911313803040535791440296546286052169149271289568077226355249534927029361704970 :=
  intervalExcluded_join _ 2399493367849528159237784577099708741730221083048867292905498891436179868352907873342373593510047761980248237568261974381577256440325273327795318947240349516659394526679120447483163278271913656330 _ _ midreplayChain92 rw93 (by decide +kernel)
private theorem smallPrime1601 : IsPrimeNat 1601 :=
  primeNatOfCompact 1601 3 11 [2,2,2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12809 : IsPrimeNat 12809 :=
  primeNatOfCompact 12809 3 14 [2,2,2,1601]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1601 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8377087 : IsPrimeNat 8377087 :=
  primeNatOfCompact 8377087 3 23 [2,3,109,12809]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime12809 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83770871 : IsPrimeNat 83770871 :=
  primeNatOfCompact 83770871 7 27 [2,5,8377087]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime8377087 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw94 : intervalExcluded (runQ 83770871 623 1) 14579758622130937286285643839644697923280705797357241778576602619213309136418973671936186327137560256574480952088609394117170730757577238430790783570142340110718824819889860636108928423611429027835 :=
  replay_one_prime 83770871 623 1 3 2 651 6 14579758622130937286285643839644697923280705797357241778576602619213309136418973671936186327137560256574480952088609394117170730757577238430790783570142340110718824819889860636108928423611429027835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83770871.2 (lucasChecks_of_half (83770871) (runP 83770871 623) 3 651 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83770871 623) (runQ 83770871 623 1) 2 651 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain94 : intervalExcluded (runQ 116063459 497 3) 14579758622130937286285643839644697923280705797357241778576602619213309136418973671936186327137560256574480952088609394117170730757577238430790783570142340110718824819889860636108928423611429027835 :=
  intervalExcluded_join _ 5854492197750843360683405875872443301259012926197750029497276381564121678376228863210645797889422758749009696735833185911313803040535791440296546286052169149271289568077226355249534927029361704970 _ _ midreplayChain93 rw94 (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime601093 : IsPrimeNat 601093 :=
  primeNatOfCompact 601093 5 20 [2,2,3,3,59,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime283 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104590183 : IsPrimeNat 104590183 :=
  primeNatOfCompact 104590183 6 27 [2,3,29,601093]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime601093 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw95 : intervalExcluded (runQ 104590183 624 1) 36406440668009828398086940732925210023795717241969582338389972033639218544442075122269832726877467787308834735858527452728383597018556295161621057713834220208318525169858209156620306162494618992635 :=
  replay_one_prime 104590183 624 1 3 2 652 6 36406440668009828398086940732925210023795717241969582338389972033639218544442075122269832726877467787308834735858527452728383597018556295161621057713834220208318525169858209156620306162494618992635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104590183.2 (lucasChecks_of_half (104590183) (runP 104590183 624) 3 652 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104590183 624) (runQ 104590183 624 1) 2 652 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain95 : intervalExcluded (runQ 116063459 497 3) 36406440668009828398086940732925210023795717241969582338389972033639218544442075122269832726877467787308834735858527452728383597018556295161621057713834220208318525169858209156620306162494618992635 :=
  intervalExcluded_join _ 14579758622130937286285643839644697923280705797357241778576602619213309136418973671936186327137560256574480952088609394117170730757577238430790783570142340110718824819889860636108928423611429027835 _ _ midreplayChain94 rw95 (by decide +kernel)
#print axioms midreplayChain95
end Erdos287
