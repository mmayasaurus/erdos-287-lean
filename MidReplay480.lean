module

public import CompactPrime
public import MidReplay432

@[expose] public section

namespace Erdos287
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123511631 : IsPrimeNat 123511631 :=
  primeNatOfCompact 123511631 31 27 [2,5,11,17,257,257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime257 (PrimeFactors.cons smallPrime257 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw432 : intervalExcluded (runQ 123511631 1063 1) 61032794004055367910974690412997986200728856541174214731581852627155429636052101306242206490113076880738788176625405614980426645343188546281751941224452921642862058269818619071925520558477686778179629560618291827307862228789036281445589334918947169391820903176375984581449804430972550802490144791242760828167359467709431797514235 :=
  replay_one_prime 123511631 1063 1 3 2 1091 6 61032794004055367910974690412997986200728856541174214731581852627155429636052101306242206490113076880738788176625405614980426645343188546281751941224452921642862058269818619071925520558477686778179629560618291827307862228789036281445589334918947169391820903176375984581449804430972550802490144791242760828167359467709431797514235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123511631.2 (lucasChecks_of_half (123511631) (runP 123511631 1063) 3 1091 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123511631 1063) (runQ 123511631 1063 1) 2 1091 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain432 : intervalExcluded (runQ 116063459 497 3) 61032794004055367910974690412997986200728856541174214731581852627155429636052101306242206490113076880738788176625405614980426645343188546281751941224452921642862058269818619071925520558477686778179629560618291827307862228789036281445589334918947169391820903176375984581449804430972550802490144791242760828167359467709431797514235 :=
  intervalExcluded_join _ 24616326844968217960893815506426721806516252173862562924303823696994569470569764807867869494645649363529015556563454194098708149239526995044565523091829922841042299790078979958212664171433542957963694323040525105483824742295965916374622668437949977123790509649580551266943182715567258960573374403896996357532274463129338820689930 _ _ midreplayChain431 rw432 (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime677 : IsPrimeNat 677 :=
  primeNatOfCompact 677 2 10 [2,2,13,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime318191 : IsPrimeNat 318191 :=
  primeNatOfCompact 318191 11 19 [2,5,47,677]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime677 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1909147 : IsPrimeNat 1909147 :=
  primeNatOfCompact 1909147 2 21 [2,3,318191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime318191 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76365881 : IsPrimeNat 76365881 :=
  primeNatOfCompact 76365881 3 27 [2,2,2,5,1909147]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1909147 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw433 : intervalExcluded (runQ 76365881 1065 1) 150943617091776749132256598638579878115106486510226123804014107772081445773819570989308266781819208771305092391837419968013444127460583552197290997317185977546717958610652127349237085010455754394749721591815389762198663130862495655119520950226605433882178674015879539306053875125296419374444724183127806498330186286514888989736955 :=
  replay_one_prime 76365881 1065 1 3 2 1093 6 150943617091776749132256598638579878115106486510226123804014107772081445773819570989308266781819208771305092391837419968013444127460583552197290997317185977546717958610652127349237085010455754394749721591815389762198663130862495655119520950226605433882178674015879539306053875125296419374444724183127806498330186286514888989736955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76365881.2 (lucasChecks_of_half (76365881) (runP 76365881 1065) 3 1093 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76365881 1065) (runQ 76365881 1065 1) 2 1093 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain433 : intervalExcluded (runQ 116063459 497 3) 150943617091776749132256598638579878115106486510226123804014107772081445773819570989308266781819208771305092391837419968013444127460583552197290997317185977546717958610652127349237085010455754394749721591815389762198663130862495655119520950226605433882178674015879539306053875125296419374444724183127806498330186286514888989736955 :=
  intervalExcluded_join _ 61032794004055367910974690412997986200728856541174214731581852627155429636052101306242206490113076880738788176625405614980426645343188546281751941224452921642862058269818619071925520558477686778179629560618291827307862228789036281445589334918947169391820903176375984581449804430972550802490144791242760828167359467709431797514235 _ _ midreplayChain432 rw433 (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1993 : IsPrimeNat 1993 :=
  primeNatOfCompact 1993 5 11 [2,2,2,3,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5173829 : IsPrimeNat 5173829 :=
  primeNatOfCompact 5173829 2 23 [2,2,11,59,1993]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime1993 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93128923 : IsPrimeNat 93128923 :=
  primeNatOfCompact 93128923 2 27 [2,3,3,5173829]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5173829 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw434 : intervalExcluded (runQ 93128923 1066 1) 368154372329746599875623554735241260382529656641069521513999083795546718388509607911321638530890487430736157129315719220728600017357984023458015081309555493234682270480677331482453390374248105536438672825515176427514471008775038723208350660435394440179247295128224773398710996875563986280689170238388198272521508584507812725391355 :=
  replay_one_prime 93128923 1066 1 3 2 1094 6 368154372329746599875623554735241260382529656641069521513999083795546718388509607911321638530890487430736157129315719220728600017357984023458015081309555493234682270480677331482453390374248105536438672825515176427514471008775038723208350660435394440179247295128224773398710996875563986280689170238388198272521508584507812725391355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93128923.2 (lucasChecks_of_half (93128923) (runP 93128923 1066) 3 1094 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93128923 1066) (runQ 93128923 1066 1) 2 1094 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain434 : intervalExcluded (runQ 116063459 497 3) 368154372329746599875623554735241260382529656641069521513999083795546718388509607911321638530890487430736157129315719220728600017357984023458015081309555493234682270480677331482453390374248105536438672825515176427514471008775038723208350660435394440179247295128224773398710996875563986280689170238388198272521508584507812725391355 :=
  intervalExcluded_join _ 150943617091776749132256598638579878115106486510226123804014107772081445773819570989308266781819208771305092391837419968013444127460583552197290997317185977546717958610652127349237085010455754394749721591815389762198663130862495655119520950226605433882178674015879539306053875125296419374444724183127806498330186286514888989736955 _ _ midreplayChain433 rw434 (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1279 : IsPrimeNat 1279 :=
  primeNatOfCompact 1279 3 11 [2,3,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4028851 : IsPrimeNat 4028851 :=
  primeNatOfCompact 4028851 3 22 [2,3,3,5,5,7,1279]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1279 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112807829 : IsPrimeNat 112807829 :=
  primeNatOfCompact 112807829 2 27 [2,2,7,4028851]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime4028851 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw435 : intervalExcluded (runQ 112807829 1067 1) 891896827355694558007521749842317759327612541890868532004026928368208556851498162694685485912738523215030281356544379684579089702723535061239433725047790623474271133527786984373241781434719830120413334385659390892770945940894260481377325767515491219742576819395566580558985718238321223641989930848958386565786908954658251273666555 :=
  replay_one_prime 112807829 1067 1 3 2 1095 6 891896827355694558007521749842317759327612541890868532004026928368208556851498162694685485912738523215030281356544379684579089702723535061239433725047790623474271133527786984373241781434719830120413334385659390892770945940894260481377325767515491219742576819395566580558985718238321223641989930848958386565786908954658251273666555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112807829.2 (lucasChecks_of_half (112807829) (runP 112807829 1067) 3 1095 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112807829 1067) (runQ 112807829 1067 1) 2 1095 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain435 : intervalExcluded (runQ 116063459 497 3) 891896827355694558007521749842317759327612541890868532004026928368208556851498162694685485912738523215030281356544379684579089702723535061239433725047790623474271133527786984373241781434719830120413334385659390892770945940894260481377325767515491219742576819395566580558985718238321223641989930848958386565786908954658251273666555 :=
  intervalExcluded_join _ 368154372329746599875623554735241260382529656641069521513999083795546718388509607911321638530890487430736157129315719220728600017357984023458015081309555493234682270480677331482453390374248105536438672825515176427514471008775038723208350660435394440179247295128224773398710996875563986280689170238388198272521508584507812725391355 _ _ midreplayChain434 rw435 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime373 : IsPrimeNat 373 :=
  primeNatOfCompact 373 2 9 [2,2,3,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime613213 : IsPrimeNat 613213 :=
  primeNatOfCompact 613213 2 20 [2,2,3,137,373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime137 (PrimeFactors.cons smallPrime373 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68679857 : IsPrimeNat 68679857 :=
  primeNatOfCompact 68679857 3 27 [2,2,2,2,7,613213]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime613213 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw436 : intervalExcluded (runQ 68679857 1067 3) 2172024658378729737973586875909478100466975409250056940067040661317143406092400343938317750356223813253225889995178756995335739897032320284806138800783395208719202800362954085862798766399867965466626632323551579641608417124146525751568036887063190703073480928973549847742220770639959521241983573538902183403918392915014725843025930 :=
  replay_one_prime 68679857 1067 3 3 3 1097 24 2172024658378729737973586875909478100466975409250056940067040661317143406092400343938317750356223813253225889995178756995335739897032320284806138800783395208719202800362954085862798766399867965466626632323551579641608417124146525751568036887063190703073480928973549847742220770639959521241983573538902183403918392915014725843025930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68679857.2 (lucasChecks_of_half (68679857) (runP 68679857 1067) 3 1097 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68679857 1067) (runQ 68679857 1067 3) 3 1097 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain436 : intervalExcluded (runQ 116063459 497 3) 2172024658378729737973586875909478100466975409250056940067040661317143406092400343938317750356223813253225889995178756995335739897032320284806138800783395208719202800362954085862798766399867965466626632323551579641608417124146525751568036887063190703073480928973549847742220770639959521241983573538902183403918392915014725843025930 :=
  intervalExcluded_join _ 891896827355694558007521749842317759327612541890868532004026928368208556851498162694685485912738523215030281356544379684579089702723535061239433725047790623474271133527786984373241781434719830120413334385659390892770945940894260481377325767515491219742576819395566580558985718238321223641989930848958386565786908954658251273666555 _ _ midreplayChain435 rw436 (by decide +kernel)
private theorem smallPrime4933 : IsPrimeNat 4933 :=
  primeNatOfCompact 4933 2 13 [2,2,3,3,137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime137 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime49331 : IsPrimeNat 49331 :=
  primeNatOfCompact 49331 2 16 [2,5,4933]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime4933 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1282607 : IsPrimeNat 1282607 :=
  primeNatOfCompact 1282607 7 21 [2,13,49331]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime49331 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84652063 : IsPrimeNat 84652063 :=
  primeNatOfCompact 84652063 3 27 [2,3,11,1282607]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1282607 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw437 : intervalExcluded (runQ 84652063 1070 1) 5354302593222630257920122593017697240046691761844716795031834451413621510381667152751588935811946454157943660048766316838162658373478951471479831548008622690125755642330507826845505823624644594247268222382324549789640742779168294399706155688413768956379469492161798387108315628441754143711342663750167114656224582526448190420418555 :=
  replay_one_prime 84652063 1070 1 3 2 1098 6 5354302593222630257920122593017697240046691761844716795031834451413621510381667152751588935811946454157943660048766316838162658373478951471479831548008622690125755642330507826845505823624644594247268222382324549789640742779168294399706155688413768956379469492161798387108315628441754143711342663750167114656224582526448190420418555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime84652063.2 (lucasChecks_of_half (84652063) (runP 84652063 1070) 3 1098 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84652063 1070) (runQ 84652063 1070 1) 2 1098 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain437 : intervalExcluded (runQ 116063459 497 3) 5354302593222630257920122593017697240046691761844716795031834451413621510381667152751588935811946454157943660048766316838162658373478951471479831548008622690125755642330507826845505823624644594247268222382324549789640742779168294399706155688413768956379469492161798387108315628441754143711342663750167114656224582526448190420418555 :=
  intervalExcluded_join _ 2172024658378729737973586875909478100466975409250056940067040661317143406092400343938317750356223813253225889995178756995335739897032320284806138800783395208719202800362954085862798766399867965466626632323551579641608417124146525751568036887063190703073480928973549847742220770639959521241983573538902183403918392915014725843025930 _ _ midreplayChain436 rw437 (by decide +kernel)
private theorem smallPrime2311 : IsPrimeNat 2311 :=
  primeNatOfCompact 2311 3 12 [2,3,5,7,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1621 : IsPrimeNat 1621 :=
  primeNatOfCompact 1621 2 11 [2,2,3,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104891669 : IsPrimeNat 104891669 :=
  primeNatOfCompact 104891669 2 27 [2,2,7,1621,2311]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1621 (PrimeFactors.cons smallPrime2311 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw438 : intervalExcluded (runQ 104891669 1069 3) 13268943849227862912759542020050568880883414189880826967281825694914822561577356824832304580202586054288096915263216216340473217534486609173683704103217852123900638528093852020485032030210736884756695475604538500783117746829316158106354284117838077694929437274728519040706646689662825143943593819601557204464249328454697845585346570 :=
  replay_one_prime 104891669 1069 3 3 3 1099 24 13268943849227862912759542020050568880883414189880826967281825694914822561577356824832304580202586054288096915263216216340473217534486609173683704103217852123900638528093852020485032030210736884756695475604538500783117746829316158106354284117838077694929437274728519040706646689662825143943593819601557204464249328454697845585346570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104891669.2 (lucasChecks_of_half (104891669) (runP 104891669 1069) 3 1099 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104891669 1069) (runQ 104891669 1069 3) 3 1099 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain438 : intervalExcluded (runQ 116063459 497 3) 13268943849227862912759542020050568880883414189880826967281825694914822561577356824832304580202586054288096915263216216340473217534486609173683704103217852123900638528093852020485032030210736884756695475604538500783117746829316158106354284117838077694929437274728519040706646689662825143943593819601557204464249328454697845585346570 :=
  intervalExcluded_join _ 5354302593222630257920122593017697240046691761844716795031834451413621510381667152751588935811946454157943660048766316838162658373478951471479831548008622690125755642330507826845505823624644594247268222382324549789640742779168294399706155688413768956379469492161798387108315628441754143711342663750167114656224582526448190420418555 _ _ midreplayChain437 rw438 (by decide +kernel)
private theorem smallPrime331 : IsPrimeNat 331 :=
  primeNatOfCompact 331 3 9 [2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime130793989 : IsPrimeNat 130793989 :=
  primeNatOfCompact 130793989 2 27 [2,2,3,13,17,149,331]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime149 (PrimeFactors.cons smallPrime331 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw439 : intervalExcluded (runQ 130793989 1070 3) 33091247615814498295474343126631570437686668630160071028511567869905981914653310191797813267851933181768911518909495737066734523387176700962019881368376941648189176067671942032592637152604193718888418025125899694121629315756208673939295656874549078589105988478208539086101789444396121975824063332645303935121249287379746755937566730 :=
  replay_one_prime 130793989 1070 3 3 3 1100 24 33091247615814498295474343126631570437686668630160071028511567869905981914653310191797813267851933181768911518909495737066734523387176700962019881368376941648189176067671942032592637152604193718888418025125899694121629315756208673939295656874549078589105988478208539086101789444396121975824063332645303935121249287379746755937566730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime130793989.2 (lucasChecks_of_half (130793989) (runP 130793989 1070) 3 1100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 130793989 1070) (runQ 130793989 1070 3) 3 1100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain439 : intervalExcluded (runQ 116063459 497 3) 33091247615814498295474343126631570437686668630160071028511567869905981914653310191797813267851933181768911518909495737066734523387176700962019881368376941648189176067671942032592637152604193718888418025125899694121629315756208673939295656874549078589105988478208539086101789444396121975824063332645303935121249287379746755937566730 :=
  intervalExcluded_join _ 13268943849227862912759542020050568880883414189880826967281825694914822561577356824832304580202586054288096915263216216340473217534486609173683704103217852123900638528093852020485032030210736884756695475604538500783117746829316158106354284117838077694929437274728519040706646689662825143943593819601557204464249328454697845585346570 _ _ midreplayChain438 rw439 (by decide +kernel)
private theorem smallPrime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime607213 : IsPrimeNat 607213 :=
  primeNatOfCompact 607213 11 20 [2,2,3,3,101,167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime167 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80152117 : IsPrimeNat 80152117 :=
  primeNatOfCompact 80152117 6 27 [2,2,3,11,607213]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime607213 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw440 : intervalExcluded (runQ 80152117 1074 1) 81114845440755988187657771360851130539804946950117707375851027030367428932018462497699975169012407353409003009344156166943547912632841964478408257363089330568175627040769936771745156159862306505446808920088829220232775227831657649343419792400420238557483497621775960215673327356247326104642973941366566027996860989329657509330288635 :=
  replay_one_prime 80152117 1074 1 3 2 1102 6 81114845440755988187657771360851130539804946950117707375851027030367428932018462497699975169012407353409003009344156166943547912632841964478408257363089330568175627040769936771745156159862306505446808920088829220232775227831657649343419792400420238557483497621775960215673327356247326104642973941366566027996860989329657509330288635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80152117.2 (lucasChecks_of_half (80152117) (runP 80152117 1074) 3 1102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80152117 1074) (runQ 80152117 1074 1) 2 1102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain440 : intervalExcluded (runQ 116063459 497 3) 81114845440755988187657771360851130539804946950117707375851027030367428932018462497699975169012407353409003009344156166943547912632841964478408257363089330568175627040769936771745156159862306505446808920088829220232775227831657649343419792400420238557483497621775960215673327356247326104642973941366566027996860989329657509330288635 :=
  intervalExcluded_join _ 33091247615814498295474343126631570437686668630160071028511567869905981914653310191797813267851933181768911518909495737066734523387176700962019881368376941648189176067671942032592637152604193718888418025125899694121629315756208673939295656874549078589105988478208539086101789444396121975824063332645303935121249287379746755937566730 _ _ midreplayChain439 rw440 (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99391991 : IsPrimeNat 99391991 :=
  primeNatOfCompact 99391991 17 27 [2,5,29,37,59,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime157 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw441 : intervalExcluded (runQ 99391991 1075 1) 201171629390999372134956523286285085120137710873477655504500745649501340634691374063276044292097853648915135864064757906455486675179701487806249040437892825114728705400396652996398426140999592797495559179408539715998094307344797058788162411617510657813897860695858542121165967744362585706045406740623962767086233180333949637298749435 :=
  replay_one_prime 99391991 1075 1 3 2 1103 6 201171629390999372134956523286285085120137710873477655504500745649501340634691374063276044292097853648915135864064757906455486675179701487806249040437892825114728705400396652996398426140999592797495559179408539715998094307344797058788162411617510657813897860695858542121165967744362585706045406740623962767086233180333949637298749435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99391991.2 (lucasChecks_of_half (99391991) (runP 99391991 1075) 3 1103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99391991 1075) (runQ 99391991 1075 1) 2 1103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain441 : intervalExcluded (runQ 116063459 497 3) 201171629390999372134956523286285085120137710873477655504500745649501340634691374063276044292097853648915135864064757906455486675179701487806249040437892825114728705400396652996398426140999592797495559179408539715998094307344797058788162411617510657813897860695858542121165967744362585706045406740623962767086233180333949637298749435 :=
  intervalExcluded_join _ 81114845440755988187657771360851130539804946950117707375851027030367428932018462497699975169012407353409003009344156166943547912632841964478408257363089330568175627040769936771745156159862306505446808920088829220232775227831657649343419792400420238557483497621775960215673327356247326104642973941366566027996860989329657509330288635 _ _ midreplayChain440 rw441 (by decide +kernel)
private theorem smallPrime1889 : IsPrimeNat 1889 :=
  primeNatOfCompact 1889 3 11 [2,2,2,2,2,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121999177 : IsPrimeNat 121999177 :=
  primeNatOfCompact 121999177 10 27 [2,2,2,3,3,3,13,23,1889]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime1889 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw442 : intervalExcluded (runQ 121999177 1076 1) 493858166528748470447310563920751235822044189722051651011571158990576897042519357212973494563590858113187279209631374409067071842969518713394883464814838939652629207058018329446991195765406013018284056328897510305907469728913073014186352933802715332305279168156625204282346700253157859484462959334145462969207712843398708874035855355 :=
  replay_one_prime 121999177 1076 1 3 2 1104 6 493858166528748470447310563920751235822044189722051651011571158990576897042519357212973494563590858113187279209631374409067071842969518713394883464814838939652629207058018329446991195765406013018284056328897510305907469728913073014186352933802715332305279168156625204282346700253157859484462959334145462969207712843398708874035855355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121999177.2 (lucasChecks_of_half (121999177) (runP 121999177 1076) 3 1104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121999177 1076) (runQ 121999177 1076 1) 2 1104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain442 : intervalExcluded (runQ 116063459 497 3) 493858166528748470447310563920751235822044189722051651011571158990576897042519357212973494563590858113187279209631374409067071842969518713394883464814838939652629207058018329446991195765406013018284056328897510305907469728913073014186352933802715332305279168156625204282346700253157859484462959334145462969207712843398708874035855355 :=
  intervalExcluded_join _ 201171629390999372134956523286285085120137710873477655504500745649501340634691374063276044292097853648915135864064757906455486675179701487806249040437892825114728705400396652996398426140999592797495559179408539715998094307344797058788162411617510657813897860695858542121165967744362585706045406740623962767086233180333949637298749435 _ _ midreplayChain441 rw442 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6053 : IsPrimeNat 6053 :=
  primeNatOfCompact 6053 2 13 [2,2,17,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12107 : IsPrimeNat 12107 :=
  primeNatOfCompact 12107 2 14 [2,6053]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime6053 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1041203 : IsPrimeNat 1041203 :=
  primeNatOfCompact 1041203 2 20 [2,43,12107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime12107 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12494437 : IsPrimeNat 12494437 :=
  primeNatOfCompact 12494437 2 24 [2,2,3,1041203]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1041203 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74966623 : IsPrimeNat 74966623 :=
  primeNatOfCompact 74966623 5 27 [2,3,12494437]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime12494437 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw443 : intervalExcluded (runQ 74966623 1078 1) 1213873073443172661594271981338508858060748454400918488422656284434431514012471202896305265270478517618780398458070687289845535812616542810891889175144445297189452506693791851751340501494182670424892881292772119626399773370646214914252478019038837178163901361693655577421892629101014011314476622407615551359762212737659010497967554555 :=
  replay_one_prime 74966623 1078 1 3 2 1106 6 1213873073443172661594271981338508858060748454400918488422656284434431514012471202896305265270478517618780398458070687289845535812616542810891889175144445297189452506693791851751340501494182670424892881292772119626399773370646214914252478019038837178163901361693655577421892629101014011314476622407615551359762212737659010497967554555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74966623.2 (lucasChecks_of_half (74966623) (runP 74966623 1078) 3 1106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74966623 1078) (runQ 74966623 1078 1) 2 1106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain443 : intervalExcluded (runQ 116063459 497 3) 1213873073443172661594271981338508858060748454400918488422656284434431514012471202896305265270478517618780398458070687289845535812616542810891889175144445297189452506693791851751340501494182670424892881292772119626399773370646214914252478019038837178163901361693655577421892629101014011314476622407615551359762212737659010497967554555 :=
  intervalExcluded_join _ 493858166528748470447310563920751235822044189722051651011571158990576897042519357212973494563590858113187279209631374409067071842969518713394883464814838939652629207058018329446991195765406013018284056328897510305907469728913073014186352933802715332305279168156625204282346700253157859484462959334145462969207712843398708874035855355 _ _ midreplayChain442 rw443 (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime30431 : IsPrimeNat 30431 :=
  primeNatOfCompact 30431 11 15 [2,5,17,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime179 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90075761 : IsPrimeNat 90075761 :=
  primeNatOfCompact 90075761 6 27 [2,2,2,2,5,37,30431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime30431 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw444 : intervalExcluded (runQ 90075761 1079 1) 2917045919163323329837053536746452724569516790418491491703993508200679473772094738520370615001431325208914700159134652481968254346315919682821140447497500189309877162635454314704856811869734111179969241136261732769555199961147852963067089301880271367651334591488595531592009863551265552959857671061843695004513304311134002370932899835 :=
  replay_one_prime 90075761 1079 1 3 2 1107 6 2917045919163323329837053536746452724569516790418491491703993508200679473772094738520370615001431325208914700159134652481968254346315919682821140447497500189309877162635454314704856811869734111179969241136261732769555199961147852963067089301880271367651334591488595531592009863551265552959857671061843695004513304311134002370932899835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90075761.2 (lucasChecks_of_half (90075761) (runP 90075761 1079) 3 1107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90075761 1079) (runQ 90075761 1079 1) 2 1107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain444 : intervalExcluded (runQ 116063459 497 3) 2917045919163323329837053536746452724569516790418491491703993508200679473772094738520370615001431325208914700159134652481968254346315919682821140447497500189309877162635454314704856811869734111179969241136261732769555199961147852963067089301880271367651334591488595531592009863551265552959857671061843695004513304311134002370932899835 :=
  intervalExcluded_join _ 1213873073443172661594271981338508858060748454400918488422656284434431514012471202896305265270478517618780398458070687289845535812616542810891889175144445297189452506693791851751340501494182670424892881292772119626399773370646214914252478019038837178163901361693655577421892629101014011314476622407615551359762212737659010497967554555 _ _ midreplayChain443 rw444 (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53591 : IsPrimeNat 53591 :=
  primeNatOfCompact 53591 13 16 [2,5,23,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime233 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107183 : IsPrimeNat 107183 :=
  primeNatOfCompact 107183 5 17 [2,53591]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53591 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110612857 : IsPrimeNat 110612857 :=
  primeNatOfCompact 110612857 5 27 [2,2,2,3,43,107183]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime107183 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw445 : intervalExcluded (runQ 110612857 1080 1) 7164253280498984474369965881531206169439264516403243476956481561150065352990755546376258679050302510808744138257133093968146427240257704860231603591913189527149404183843892281797792943138671942343557639978280873173217449407035329197180276508685001016227029134452306978940227202289984511561876525462088625415795143476277683895308124155 :=
  replay_one_prime 110612857 1080 1 3 2 1108 6 7164253280498984474369965881531206169439264516403243476956481561150065352990755546376258679050302510808744138257133093968146427240257704860231603591913189527149404183843892281797792943138671942343557639978280873173217449407035329197180276508685001016227029134452306978940227202289984511561876525462088625415795143476277683895308124155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110612857.2 (lucasChecks_of_half (110612857) (runP 110612857 1080) 3 1108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110612857 1080) (runQ 110612857 1080 1) 2 1108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain445 : intervalExcluded (runQ 116063459 497 3) 7164253280498984474369965881531206169439264516403243476956481561150065352990755546376258679050302510808744138257133093968146427240257704860231603591913189527149404183843892281797792943138671942343557639978280873173217449407035329197180276508685001016227029134452306978940227202289984511561876525462088625415795143476277683895308124155 :=
  intervalExcluded_join _ 2917045919163323329837053536746452724569516790418491491703993508200679473772094738520370615001431325208914700159134652481968254346315919682821140447497500189309877162635454314704856811869734111179969241136261732769555199961147852963067089301880271367651334591488595531592009863551265552959857671061843695004513304311134002370932899835 _ _ midreplayChain444 rw445 (by decide +kernel)
private theorem smallPrime409 : IsPrimeNat 409 :=
  primeNatOfCompact 409 21 9 [2,2,2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67210153 : IsPrimeNat 67210153 :=
  primeNatOfCompact 67210153 7 27 [2,2,2,3,41,167,409]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime167 (PrimeFactors.cons smallPrime409 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw446 : intervalExcluded (runQ 67210153 1082 1) 17412462607781251427834649836501094657470311696403719281294654565032155288584859094907816778895738185218011221611067096367016304486958079496491432016726049516566021219576242511307660329962201101512735994053898243056701456573591757122695187331831587971939793973931877494405209988226660102982567035346184836858712733898468059823797698555 :=
  replay_one_prime 67210153 1082 1 3 2 1110 6 17412462607781251427834649836501094657470311696403719281294654565032155288584859094907816778895738185218011221611067096367016304486958079496491432016726049516566021219576242511307660329962201101512735994053898243056701456573591757122695187331831587971939793973931877494405209988226660102982567035346184836858712733898468059823797698555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67210153.2 (lucasChecks_of_half (67210153) (runP 67210153 1082) 3 1110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67210153 1082) (runQ 67210153 1082 1) 2 1110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain446 : intervalExcluded (runQ 116063459 497 3) 17412462607781251427834649836501094657470311696403719281294654565032155288584859094907816778895738185218011221611067096367016304486958079496491432016726049516566021219576242511307660329962201101512735994053898243056701456573591757122695187331831587971939793973931877494405209988226660102982567035346184836858712733898468059823797698555 :=
  intervalExcluded_join _ 7164253280498984474369965881531206169439264516403243476956481561150065352990755546376258679050302510808744138257133093968146427240257704860231603591913189527149404183843892281797792943138671942343557639978280873173217449407035329197180276508685001016227029134452306978940227202289984511561876525462088625415795143476277683895308124155 _ _ midreplayChain445 rw446 (by decide +kernel)
private theorem smallPrime44201 : IsPrimeNat 44201 :=
  primeNatOfCompact 44201 6 16 [2,2,2,5,5,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83893499 : IsPrimeNat 83893499 :=
  primeNatOfCompact 83893499 2 27 [2,13,73,44201]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime44201 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw447 : intervalExcluded (runQ 83893499 1081 3) 43469397082712601736817792044718444492914364793424402028115419450298545062700231850202448788726097158143622711354840565174704660275369798824318238210342262377887519006793461147042670490097637127758290197745115033437853967996625852126272397437566493672238571866136355637964579242724929405320886104730281517580285225138481570734103592970 :=
  replay_one_prime 83893499 1081 3 3 3 1111 24 43469397082712601736817792044718444492914364793424402028115419450298545062700231850202448788726097158143622711354840565174704660275369798824318238210342262377887519006793461147042670490097637127758290197745115033437853967996625852126272397437566493672238571866136355637964579242724929405320886104730281517580285225138481570734103592970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83893499.2 (lucasChecks_of_half (83893499) (runP 83893499 1081) 3 1111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83893499 1081) (runQ 83893499 1081 3) 3 1111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain447 : intervalExcluded (runQ 116063459 497 3) 43469397082712601736817792044718444492914364793424402028115419450298545062700231850202448788726097158143622711354840565174704660275369798824318238210342262377887519006793461147042670490097637127758290197745115033437853967996625852126272397437566493672238571866136355637964579242724929405320886104730281517580285225138481570734103592970 :=
  intervalExcluded_join _ 17412462607781251427834649836501094657470311696403719281294654565032155288584859094907816778895738185218011221611067096367016304486958079496491432016726049516566021219576242511307660329962201101512735994053898243056701456573591757122695187331831587971939793973931877494405209988226660102982567035346184836858712733898468059823797698555 _ _ midreplayChain446 rw447 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3539 : IsPrimeNat 3539 :=
  primeNatOfCompact 3539 2 12 [2,29,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7079 : IsPrimeNat 7079 :=
  primeNatOfCompact 7079 7 13 [2,3539]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3539 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime307 : IsPrimeNat 307 :=
  primeNatOfCompact 307 5 9 [2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1229 : IsPrimeNat 1229 :=
  primeNatOfCompact 1229 2 11 [2,2,307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime307 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2459 : IsPrimeNat 2459 :=
  primeNatOfCompact 2459 2 12 [2,1229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1229 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104443567 : IsPrimeNat 104443567 :=
  primeNatOfCompact 104443567 3 27 [2,3,2459,7079]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2459 (PrimeFactors.cons smallPrime7079 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw448 : intervalExcluded (runQ 104443567 1084 1) 108234820117775708967476620094594406022604504422075963064990499325588011563533686112249375213909792299522113251614668052959434506139333252348533064328234591183197029601776564700753463797985953593250665157585933349080451185917789600371357108421979262035822950254706326915976678378007583803720050450602046640354294861175383427772695183355 :=
  replay_one_prime 104443567 1084 1 3 2 1112 6 108234820117775708967476620094594406022604504422075963064990499325588011563533686112249375213909792299522113251614668052959434506139333252348533064328234591183197029601776564700753463797985953593250665157585933349080451185917789600371357108421979262035822950254706326915976678378007583803720050450602046640354294861175383427772695183355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104443567.2 (lucasChecks_of_half (104443567) (runP 104443567 1084) 3 1112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104443567 1084) (runQ 104443567 1084 1) 2 1112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain448 : intervalExcluded (runQ 116063459 497 3) 108234820117775708967476620094594406022604504422075963064990499325588011563533686112249375213909792299522113251614668052959434506139333252348533064328234591183197029601776564700753463797985953593250665157585933349080451185917789600371357108421979262035822950254706326915976678378007583803720050450602046640354294861175383427772695183355 :=
  intervalExcluded_join _ 43469397082712601736817792044718444492914364793424402028115419450298545062700231850202448788726097158143622711354840565174704660275369798824318238210342262377887519006793461147042670490097637127758290197745115033437853967996625852126272397437566493672238571866136355637964579242724929405320886104730281517580285225138481570734103592970 _ _ midreplayChain447 rw448 (by decide +kernel)
private theorem smallPrime1571 : IsPrimeNat 1571 :=
  primeNatOfCompact 1571 2 11 [2,5,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime157 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1614989 : IsPrimeNat 1614989 :=
  primeNatOfCompact 1614989 2 21 [2,2,257,1571]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime257 (PrimeFactors.cons smallPrime1571 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129199121 : IsPrimeNat 129199121 :=
  primeNatOfCompact 129199121 3 27 [2,2,2,2,5,1614989]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1614989 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw449 : intervalExcluded (runQ 129199121 1083 3) 267777978529012477594714797595385345459095783313735874670485706146307008111785149957441162660335645916628369312033683092212666134818450996211220123315864243944548661275816292213324647565993351693834383711261586281628632072743857831491347130747103222456142189868616485507103136432295261588958696676712283232049668020983553074287461007370 :=
  replay_one_prime 129199121 1083 3 3 3 1113 24 267777978529012477594714797595385345459095783313735874670485706146307008111785149957441162660335645916628369312033683092212666134818450996211220123315864243944548661275816292213324647565993351693834383711261586281628632072743857831491347130747103222456142189868616485507103136432295261588958696676712283232049668020983553074287461007370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129199121.2 (lucasChecks_of_half (129199121) (runP 129199121 1083) 3 1113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129199121 1083) (runQ 129199121 1083 3) 3 1113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain449 : intervalExcluded (runQ 116063459 497 3) 267777978529012477594714797595385345459095783313735874670485706146307008111785149957441162660335645916628369312033683092212666134818450996211220123315864243944548661275816292213324647565993351693834383711261586281628632072743857831491347130747103222456142189868616485507103136432295261588958696676712283232049668020983553074287461007370 :=
  intervalExcluded_join _ 108234820117775708967476620094594406022604504422075963064990499325588011563533686112249375213909792299522113251614668052959434506139333252348533064328234591183197029601776564700753463797985953593250665157585933349080451185917789600371357108421979262035822950254706326915976678378007583803720050450602046640354294861175383427772695183355 _ _ midreplayChain448 rw449 (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime557803 : IsPrimeNat 557803 :=
  primeNatOfCompact 557803 2 20 [2,3,3,7,19,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime233 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75861209 : IsPrimeNat 75861209 :=
  primeNatOfCompact 75861209 3 27 [2,2,2,17,557803]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime557803 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw450 : intervalExcluded (runQ 75861209 1085 3) 628919486063281440635202976521062403432595061354388928363545825841263440810338906996674850311983730757157126470214095283143956934526967504054074111537354822267076891450829805233739745763600448812851418520291971663867976874379044805453494265712731085943499445304764813311688769692043498937107096292386569754873653176648150890472810741770 :=
  replay_one_prime 75861209 1085 3 3 3 1115 24 628919486063281440635202976521062403432595061354388928363545825841263440810338906996674850311983730757157126470214095283143956934526967504054074111537354822267076891450829805233739745763600448812851418520291971663867976874379044805453494265712731085943499445304764813311688769692043498937107096292386569754873653176648150890472810741770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75861209.2 (lucasChecks_of_half (75861209) (runP 75861209 1085) 3 1115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75861209 1085) (runQ 75861209 1085 3) 3 1115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain450 : intervalExcluded (runQ 116063459 497 3) 628919486063281440635202976521062403432595061354388928363545825841263440810338906996674850311983730757157126470214095283143956934526967504054074111537354822267076891450829805233739745763600448812851418520291971663867976874379044805453494265712731085943499445304764813311688769692043498937107096292386569754873653176648150890472810741770 :=
  intervalExcluded_join _ 267777978529012477594714797595385345459095783313735874670485706146307008111785149957441162660335645916628369312033683092212666134818450996211220123315864243944548661275816292213324647565993351693834383711261586281628632072743857831491347130747103222456142189868616485507103136432295261588958696676712283232049668020983553074287461007370 _ _ midreplayChain449 rw450 (by decide +kernel)
private theorem smallPrime6007 : IsPrimeNat 6007 :=
  primeNatOfCompact 6007 3 13 [2,3,7,11,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime24029 : IsPrimeNat 24029 :=
  primeNatOfCompact 24029 2 15 [2,2,6007]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime6007 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93424753 : IsPrimeNat 93424753 :=
  primeNatOfCompact 93424753 10 27 [2,2,2,2,3,3,3,3,3,24029]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime24029 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw451 : intervalExcluded (runQ 93424753 1088 1) 1549056452352321750127341133894796069972376679524146025626851345946808049569471855700436298390895747153354951742715139405336638915175188175692754185187631917220316344175363358604006509156667100336610427628642273301493646485348639495725035301273099158219142213597852425651050072807383018466130509616935608286083117769346883592354885795835 :=
  replay_one_prime 93424753 1088 1 3 2 1116 6 1549056452352321750127341133894796069972376679524146025626851345946808049569471855700436298390895747153354951742715139405336638915175188175692754185187631917220316344175363358604006509156667100336610427628642273301493646485348639495725035301273099158219142213597852425651050072807383018466130509616935608286083117769346883592354885795835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93424753.2 (lucasChecks_of_half (93424753) (runP 93424753 1088) 3 1116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93424753 1088) (runQ 93424753 1088 1) 2 1116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain451 : intervalExcluded (runQ 116063459 497 3) 1549056452352321750127341133894796069972376679524146025626851345946808049569471855700436298390895747153354951742715139405336638915175188175692754185187631917220316344175363358604006509156667100336610427628642273301493646485348639495725035301273099158219142213597852425651050072807383018466130509616935608286083117769346883592354885795835 :=
  intervalExcluded_join _ 628919486063281440635202976521062403432595061354388928363545825841263440810338906996674850311983730757157126470214095283143956934526967504054074111537354822267076891450829805233739745763600448812851418520291971663867976874379044805453494265712731085943499445304764813311688769692043498937107096292386569754873653176648150890472810741770 _ _ midreplayChain450 rw451 (by decide +kernel)
private theorem smallPrime941 : IsPrimeNat 941 :=
  primeNatOfCompact 941 2 10 [2,2,5,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7529 : IsPrimeNat 7529 :=
  primeNatOfCompact 7529 3 13 [2,2,2,941]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime941 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116473631 : IsPrimeNat 116473631 :=
  primeNatOfCompact 116473631 14 27 [2,5,7,13,17,7529]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime7529 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw452 : intervalExcluded (runQ 116473631 1087 3) 3862450235848167680306441575293949565469288028278771896329839424026346987363924286441257467553317160247866324277117651790007710521564989696707060501176811367971005961872872623403429908326581608076530611504441123253905155726319005477640467278355165286459510089860648511807900438178097484902962943342540266395433499179739913907739148943370 :=
  replay_one_prime 116473631 1087 3 3 3 1117 24 3862450235848167680306441575293949565469288028278771896329839424026346987363924286441257467553317160247866324277117651790007710521564989696707060501176811367971005961872872623403429908326581608076530611504441123253905155726319005477640467278355165286459510089860648511807900438178097484902962943342540266395433499179739913907739148943370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116473631.2 (lucasChecks_of_half (116473631) (runP 116473631 1087) 3 1117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116473631 1087) (runQ 116473631 1087 3) 3 1117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain452 : intervalExcluded (runQ 116063459 497 3) 3862450235848167680306441575293949565469288028278771896329839424026346987363924286441257467553317160247866324277117651790007710521564989696707060501176811367971005961872872623403429908326581608076530611504441123253905155726319005477640467278355165286459510089860648511807900438178097484902962943342540266395433499179739913907739148943370 :=
  intervalExcluded_join _ 1549056452352321750127341133894796069972376679524146025626851345946808049569471855700436298390895747153354951742715139405336638915175188175692754185187631917220316344175363358604006509156667100336610427628642273301493646485348639495725035301273099158219142213597852425651050072807383018466130509616935608286083117769346883592354885795835 _ _ midreplayChain451 rw452 (by decide +kernel)
private theorem smallPrime7489 : IsPrimeNat 7489 :=
  primeNatOfCompact 7489 7 13 [2,2,2,2,2,2,3,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2339 : IsPrimeNat 2339 :=
  primeNatOfCompact 2339 2 12 [2,7,167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime167 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4679 : IsPrimeNat 4679 :=
  primeNatOfCompact 4679 11 13 [2,2339]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2339 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70082063 : IsPrimeNat 70082063 :=
  primeNatOfCompact 70082063 5 27 [2,4679,7489]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4679 (PrimeFactors.cons smallPrime7489 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw453 : intervalExcluded (runQ 70082063 1089 3) 9296129207582655195348031960489660255068076933670202952674061489316776369006603589772392401514194370173694107761348617393386942294538081894913196501559563071550855042661124119478492063201076536606323439401756697347949807442225246673432695479412854570699128734700462123495661345223281762620107477614305250930540781434897688390834187141130 :=
  replay_one_prime 70082063 1089 3 3 3 1119 24 9296129207582655195348031960489660255068076933670202952674061489316776369006603589772392401514194370173694107761348617393386942294538081894913196501559563071550855042661124119478492063201076536606323439401756697347949807442225246673432695479412854570699128734700462123495661345223281762620107477614305250930540781434897688390834187141130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70082063.2 (lucasChecks_of_half (70082063) (runP 70082063 1089) 3 1119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70082063 1089) (runQ 70082063 1089 3) 3 1119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain453 : intervalExcluded (runQ 116063459 497 3) 9296129207582655195348031960489660255068076933670202952674061489316776369006603589772392401514194370173694107761348617393386942294538081894913196501559563071550855042661124119478492063201076536606323439401756697347949807442225246673432695479412854570699128734700462123495661345223281762620107477614305250930540781434897688390834187141130 :=
  intervalExcluded_join _ 3862450235848167680306441575293949565469288028278771896329839424026346987363924286441257467553317160247866324277117651790007710521564989696707060501176811367971005961872872623403429908326581608076530611504441123253905155726319005477640467278355165286459510089860648511807900438178097484902962943342540266395433499179739913907739148943370 _ _ midreplayChain452 rw453 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1553 : IsPrimeNat 1553 :=
  primeNatOfCompact 1553 3 11 [2,2,2,2,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime158407 : IsPrimeNat 158407 :=
  primeNatOfCompact 158407 3 18 [2,3,17,1553]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime1553 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime633629 : IsPrimeNat 633629 :=
  primeNatOfCompact 633629 2 20 [2,2,158407]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime158407 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83639029 : IsPrimeNat 83639029 :=
  primeNatOfCompact 83639029 6 27 [2,2,3,11,633629]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime633629 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw454 : intervalExcluded (runQ 83639029 1090 3) 22188822277699008882792583039010182912959804954071434261134449094420894799111664816045076511792335417939803984257157557969587592613938809798250938893640697790781959140898292260650519450329099851881810263818953818766134125794918258358102008120131413551895211147432839066408624432968221121543019796757402181423562756824554932732329637969930 :=
  replay_one_prime 83639029 1090 3 3 3 1120 24 22188822277699008882792583039010182912959804954071434261134449094420894799111664816045076511792335417939803984257157557969587592613938809798250938893640697790781959140898292260650519450329099851881810263818953818766134125794918258358102008120131413551895211147432839066408624432968221121543019796757402181423562756824554932732329637969930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83639029.2 (lucasChecks_of_half (83639029) (runP 83639029 1090) 3 1120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83639029 1090) (runQ 83639029 1090 3) 3 1120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain454 : intervalExcluded (runQ 116063459 497 3) 22188822277699008882792583039010182912959804954071434261134449094420894799111664816045076511792335417939803984257157557969587592613938809798250938893640697790781959140898292260650519450329099851881810263818953818766134125794918258358102008120131413551895211147432839066408624432968221121543019796757402181423562756824554932732329637969930 :=
  intervalExcluded_join _ 9296129207582655195348031960489660255068076933670202952674061489316776369006603589772392401514194370173694107761348617393386942294538081894913196501559563071550855042661124119478492063201076536606323439401756697347949807442225246673432695479412854570699128734700462123495661345223281762620107477614305250930540781434897688390834187141130 _ _ midreplayChain453 rw454 (by decide +kernel)
private theorem smallPrime379 : IsPrimeNat 379 :=
  primeNatOfCompact 379 2 9 [2,3,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104373569 : IsPrimeNat 104373569 :=
  primeNatOfCompact 104373569 3 27 [2,2,2,2,2,2,13,331,379]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime331 (PrimeFactors.cons smallPrime379 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw455 : intervalExcluded (runQ 104373569 1093 1) 55379087986068194666864546658243940588273237763205421114668379061012934006128227203172172178465549484451426833215372409945367742115581775256037954480083479497934591668866185169346549365960869203736832081482337149342099489029471652237837114382690798130290821560497805424395736216629069236005304729810402099325250311675854227476222039818235 :=
  replay_one_prime 104373569 1093 1 3 2 1121 6 55379087986068194666864546658243940588273237763205421114668379061012934006128227203172172178465549484451426833215372409945367742115581775256037954480083479497934591668866185169346549365960869203736832081482337149342099489029471652237837114382690798130290821560497805424395736216629069236005304729810402099325250311675854227476222039818235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104373569.2 (lucasChecks_of_half (104373569) (runP 104373569 1093) 3 1121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104373569 1093) (runQ 104373569 1093 1) 2 1121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain455 : intervalExcluded (runQ 116063459 497 3) 55379087986068194666864546658243940588273237763205421114668379061012934006128227203172172178465549484451426833215372409945367742115581775256037954480083479497934591668866185169346549365960869203736832081482337149342099489029471652237837114382690798130290821560497805424395736216629069236005304729810402099325250311675854227476222039818235 :=
  intervalExcluded_join _ 22188822277699008882792583039010182912959804954071434261134449094420894799111664816045076511792335417939803984257157557969587592613938809798250938893640697790781959140898292260650519450329099851881810263818953818766134125794918258358102008120131413551895211147432839066408624432968221121543019796757402181423562756824554932732329637969930 _ _ midreplayChain454 rw455 (by decide +kernel)
private theorem smallPrime127702381 : IsPrimeNat 127702381 :=
  primeNatOfCompact 127702381 6 27 [2,2,3,5,13,101,1621]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime1621 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw456 : intervalExcluded (runQ 127702381 1092 3) 135514028334690812140956958418147883626457827478151033973952275819980745209133228071448953520637156627992086491722687810967382759302860859350376940995019101256390531943522510311254041110106014486230082909256086920161534157904419444788283091035029378137457120695407192561750015487378110740885527113235919462545789887131265676229375185387530 :=
  replay_one_prime 127702381 1092 3 3 3 1122 24 135514028334690812140956958418147883626457827478151033973952275819980745209133228071448953520637156627992086491722687810967382759302860859350376940995019101256390531943522510311254041110106014486230082909256086920161534157904419444788283091035029378137457120695407192561750015487378110740885527113235919462545789887131265676229375185387530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime127702381.2 (lucasChecks_of_half (127702381) (runP 127702381 1092) 3 1122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 127702381 1092) (runQ 127702381 1092 3) 3 1122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain456 : intervalExcluded (runQ 116063459 497 3) 135514028334690812140956958418147883626457827478151033973952275819980745209133228071448953520637156627992086491722687810967382759302860859350376940995019101256390531943522510311254041110106014486230082909256086920161534157904419444788283091035029378137457120695407192561750015487378110740885527113235919462545789887131265676229375185387530 :=
  intervalExcluded_join _ 55379087986068194666864546658243940588273237763205421114668379061012934006128227203172172178465549484451426833215372409945367742115581775256037954480083479497934591668866185169346549365960869203736832081482337149342099489029471652237837114382690798130290821560497805424395736216629069236005304729810402099325250311675854227476222039818235 _ _ midreplayChain455 rw456 (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94777 : IsPrimeNat 94777 :=
  primeNatOfCompact 94777 10 17 [2,2,2,3,11,359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime359 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78475357 : IsPrimeNat 78475357 :=
  primeNatOfCompact 78475357 5 27 [2,2,3,3,23,94777]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime94777 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw457 : intervalExcluded (runQ 78475357 1096 1) 333103006186641953602463579234229327216091065891475025544747941573163204009885132320888461267089694556175743680544702481787363929946993770111384799603761787117012188697964302927502721936194620980608884354113022387036210098831084059662201756004453196681585525606266266770737094091535418885463889239288912085250125140254535420258033608949755 :=
  replay_one_prime 78475357 1096 1 3 2 1124 6 333103006186641953602463579234229327216091065891475025544747941573163204009885132320888461267089694556175743680544702481787363929946993770111384799603761787117012188697964302927502721936194620980608884354113022387036210098831084059662201756004453196681585525606266266770737094091535418885463889239288912085250125140254535420258033608949755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78475357.2 (lucasChecks_of_half (78475357) (runP 78475357 1096) 3 1124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78475357 1096) (runQ 78475357 1096 1) 2 1124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain457 : intervalExcluded (runQ 116063459 497 3) 333103006186641953602463579234229327216091065891475025544747941573163204009885132320888461267089694556175743680544702481787363929946993770111384799603761787117012188697964302927502721936194620980608884354113022387036210098831084059662201756004453196681585525606266266770737094091535418885463889239288912085250125140254535420258033608949755 :=
  intervalExcluded_join _ 135514028334690812140956958418147883626457827478151033973952275819980745209133228071448953520637156627992086491722687810967382759302860859350376940995019101256390531943522510311254041110106014486230082909256086920161534157904419444788283091035029378137457120695407192561750015487378110740885527113235919462545789887131265676229375185387530 _ _ midreplayChain456 rw457 (by decide +kernel)
private theorem smallPrime1223 : IsPrimeNat 1223 :=
  primeNatOfCompact 1223 5 11 [2,13,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime997 : IsPrimeNat 997 :=
  primeNatOfCompact 997 7 10 [2,2,3,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97546481 : IsPrimeNat 97546481 :=
  primeNatOfCompact 97546481 3 27 [2,2,2,2,5,997,1223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime997 (PrimeFactors.cons smallPrime1223 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw458 : intervalExcluded (runQ 97546481 1095 3) 828107760351524155051262655229812987456105744208402050118109554632689968899393063535143451213847955233126256783900298543154736884667112984354784527790989385254677445853336853611150533352713306109258372818353236930915836794922371960289185559493664480315509632493335860134860866062582474117013432582827251521379423918809604766398891069276170 :=
  replay_one_prime 97546481 1095 3 3 3 1125 24 828107760351524155051262655229812987456105744208402050118109554632689968899393063535143451213847955233126256783900298543154736884667112984354784527790989385254677445853336853611150533352713306109258372818353236930915836794922371960289185559493664480315509632493335860134860866062582474117013432582827251521379423918809604766398891069276170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97546481.2 (lucasChecks_of_half (97546481) (runP 97546481 1095) 3 1125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97546481 1095) (runQ 97546481 1095 3) 3 1125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain458 : intervalExcluded (runQ 116063459 497 3) 828107760351524155051262655229812987456105744208402050118109554632689968899393063535143451213847955233126256783900298543154736884667112984354784527790989385254677445853336853611150533352713306109258372818353236930915836794922371960289185559493664480315509632493335860134860866062582474117013432582827251521379423918809604766398891069276170 :=
  intervalExcluded_join _ 333103006186641953602463579234229327216091065891475025544747941573163204009885132320888461267089694556175743680544702481787363929946993770111384799603761787117012188697964302927502721936194620980608884354113022387036210098831084059662201756004453196681585525606266266770737094091535418885463889239288912085250125140254535420258033608949755 _ _ midreplayChain457 rw458 (by decide +kernel)
private theorem smallPrime349 : IsPrimeNat 349 :=
  primeNatOfCompact 349 2 9 [2,2,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime213589 : IsPrimeNat 213589 :=
  primeNatOfCompact 213589 6 18 [2,2,3,3,17,349]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime349 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121745731 : IsPrimeNat 121745731 :=
  primeNatOfCompact 121745731 2 27 [2,3,5,19,213589]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime213589 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw459 : intervalExcluded (runQ 121745731 1096 3) 2067088091691777691516587142368663307313718969358841841429992416986139700109199715290918257889646611295229226105032961204507387368211885817590176434625126413756972469660436321267796660631273049936028475832786731617115845523418138734483099750880816951761629019614608689382293446794501896160956947008996086351719855344742984262165587107512330 :=
  replay_one_prime 121745731 1096 3 3 3 1126 24 2067088091691777691516587142368663307313718969358841841429992416986139700109199715290918257889646611295229226105032961204507387368211885817590176434625126413756972469660436321267796660631273049936028475832786731617115845523418138734483099750880816951761629019614608689382293446794501896160956947008996086351719855344742984262165587107512330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121745731.2 (lucasChecks_of_half (121745731) (runP 121745731 1096) 3 1126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121745731 1096) (runQ 121745731 1096 3) 3 1126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain459 : intervalExcluded (runQ 116063459 497 3) 2067088091691777691516587142368663307313718969358841841429992416986139700109199715290918257889646611295229226105032961204507387368211885817590176434625126413756972469660436321267796660631273049936028475832786731617115845523418138734483099750880816951761629019614608689382293446794501896160956947008996086351719855344742984262165587107512330 :=
  intervalExcluded_join _ 828107760351524155051262655229812987456105744208402050118109554632689968899393063535143451213847955233126256783900298543154736884667112984354784527790989385254677445853336853611150533352713306109258372818353236930915836794922371960289185559493664480315509632493335860134860866062582474117013432582827251521379423918809604766398891069276170 _ _ midreplayChain458 rw459 (by decide +kernel)
private theorem smallPrime541 : IsPrimeNat 541 :=
  primeNatOfCompact 541 2 10 [2,2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75232543 : IsPrimeNat 75232543 :=
  primeNatOfCompact 75232543 3 27 [2,3,7,7,11,43,541]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime541 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw460 : intervalExcluded (runQ 75232543 1100 1) 5109412624677233501467493013007497868487941539476394495198557261957174839829824415813373048658861900926041290032703151463616701730483101140784742751941635203731528717784608675553192966945137710793437498266434938772978491847797525789942166753475088147395843587097239299573536099580709768509607238285932816922754429596456450286595948245155835 :=
  replay_one_prime 75232543 1100 1 3 2 1128 6 5109412624677233501467493013007497868487941539476394495198557261957174839829824415813373048658861900926041290032703151463616701730483101140784742751941635203731528717784608675553192966945137710793437498266434938772978491847797525789942166753475088147395843587097239299573536099580709768509607238285932816922754429596456450286595948245155835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75232543.2 (lucasChecks_of_half (75232543) (runP 75232543 1100) 3 1128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75232543 1100) (runQ 75232543 1100 1) 2 1128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain460 : intervalExcluded (runQ 116063459 497 3) 5109412624677233501467493013007497868487941539476394495198557261957174839829824415813373048658861900926041290032703151463616701730483101140784742751941635203731528717784608675553192966945137710793437498266434938772978491847797525789942166753475088147395843587097239299573536099580709768509607238285932816922754429596456450286595948245155835 :=
  intervalExcluded_join _ 2067088091691777691516587142368663307313718969358841841429992416986139700109199715290918257889646611295229226105032961204507387368211885817590176434625126413756972469660436321267796660631273049936028475832786731617115845523418138734483099750880816951761629019614608689382293446794501896160956947008996086351719855344742984262165587107512330 _ _ midreplayChain459 rw460 (by decide +kernel)
private theorem smallPrime91436801 : IsPrimeNat 91436801 :=
  primeNatOfCompact 91436801 6 27 [2,2,2,2,2,2,2,2,5,5,7,13,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime157 PrimeFactors.nil))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw461 : intervalExcluded (runQ 91436801 1099 3) 12419847229928141307258917636195203294107872478662238697818999308548776992736415382733204820392251595734472332126366153871778044147903891880214856138665408711179529018282857308955537239600212232076618668464413238723886245248075281835077931712246326523639973682679753028805228747981509611923367355409225501797415757988659209619482533964021770 :=
  replay_one_prime 91436801 1099 3 3 3 1129 24 12419847229928141307258917636195203294107872478662238697818999308548776992736415382733204820392251595734472332126366153871778044147903891880214856138665408711179529018282857308955537239600212232076618668464413238723886245248075281835077931712246326523639973682679753028805228747981509611923367355409225501797415757988659209619482533964021770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91436801.2 (lucasChecks_of_half (91436801) (runP 91436801 1099) 3 1129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91436801 1099) (runQ 91436801 1099 3) 3 1129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain461 : intervalExcluded (runQ 116063459 497 3) 12419847229928141307258917636195203294107872478662238697818999308548776992736415382733204820392251595734472332126366153871778044147903891880214856138665408711179529018282857308955537239600212232076618668464413238723886245248075281835077931712246326523639973682679753028805228747981509611923367355409225501797415757988659209619482533964021770 :=
  intervalExcluded_join _ 5109412624677233501467493013007497868487941539476394495198557261957174839829824415813373048658861900926041290032703151463616701730483101140784742751941635203731528717784608675553192966945137710793437498266434938772978491847797525789942166753475088147395843587097239299573536099580709768509607238285932816922754429596456450286595948245155835 _ _ midreplayChain460 rw461 (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime704521 : IsPrimeNat 704521 :=
  primeNatOfCompact 704521 14 20 [2,2,2,3,3,5,19,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime103 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109905277 : IsPrimeNat 109905277 :=
  primeNatOfCompact 109905277 2 27 [2,2,3,13,704521]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime704521 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw462 : intervalExcluded (runQ 109905277 1102 1) 29856835216773059688941511712034174163862932882965796966670266928276762512676328661724591455970679907817186213922428697930987074331124209091109051014047881109060215995174973299694351752355743386629833210830560479569180122574053035099889559815670209390048506965321946443039441955001706693054587331177703321674803053661261690286612115661783035 :=
  replay_one_prime 109905277 1102 1 3 2 1130 6 29856835216773059688941511712034174163862932882965796966670266928276762512676328661724591455970679907817186213922428697930987074331124209091109051014047881109060215995174973299694351752355743386629833210830560479569180122574053035099889559815670209390048506965321946443039441955001706693054587331177703321674803053661261690286612115661783035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109905277.2 (lucasChecks_of_half (109905277) (runP 109905277 1102) 3 1130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109905277 1102) (runQ 109905277 1102 1) 2 1130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain462 : intervalExcluded (runQ 116063459 497 3) 29856835216773059688941511712034174163862932882965796966670266928276762512676328661724591455970679907817186213922428697930987074331124209091109051014047881109060215995174973299694351752355743386629833210830560479569180122574053035099889559815670209390048506965321946443039441955001706693054587331177703321674803053661261690286612115661783035 :=
  intervalExcluded_join _ 12419847229928141307258917636195203294107872478662238697818999308548776992736415382733204820392251595734472332126366153871778044147903891880214856138665408711179529018282857308955537239600212232076618668464413238723886245248075281835077931712246326523639973682679753028805228747981509611923367355409225501797415757988659209619482533964021770 _ _ midreplayChain461 rw462 (by decide +kernel)
private theorem smallPrime337 : IsPrimeNat 337 :=
  primeNatOfCompact 337 10 9 [2,2,2,2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3371 : IsPrimeNat 3371 :=
  primeNatOfCompact 3371 2 12 [2,5,337]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime337 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121357 : IsPrimeNat 121357 :=
  primeNatOfCompact 121357 5 17 [2,2,3,3,3371]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3371 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime64076497 : IsPrimeNat 64076497 :=
  primeNatOfCompact 64076497 15 26 [2,2,2,2,3,11,121357]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime121357 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw463 : intervalExcluded (runQ 64076497 1102 3) 69628009297389908178450128773766618129109150137952311077381897097404165163542319645452867536277840533579045853634193040455693477772393308847356686393665556631682156736993845750025095918798058588075123921275764623292223954508606227576096026030128206672762946092858882664626830368166616564276242567040565790419164417137738480523188358621429770 :=
  replay_one_prime 64076497 1102 3 3 3 1131 24 69628009297389908178450128773766618129109150137952311077381897097404165163542319645452867536277840533579045853634193040455693477772393308847356686393665556631682156736993845750025095918798058588075123921275764623292223954508606227576096026030128206672762946092858882664626830368166616564276242567040565790419164417137738480523188358621429770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime64076497.2 (lucasChecks_of_half (64076497) (runP 64076497 1102) 3 1131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 64076497 1102) (runQ 64076497 1102 3) 3 1131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain463 : intervalExcluded (runQ 116063459 497 3) 69628009297389908178450128773766618129109150137952311077381897097404165163542319645452867536277840533579045853634193040455693477772393308847356686393665556631682156736993845750025095918798058588075123921275764623292223954508606227576096026030128206672762946092858882664626830368166616564276242567040565790419164417137738480523188358621429770 :=
  intervalExcluded_join _ 29856835216773059688941511712034174163862932882965796966670266928276762512676328661724591455970679907817186213922428697930987074331124209091109051014047881109060215995174973299694351752355743386629833210830560479569180122574053035099889559815670209390048506965321946443039441955001706693054587331177703321674803053661261690286612115661783035 _ _ midreplayChain462 rw463 (by decide +kernel)
private theorem smallPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23027 : IsPrimeNat 23027 :=
  primeNatOfCompact 23027 2 15 [2,29,397]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime397 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime138163 : IsPrimeNat 138163 :=
  primeNatOfCompact 138163 2 18 [2,3,23027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23027 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime39514619 : IsPrimeNat 39514619 :=
  primeNatOfCompact 39514619 2 26 [2,11,13,138163]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime138163 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79029239 : IsPrimeNat 79029239 :=
  primeNatOfCompact 79029239 7 27 [2,39514619]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime39514619 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw464 : intervalExcluded (runQ 79029239 1105 1) 171752478536947771337212453310073395377624962342717210734437041400192649367366635722139739685202910824919344144509512134107757756033874898214194389785479170657947925486730236745241162648595361412874724357329321149435061462313889260082356984280374229751766163406737444819299364101576824097595286329482786693107148316871130776601720216868618235 :=
  replay_one_prime 79029239 1105 1 3 2 1133 6 171752478536947771337212453310073395377624962342717210734437041400192649367366635722139739685202910824919344144509512134107757756033874898214194389785479170657947925486730236745241162648595361412874724357329321149435061462313889260082356984280374229751766163406737444819299364101576824097595286329482786693107148316871130776601720216868618235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79029239.2 (lucasChecks_of_half (79029239) (runP 79029239 1105) 3 1133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79029239 1105) (runQ 79029239 1105 1) 2 1133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain464 : intervalExcluded (runQ 116063459 497 3) 171752478536947771337212453310073395377624962342717210734437041400192649367366635722139739685202910824919344144509512134107757756033874898214194389785479170657947925486730236745241162648595361412874724357329321149435061462313889260082356984280374229751766163406737444819299364101576824097595286329482786693107148316871130776601720216868618235 :=
  intervalExcluded_join _ 69628009297389908178450128773766618129109150137952311077381897097404165163542319645452867536277840533579045853634193040455693477772393308847356686393665556631682156736993845750025095918798058588075123921275764623292223954508606227576096026030128206672762946092858882664626830368166616564276242567040565790419164417137738480523188358621429770 _ _ midreplayChain463 rw464 (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime773 : IsPrimeNat 773 :=
  primeNatOfCompact 773 2 10 [2,2,193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime193 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime811651 : IsPrimeNat 811651 :=
  primeNatOfCompact 811651 2 20 [2,3,5,5,7,773]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime773 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97398121 : IsPrimeNat 97398121 :=
  primeNatOfCompact 97398121 23 27 [2,2,2,3,5,811651]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime811651 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw465 : intervalExcluded (runQ 97398121 1104 3) 423346318356717113355530358332347830955850575123883310071989882761694645355077986703829673591261457498729150010607566358795271126446651661042283074340302436841697581277621450786629615244772165677310985135433442758079328030702285419554701153585320166239847526488144112478191586786972244646144232945191597397323790444991144019146592427410718730 :=
  replay_one_prime 97398121 1104 3 3 3 1134 24 423346318356717113355530358332347830955850575123883310071989882761694645355077986703829673591261457498729150010607566358795271126446651661042283074340302436841697581277621450786629615244772165677310985135433442758079328030702285419554701153585320166239847526488144112478191586786972244646144232945191597397323790444991144019146592427410718730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97398121.2 (lucasChecks_of_half (97398121) (runP 97398121 1104) 3 1134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97398121 1104) (runQ 97398121 1104 3) 3 1134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain465 : intervalExcluded (runQ 116063459 497 3) 423346318356717113355530358332347830955850575123883310071989882761694645355077986703829673591261457498729150010607566358795271126446651661042283074340302436841697581277621450786629615244772165677310985135433442758079328030702285419554701153585320166239847526488144112478191586786972244646144232945191597397323790444991144019146592427410718730 :=
  intervalExcluded_join _ 171752478536947771337212453310073395377624962342717210734437041400192649367366635722139739685202910824919344144509512134107757756033874898214194389785479170657947925486730236745241162648595361412874724357329321149435061462313889260082356984280374229751766163406737444819299364101576824097595286329482786693107148316871130776601720216868618235 _ _ midreplayChain464 rw465 (by decide +kernel)
private theorem smallPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime662309 : IsPrimeNat 662309 :=
  primeNatOfCompact 662309 2 20 [2,2,23,23,313]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime313 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime120540239 : IsPrimeNat 120540239 :=
  primeNatOfCompact 120540239 7 27 [2,7,13,662309]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime662309 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw466 : intervalExcluded (runQ 120540239 1105 3) 1047869627679753043680703478153071330288801501082764190167257285665226592946723076534884098431070233857697397233063430127107723847191643706797665858187034697911279656266190495181053273626970285213010690946503876777082822404351164481280679955350477443606349493465889798522172643537771667197002625290585822514280078578212999672783232178281512970 :=
  replay_one_prime 120540239 1105 3 3 3 1135 24 1047869627679753043680703478153071330288801501082764190167257285665226592946723076534884098431070233857697397233063430127107723847191643706797665858187034697911279656266190495181053273626970285213010690946503876777082822404351164481280679955350477443606349493465889798522172643537771667197002625290585822514280078578212999672783232178281512970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120540239.2 (lucasChecks_of_half (120540239) (runP 120540239 1105) 3 1135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120540239 1105) (runQ 120540239 1105 3) 3 1135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain466 : intervalExcluded (runQ 116063459 497 3) 1047869627679753043680703478153071330288801501082764190167257285665226592946723076534884098431070233857697397233063430127107723847191643706797665858187034697911279656266190495181053273626970285213010690946503876777082822404351164481280679955350477443606349493465889798522172643537771667197002625290585822514280078578212999672783232178281512970 :=
  intervalExcluded_join _ 423346318356717113355530358332347830955850575123883310071989882761694645355077986703829673591261457498729150010607566358795271126446651661042283074340302436841697581277621450786629615244772165677310985135433442758079328030702285419554701153585320166239847526488144112478191586786972244646144232945191597397323790444991144019146592427410718730 _ _ midreplayChain465 rw466 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3259 : IsPrimeNat 3259 :=
  primeNatOfCompact 3259 3 12 [2,3,3,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime181 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1466551 : IsPrimeNat 1466551 :=
  primeNatOfCompact 1466551 3 21 [2,3,3,5,5,3259]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3259 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67461347 : IsPrimeNat 67461347 :=
  primeNatOfCompact 67461347 2 27 [2,23,1466551]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime1466551 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw467 : intervalExcluded (runQ 67461347 1107 3) 2345795798983429092223721061106947502513727329797818992280157393301334901796789634008519719926574382439884584457694062903428232453913433890060350560586107305024773083631075308006013252309379972921536455113610865434040691754703032136040511911174925260893198480616140950636886522171535500192446489661902396125704075836521074455029613198646968330 :=
  replay_one_prime 67461347 1107 3 3 3 1137 24 2345795798983429092223721061106947502513727329797818992280157393301334901796789634008519719926574382439884584457694062903428232453913433890060350560586107305024773083631075308006013252309379972921536455113610865434040691754703032136040511911174925260893198480616140950636886522171535500192446489661902396125704075836521074455029613198646968330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67461347.2 (lucasChecks_of_half (67461347) (runP 67461347 1107) 3 1137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67461347 1107) (runQ 67461347 1107 3) 3 1137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain467 : intervalExcluded (runQ 116063459 497 3) 2345795798983429092223721061106947502513727329797818992280157393301334901796789634008519719926574382439884584457694062903428232453913433890060350560586107305024773083631075308006013252309379972921536455113610865434040691754703032136040511911174925260893198480616140950636886522171535500192446489661902396125704075836521074455029613198646968330 :=
  intervalExcluded_join _ 1047869627679753043680703478153071330288801501082764190167257285665226592946723076534884098431070233857697397233063430127107723847191643706797665858187034697911279656266190495181053273626970285213010690946503876777082822404351164481280679955350477443606349493465889798522172643537771667197002625290585822514280078578212999672783232178281512970 _ _ midreplayChain466 rw467 (by decide +kernel)
private theorem smallPrime82470781 : IsPrimeNat 82470781 :=
  primeNatOfCompact 82470781 2 27 [2,2,3,3,5,7,29,37,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw468 : intervalExcluded (runQ 82470781 1108 3) 5735420954718926774284874644902619126721752416519957847564993062723317922891149635935576025668323876616634032821387062630363841028071597778951708386887800719282947627915970800911267473337127999907797962385510381298234078687774185218310546480917397450794773969883124492166054107750334385410262036514791694101755463291330999757993020169618718730 :=
  replay_one_prime 82470781 1108 3 3 3 1138 24 5735420954718926774284874644902619126721752416519957847564993062723317922891149635935576025668323876616634032821387062630363841028071597778951708386887800719282947627915970800911267473337127999907797962385510381298234078687774185218310546480917397450794773969883124492166054107750334385410262036514791694101755463291330999757993020169618718730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82470781.2 (lucasChecks_of_half (82470781) (runP 82470781 1108) 3 1138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82470781 1108) (runQ 82470781 1108 3) 3 1138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain468 : intervalExcluded (runQ 116063459 497 3) 5735420954718926774284874644902619126721752416519957847564993062723317922891149635935576025668323876616634032821387062630363841028071597778951708386887800719282947627915970800911267473337127999907797962385510381298234078687774185218310546480917397450794773969883124492166054107750334385410262036514791694101755463291330999757993020169618718730 :=
  intervalExcluded_join _ 2345795798983429092223721061106947502513727329797818992280157393301334901796789634008519719926574382439884584457694062903428232453913433890060350560586107305024773083631075308006013252309379972921536455113610865434040691754703032136040511911174925260893198480616140950636886522171535500192446489661902396125704075836521074455029613198646968330 _ _ midreplayChain467 rw468 (by decide +kernel)
private theorem smallPrime11969 : IsPrimeNat 11969 :=
  primeNatOfCompact 11969 3 14 [2,2,2,2,2,2,11,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102933401 : IsPrimeNat 102933401 :=
  primeNatOfCompact 102933401 6 27 [2,2,2,5,5,43,11969]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime11969 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw469 : intervalExcluded (runQ 102933401 1111 1) 14316983006039099640564856298826463169328297179879207052168071610417207903183111236130058164869419014951598777042041008292218210579156417371421414307270477611847524049669747076955428862769406890977237882328546316733293189340215269806275558938853975923400949428291253273933462714770759286916976128058098440475429228853970805049618688595187466235 :=
  replay_one_prime 102933401 1111 1 3 2 1139 6 14316983006039099640564856298826463169328297179879207052168071610417207903183111236130058164869419014951598777042041008292218210579156417371421414307270477611847524049669747076955428862769406890977237882328546316733293189340215269806275558938853975923400949428291253273933462714770759286916976128058098440475429228853970805049618688595187466235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102933401.2 (lucasChecks_of_half (102933401) (runP 102933401 1111) 3 1139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102933401 1111) (runQ 102933401 1111 1) 2 1139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain469 : intervalExcluded (runQ 116063459 497 3) 14316983006039099640564856298826463169328297179879207052168071610417207903183111236130058164869419014951598777042041008292218210579156417371421414307270477611847524049669747076955428862769406890977237882328546316733293189340215269806275558938853975923400949428291253273933462714770759286916976128058098440475429228853970805049618688595187466235 :=
  intervalExcluded_join _ 5735420954718926774284874644902619126721752416519957847564993062723317922891149635935576025668323876616634032821387062630363841028071597778951708386887800719282947627915970800911267473337127999907797962385510381298234078687774185218310546480917397450794773969883124492166054107750334385410262036514791694101755463291330999757993020169618718730 _ _ midreplayChain468 rw469 (by decide +kernel)
private theorem smallPrime401 : IsPrimeNat 401 :=
  primeNatOfCompact 401 3 9 [2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7219 : IsPrimeNat 7219 :=
  primeNatOfCompact 7219 2 13 [2,3,3,401]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime401 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128555953 : IsPrimeNat 128555953 :=
  primeNatOfCompact 128555953 15 27 [2,2,2,2,3,7,53,7219]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime7219 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw470 : intervalExcluded (runQ 128555953 1112 1) 35761635709018517896921963353832809903024570495374652732513660207330153010155306118092953313185858534362894113569104801775412327917895866886761759302580336933707699892199494520674965281231255967425887681889538087880499601563554967645494971258008692487910004156158936712775794863463651349928917592468529906694379555172325738607061915674282557435 :=
  replay_one_prime 128555953 1112 1 3 2 1140 6 35761635709018517896921963353832809903024570495374652732513660207330153010155306118092953313185858534362894113569104801775412327917895866886761759302580336933707699892199494520674965281231255967425887681889538087880499601563554967645494971258008692487910004156158936712775794863463651349928917592468529906694379555172325738607061915674282557435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128555953.2 (lucasChecks_of_half (128555953) (runP 128555953 1112) 3 1140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128555953 1112) (runQ 128555953 1112 1) 2 1140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain470 : intervalExcluded (runQ 116063459 497 3) 35761635709018517896921963353832809903024570495374652732513660207330153010155306118092953313185858534362894113569104801775412327917895866886761759302580336933707699892199494520674965281231255967425887681889538087880499601563554967645494971258008692487910004156158936712775794863463651349928917592468529906694379555172325738607061915674282557435 :=
  intervalExcluded_join _ 14316983006039099640564856298826463169328297179879207052168071610417207903183111236130058164869419014951598777042041008292218210579156417371421414307270477611847524049669747076955428862769406890977237882328546316733293189340215269806275558938853975923400949428291253273933462714770759286916976128058098440475429228853970805049618688595187466235 _ _ midreplayChain469 rw470 (by decide +kernel)
private theorem smallPrime83221 : IsPrimeNat 83221 :=
  primeNatOfCompact 83221 7 17 [2,2,3,5,19,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime832211 : IsPrimeNat 832211 :=
  primeNatOfCompact 832211 2 20 [2,5,83221]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime83221 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79892257 : IsPrimeNat 79892257 :=
  primeNatOfCompact 79892257 5 27 [2,2,2,2,2,3,832211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime832211 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw471 : intervalExcluded (runQ 79892257 1114 1) 88897564807606681569386024627237379938510791898717877884402089020169882545591687264777371328297682139790560077293351264204009221820628143032939450792259742073690434939764300499280842784906422129899271086564251832919396877918617593967369807789529397163834970595719294452395183492159805117913692134640145547139723412960055679304410355293686333435 :=
  replay_one_prime 79892257 1114 1 3 2 1142 6 88897564807606681569386024627237379938510791898717877884402089020169882545591687264777371328297682139790560077293351264204009221820628143032939450792259742073690434939764300499280842784906422129899271086564251832919396877918617593967369807789529397163834970595719294452395183492159805117913692134640145547139723412960055679304410355293686333435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79892257.2 (lucasChecks_of_half (79892257) (runP 79892257 1114) 3 1142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79892257 1114) (runQ 79892257 1114 1) 2 1142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain471 : intervalExcluded (runQ 116063459 497 3) 88897564807606681569386024627237379938510791898717877884402089020169882545591687264777371328297682139790560077293351264204009221820628143032939450792259742073690434939764300499280842784906422129899271086564251832919396877918617593967369807789529397163834970595719294452395183492159805117913692134640145547139723412960055679304410355293686333435 :=
  intervalExcluded_join _ 35761635709018517896921963353832809903024570495374652732513660207330153010155306118092953313185858534362894113569104801775412327917895866886761759302580336933707699892199494520674965281231255967425887681889538087880499601563554967645494971258008692487910004156158936712775794863463651349928917592468529906694379555172325738607061915674282557435 _ _ midreplayChain470 rw471 (by decide +kernel)
private theorem smallPrime4789 : IsPrimeNat 4789 :=
  primeNatOfCompact 4789 2 13 [2,2,3,3,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime739 : IsPrimeNat 739 :=
  primeNatOfCompact 739 3 10 [2,3,3,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99093989 : IsPrimeNat 99093989 :=
  primeNatOfCompact 99093989 2 27 [2,2,7,739,4789]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime739 (PrimeFactors.cons smallPrime4789 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw472 : intervalExcluded (runQ 99093989 1113 3) 220527361222796938125386580608561103187148889504844969023225464288528865046437595480805828826571914289163272045328410235003579472864107098108306755546391139411498091719356964875042404743634827103948132048892197874057921585745207692700658340195038935944185273775092652885082701734789275376127704374140214909854473966029178895881706468724713717770 :=
  replay_one_prime 99093989 1113 3 3 3 1143 24 220527361222796938125386580608561103187148889504844969023225464288528865046437595480805828826571914289163272045328410235003579472864107098108306755546391139411498091719356964875042404743634827103948132048892197874057921585745207692700658340195038935944185273775092652885082701734789275376127704374140214909854473966029178895881706468724713717770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99093989.2 (lucasChecks_of_half (99093989) (runP 99093989 1113) 3 1143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99093989 1113) (runQ 99093989 1113 3) 3 1143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain472 : intervalExcluded (runQ 116063459 497 3) 220527361222796938125386580608561103187148889504844969023225464288528865046437595480805828826571914289163272045328410235003579472864107098108306755546391139411498091719356964875042404743634827103948132048892197874057921585745207692700658340195038935944185273775092652885082701734789275376127704374140214909854473966029178895881706468724713717770 :=
  intervalExcluded_join _ 88897564807606681569386024627237379938510791898717877884402089020169882545591687264777371328297682139790560077293351264204009221820628143032939450792259742073690434939764300499280842784906422129899271086564251832919396877918617593967369807789529397163834970595719294452395183492159805117913692134640145547139723412960055679304410355293686333435 _ _ midreplayChain471 rw472 (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1699 : IsPrimeNat 1699 :=
  primeNatOfCompact 1699 3 11 [2,3,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime283 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37379 : IsPrimeNat 37379 :=
  primeNatOfCompact 37379 2 16 [2,11,1699]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1699 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74759 : IsPrimeNat 74759 :=
  primeNatOfCompact 74759 11 17 [2,37379]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37379 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10316743 : IsPrimeNat 10316743 :=
  primeNatOfCompact 10316743 3 24 [2,3,23,74759]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime74759 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123800917 : IsPrimeNat 123800917 :=
  primeNatOfCompact 123800917 2 27 [2,2,3,10316743]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime10316743 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw473 : intervalExcluded (runQ 123800917 1114 3) 551022111804834140741172901190490628550651142648652141915730262441461026939146064728483531078250103655506616893424741499620701252080044434017432513569275308915423802317747020999771038002055634446308000944233719987875777277052613972615346204699535894565600698772001643553494129610715400574501642286768164967444316194538080328307356450308027842570 :=
  replay_one_prime 123800917 1114 3 3 3 1144 24 551022111804834140741172901190490628550651142648652141915730262441461026939146064728483531078250103655506616893424741499620701252080044434017432513569275308915423802317747020999771038002055634446308000944233719987875777277052613972615346204699535894565600698772001643553494129610715400574501642286768164967444316194538080328307356450308027842570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123800917.2 (lucasChecks_of_half (123800917) (runP 123800917 1114) 3 1144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123800917 1114) (runQ 123800917 1114 3) 3 1144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain473 : intervalExcluded (runQ 116063459 497 3) 551022111804834140741172901190490628550651142648652141915730262441461026939146064728483531078250103655506616893424741499620701252080044434017432513569275308915423802317747020999771038002055634446308000944233719987875777277052613972615346204699535894565600698772001643553494129610715400574501642286768164967444316194538080328307356450308027842570 :=
  intervalExcluded_join _ 220527361222796938125386580608561103187148889504844969023225464288528865046437595480805828826571914289163272045328410235003579472864107098108306755546391139411498091719356964875042404743634827103948132048892197874057921585745207692700658340195038935944185273775092652885082701734789275376127704374140214909854473966029178895881706468724713717770 _ _ midreplayChain472 rw473 (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime227 : IsPrimeNat 227 :=
  primeNatOfCompact 227 2 8 [2,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76064977 : IsPrimeNat 76064977 :=
  primeNatOfCompact 76064977 10 27 [2,2,2,2,3,3,13,179,227]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime227 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw474 : intervalExcluded (runQ 76064977 1118 1) 1354222093877580483649958091411485822174348595514634007301278983282933093638475256631987985560587708241409124210159587538421679040175115408313624098396593113419979157942811484802365430326900980446819334197310224883139154047982688516495073745132517547694960680889826793798586459209315417211174751056334998635942499848147864875567973937494559293435 :=
  replay_one_prime 76064977 1118 1 3 2 1146 6 1354222093877580483649958091411485822174348595514634007301278983282933093638475256631987985560587708241409124210159587538421679040175115408313624098396593113419979157942811484802365430326900980446819334197310224883139154047982688516495073745132517547694960680889826793798586459209315417211174751056334998635942499848147864875567973937494559293435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76064977.2 (lucasChecks_of_half (76064977) (runP 76064977 1118) 3 1146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76064977 1118) (runQ 76064977 1118 1) 2 1146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain474 : intervalExcluded (runQ 116063459 497 3) 1354222093877580483649958091411485822174348595514634007301278983282933093638475256631987985560587708241409124210159587538421679040175115408313624098396593113419979157942811484802365430326900980446819334197310224883139154047982688516495073745132517547694960680889826793798586459209315417211174751056334998635942499848147864875567973937494559293435 :=
  intervalExcluded_join _ 551022111804834140741172901190490628550651142648652141915730262441461026939146064728483531078250103655506616893424741499620701252080044434017432513569275308915423802317747020999771038002055634446308000944233719987875777277052613972615346204699535894565600698772001643553494129610715400574501642286768164967444316194538080328307356450308027842570 _ _ midreplayChain473 rw474 (by decide +kernel)
private theorem smallPrime619 : IsPrimeNat 619 :=
  primeNatOfCompact 619 2 10 [2,3,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93740123 : IsPrimeNat 93740123 :=
  primeNatOfCompact 93740123 2 27 [2,7,29,373,619]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime373 (PrimeFactors.cons smallPrime619 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw475 : intervalExcluded (runQ 93740123 1117 3) 3337802774840829610183056005755656103948590289810224754144204630476838032789813059146501010602335835133107448301276357067219396361417088443069255001798284675296537509581987398778451379267271141511169834349229258288032478510414724069578979607468831449737610009578419069248522402430114715085546877599535005481907452800330490486393536193708026757130 :=
  replay_one_prime 93740123 1117 3 3 3 1147 24 3337802774840829610183056005755656103948590289810224754144204630476838032789813059146501010602335835133107448301276357067219396361417088443069255001798284675296537509581987398778451379267271141511169834349229258288032478510414724069578979607468831449737610009578419069248522402430114715085546877599535005481907452800330490486393536193708026757130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93740123.2 (lucasChecks_of_half (93740123) (runP 93740123 1117) 3 1147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93740123 1117) (runQ 93740123 1117 3) 3 1147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain475 : intervalExcluded (runQ 116063459 497 3) 3337802774840829610183056005755656103948590289810224754144204630476838032789813059146501010602335835133107448301276357067219396361417088443069255001798284675296537509581987398778451379267271141511169834349229258288032478510414724069578979607468831449737610009578419069248522402430114715085546877599535005481907452800330490486393536193708026757130 :=
  intervalExcluded_join _ 1354222093877580483649958091411485822174348595514634007301278983282933093638475256631987985560587708241409124210159587538421679040175115408313624098396593113419979157942811484802365430326900980446819334197310224883139154047982688516495073745132517547694960680889826793798586459209315417211174751056334998635942499848147864875567973937494559293435 _ _ midreplayChain474 rw475 (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime251 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10061 : IsPrimeNat 10061 :=
  primeNatOfCompact 10061 3 14 [2,2,5,503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime503 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime905491 : IsPrimeNat 905491 :=
  primeNatOfCompact 905491 2 20 [2,3,3,5,10061]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime10061 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114091867 : IsPrimeNat 114091867 :=
  primeNatOfCompact 114091867 2 27 [2,3,3,7,905491]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime905491 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw476 : intervalExcluded (runQ 114091867 1118 3) 8124933871899674764767848052903142674763521233752160062557807685427243388993568751750106553988782156629780020414494187526459836829680336266977044897930305809435960375339796212921697088648540743438763521890925961108603393445314655996090461442450766240383119320436345374092718181830786052377659201094742047805635074987134033878286603935269477416970 :=
  replay_one_prime 114091867 1118 3 3 3 1148 24 8124933871899674764767848052903142674763521233752160062557807685427243388993568751750106553988782156629780020414494187526459836829680336266977044897930305809435960375339796212921697088648540743438763521890925961108603393445314655996090461442450766240383119320436345374092718181830786052377659201094742047805635074987134033878286603935269477416970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114091867.2 (lucasChecks_of_half (114091867) (runP 114091867 1118) 3 1148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114091867 1118) (runQ 114091867 1118 3) 3 1148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain476 : intervalExcluded (runQ 116063459 497 3) 8124933871899674764767848052903142674763521233752160062557807685427243388993568751750106553988782156629780020414494187526459836829680336266977044897930305809435960375339796212921697088648540743438763521890925961108603393445314655996090461442450766240383119320436345374092718181830786052377659201094742047805635074987134033878286603935269477416970 :=
  intervalExcluded_join _ 3337802774840829610183056005755656103948590289810224754144204630476838032789813059146501010602335835133107448301276357067219396361417088443069255001798284675296537509581987398778451379267271141511169834349229258288032478510414724069578979607468831449737610009578419069248522402430114715085546877599535005481907452800330490486393536193708026757130 _ _ midreplayChain475 rw476 (by decide +kernel)
private theorem smallPrime719 : IsPrimeNat 719 :=
  primeNatOfCompact 719 11 10 [2,359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime359 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10067 : IsPrimeNat 10067 :=
  primeNatOfCompact 10067 2 14 [2,7,719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime719 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1570453 : IsPrimeNat 1570453 :=
  primeNatOfCompact 1570453 2 21 [2,2,3,13,10067]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime10067 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65959027 : IsPrimeNat 65959027 :=
  primeNatOfCompact 65959027 3 26 [2,3,7,1570453]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1570453 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw477 : intervalExcluded (runQ 65959027 1122 1) 18788814548186688507798409099689316717714131741647528193208447581417983219792460899006642618879154285949651060424146562748449986951812426777190634028376353417122830154684654343770181871280640622949135401106852831981908794973129238680679759258390224664133812714306184727824874635762344976263783550559533583204390008385905312363652382783945352151035 :=
  replay_one_prime 65959027 1122 1 3 2 1149 6 18788814548186688507798409099689316717714131741647528193208447581417983219792460899006642618879154285949651060424146562748449986951812426777190634028376353417122830154684654343770181871280640622949135401106852831981908794973129238680679759258390224664133812714306184727824874635762344976263783550559533583204390008385905312363652382783945352151035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime65959027.2 (lucasChecks_of_half (65959027) (runP 65959027 1122) 3 1149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 65959027 1122) (runQ 65959027 1122 1) 2 1149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain477 : intervalExcluded (runQ 116063459 497 3) 18788814548186688507798409099689316717714131741647528193208447581417983219792460899006642618879154285949651060424146562748449986951812426777190634028376353417122830154684654343770181871280640622949135401106852831981908794973129238680679759258390224664133812714306184727824874635762344976263783550559533583204390008385905312363652382783945352151035 :=
  intervalExcluded_join _ 8124933871899674764767848052903142674763521233752160062557807685427243388993568751750106553988782156629780020414494187526459836829680336266977044897930305809435960375339796212921697088648540743438763521890925961108603393445314655996090461442450766240383119320436345374092718181830786052377659201094742047805635074987134033878286603935269477416970 _ _ midreplayChain476 rw477 (by decide +kernel)
private theorem smallPrime13553 : IsPrimeNat 13553 :=
  primeNatOfCompact 13553 3 14 [2,2,2,2,7,11,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime599 : IsPrimeNat 599 :=
  primeNatOfCompact 599 7 10 [2,13,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81182471 : IsPrimeNat 81182471 :=
  primeNatOfCompact 81182471 26 27 [2,5,599,13553]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime599 (PrimeFactors.cons smallPrime13553 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw478 : intervalExcluded (runQ 81182471 1123 1) 46250603186810015932174912785831848715586501493009590628643663671190466821752482278194937387858101524864314771441444278129685611058692261615044809817472792264547051686211576935728503709733812181128448701204474951810286203056058125249372244871994425281001431109606669206545020083343926038433838523529959557833273645121493827666928774417443811491835 :=
  replay_one_prime 81182471 1123 1 3 2 1151 6 46250603186810015932174912785831848715586501493009590628643663671190466821752482278194937387858101524864314771441444278129685611058692261615044809817472792264547051686211576935728503709733812181128448701204474951810286203056058125249372244871994425281001431109606669206545020083343926038433838523529959557833273645121493827666928774417443811491835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81182471.2 (lucasChecks_of_half (81182471) (runP 81182471 1123) 3 1151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81182471 1123) (runQ 81182471 1123 1) 2 1151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain478 : intervalExcluded (runQ 116063459 497 3) 46250603186810015932174912785831848715586501493009590628643663671190466821752482278194937387858101524864314771441444278129685611058692261615044809817472792264547051686211576935728503709733812181128448701204474951810286203056058125249372244871994425281001431109606669206545020083343926038433838523529959557833273645121493827666928774417443811491835 :=
  intervalExcluded_join _ 18788814548186688507798409099689316717714131741647528193208447581417983219792460899006642618879154285949651060424146562748449986951812426777190634028376353417122830154684654343770181871280640622949135401106852831981908794973129238680679759258390224664133812714306184727824874635762344976263783550559533583204390008385905312363652382783945352151035 _ _ midreplayChain477 rw478 (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime46439 : IsPrimeNat 46439 :=
  primeNatOfCompact 46439 7 16 [2,7,31,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime107 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101422777 : IsPrimeNat 101422777 :=
  primeNatOfCompact 101422777 5 27 [2,2,2,3,7,13,46439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime46439 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw479 : intervalExcluded (runQ 101422777 1124 1) 115563484465293538238209657463416513936331555247577491677734621134805124150224517292601677453688117933726687188955151946007484320365525192289560873088599476441520993594247968687002280684361163685359472760522430869086022372458490496949893298558051630148537126545716987812508996243130180772658881837336248142856915899717671968628285467256193978204155 :=
  replay_one_prime 101422777 1124 1 3 2 1152 6 115563484465293538238209657463416513936331555247577491677734621134805124150224517292601677453688117933726687188955151946007484320365525192289560873088599476441520993594247968687002280684361163685359472760522430869086022372458490496949893298558051630148537126545716987812508996243130180772658881837336248142856915899717671968628285467256193978204155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101422777.2 (lucasChecks_of_half (101422777) (runP 101422777 1124) 3 1152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101422777 1124) (runQ 101422777 1124 1) 2 1152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain479 : intervalExcluded (runQ 116063459 497 3) 115563484465293538238209657463416513936331555247577491677734621134805124150224517292601677453688117933726687188955151946007484320365525192289560873088599476441520993594247968687002280684361163685359472760522430869086022372458490496949893298558051630148537126545716987812508996243130180772658881837336248142856915899717671968628285467256193978204155 :=
  intervalExcluded_join _ 46250603186810015932174912785831848715586501493009590628643663671190466821752482278194937387858101524864314771441444278129685611058692261615044809817472792264547051686211576935728503709733812181128448701204474951810286203056058125249372244871994425281001431109606669206545020083343926038433838523529959557833273645121493827666928774417443811491835 _ _ midreplayChain478 rw479 (by decide +kernel)
#print axioms midreplayChain479
end Erdos287
