module

public import CompactPrime
public import MidReplay672

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime547 : IsPrimeNat 547 :=
  primeNatOfCompact 547 2 10 [2,3,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85846181 : IsPrimeNat 85846181 :=
  primeNatOfCompact 85846181 12 27 [2,2,5,7,19,59,547]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime547 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw672 : intervalExcluded (runQ 85846181 1371 3) 88486095218261695702206111848950279033318242535764209492627766020580310640740361271540969826143376269270446414771515780212532453811631874116640431118274083249416706885719093895403366098936815002337412467551204015274630992098619810635469700504876319111504209400067837488684295340995958071968526744729975739331047748111897568369770685162612478481504528269258416644521535299371496440752432843148763635893442216493043165429770 :=
  replay_one_prime 85846181 1371 3 3 3 1401 24 88486095218261695702206111848950279033318242535764209492627766020580310640740361271540969826143376269270446414771515780212532453811631874116640431118274083249416706885719093895403366098936815002337412467551204015274630992098619810635469700504876319111504209400067837488684295340995958071968526744729975739331047748111897568369770685162612478481504528269258416644521535299371496440752432843148763635893442216493043165429770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85846181.2 (lucasChecks_of_half (85846181) (runP 85846181 1371) 3 1401 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85846181 1371) (runQ 85846181 1371 3) 3 1401 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain672 : intervalExcluded (runQ 116063459 497 3) 88486095218261695702206111848950279033318242535764209492627766020580310640740361271540969826143376269270446414771515780212532453811631874116640431118274083249416706885719093895403366098936815002337412467551204015274630992098619810635469700504876319111504209400067837488684295340995958071968526744729975739331047748111897568369770685162612478481504528269258416644521535299371496440752432843148763635893442216493043165429770 :=
  intervalExcluded_join _ 35659966007450654771196347904003603794950203250734446172945018538770280794220057810942005772759857513832997438703521587014121448872196662190964680318646358521322637178581401324704772163633660283162075727215869473354398058326866406676842673327986375640550042423962748105052742454953009891500377876914847289257893317128777517304814102923047055181472679117883337396448347890485393771060610904840983129177463870606047298191370 _ _ midreplayChain671 rw672 (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1021 : IsPrimeNat 1021 :=
  primeNatOfCompact 1021 10 10 [2,2,3,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime40841 : IsPrimeNat 40841 :=
  primeNatOfCompact 40841 3 16 [2,2,2,5,1021]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1021 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107085103 : IsPrimeNat 107085103 :=
  primeNatOfCompact 107085103 3 27 [2,3,19,23,40841]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime40841 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw673 : intervalExcluded (runQ 107085103 1370 5) 220756299468123367426802569460238681372713002427476454828703959817938614758778321962165695467628444428123867017026383242142930032199366954666590808046889945797224520605710774690278666799431812232095614243834675412053506097746453941375441461558874299470964159687891825600559193217295765148141676779253911347174929056063206973279951403010436282710752060238531735733136526906219218572393049575709563556992797542798224795893830 :=
  replay_one_prime 107085103 1370 5 3 3 1402 96 220756299468123367426802569460238681372713002427476454828703959817938614758778321962165695467628444428123867017026383242142930032199366954666590808046889945797224520605710774690278666799431812232095614243834675412053506097746453941375441461558874299470964159687891825600559193217295765148141676779253911347174929056063206973279951403010436282710752060238531735733136526906219218572393049575709563556992797542798224795893830
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime107085103.2 (lucasChecks_of_half (107085103) (runP 107085103 1370) 3 1402 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107085103 1370) (runQ 107085103 1370 5) 3 1402 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain673 : intervalExcluded (runQ 116063459 497 3) 220756299468123367426802569460238681372713002427476454828703959817938614758778321962165695467628444428123867017026383242142930032199366954666590808046889945797224520605710774690278666799431812232095614243834675412053506097746453941375441461558874299470964159687891825600559193217295765148141676779253911347174929056063206973279951403010436282710752060238531735733136526906219218572393049575709563556992797542798224795893830 :=
  intervalExcluded_join _ 88486095218261695702206111848950279033318242535764209492627766020580310640740361271540969826143376269270446414771515780212532453811631874116640431118274083249416706885719093895403366098936815002337412467551204015274630992098619810635469700504876319111504209400067837488684295340995958071968526744729975739331047748111897568369770685162612478481504528269258416644521535299371496440752432843148763635893442216493043165429770 _ _ midreplayChain672 rw673 (by decide +kernel)
private theorem smallPrime4481 : IsPrimeNat 4481 :=
  primeNatOfCompact 4481 3 13 [2,2,2,2,2,2,2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8963 : IsPrimeNat 8963 :=
  primeNatOfCompact 8963 2 14 [2,4481]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4481 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8012923 : IsPrimeNat 8012923 :=
  primeNatOfCompact 8012923 2 23 [2,3,149,8963]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime149 (PrimeFactors.cons smallPrime8963 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128206769 : IsPrimeNat 128206769 :=
  primeNatOfCompact 128206769 3 27 [2,2,2,2,8012923]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime8012923 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw674 : intervalExcluded (runQ 128206769 1371 5) 528597369723863746597698121117654904951924429778358864671635664313900655977492649860195849249780092243564704271491816807252633368085695376380654548089494025125927832453634589519470389452447436728741939040249546283634310402892754205616457514825399704986243030057778613366215443723039701741259953480372899383282750955230133659627556259753234006539940167088890471390913829545981424117812269072730761178652345868001819450409030 :=
  replay_one_prime 128206769 1371 5 3 3 1403 96 528597369723863746597698121117654904951924429778358864671635664313900655977492649860195849249780092243564704271491816807252633368085695376380654548089494025125927832453634589519470389452447436728741939040249546283634310402892754205616457514825399704986243030057778613366215443723039701741259953480372899383282750955230133659627556259753234006539940167088890471390913829545981424117812269072730761178652345868001819450409030
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128206769.2 (lucasChecks_of_half (128206769) (runP 128206769 1371) 3 1403 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128206769 1371) (runQ 128206769 1371 5) 3 1403 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain674 : intervalExcluded (runQ 116063459 497 3) 528597369723863746597698121117654904951924429778358864671635664313900655977492649860195849249780092243564704271491816807252633368085695376380654548089494025125927832453634589519470389452447436728741939040249546283634310402892754205616457514825399704986243030057778613366215443723039701741259953480372899383282750955230133659627556259753234006539940167088890471390913829545981424117812269072730761178652345868001819450409030 :=
  intervalExcluded_join _ 220756299468123367426802569460238681372713002427476454828703959817938614758778321962165695467628444428123867017026383242142930032199366954666590808046889945797224520605710774690278666799431812232095614243834675412053506097746453941375441461558874299470964159687891825600559193217295765148141676779253911347174929056063206973279951403010436282710752060238531735733136526906219218572393049575709563556992797542798224795893830 _ _ midreplayChain673 rw674 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime587 : IsPrimeNat 587 :=
  primeNatOfCompact 587 2 10 [2,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime293 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime466079 : IsPrimeNat 466079 :=
  primeNatOfCompact 466079 11 19 [2,397,587]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime397 (PrimeFactors.cons smallPrime587 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79233431 : IsPrimeNat 79233431 :=
  primeNatOfCompact 79233431 7 27 [2,5,17,466079]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime466079 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw675 : intervalExcluded (runQ 79233431 1375 3) 1306719872826597703884112354111516617139610237710863531618939154938211100733609515600693048212418572187997942290571323392826218888287108980695882660326151941781715729025028840650505130793012083758967208470929289178035383218812268508246125412156663415250651642935137934111036183787264752555356897798441078491113878746961040237770205865051507340740671749497597089636022102398580233938206937966829091447620189830084783411036170 :=
  replay_one_prime 79233431 1375 3 3 3 1405 24 1306719872826597703884112354111516617139610237710863531618939154938211100733609515600693048212418572187997942290571323392826218888287108980695882660326151941781715729025028840650505130793012083758967208470929289178035383218812268508246125412156663415250651642935137934111036183787264752555356897798441078491113878746961040237770205865051507340740671749497597089636022102398580233938206937966829091447620189830084783411036170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79233431.2 (lucasChecks_of_half (79233431) (runP 79233431 1375) 3 1405 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79233431 1375) (runQ 79233431 1375 3) 3 1405 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain675 : intervalExcluded (runQ 116063459 497 3) 1306719872826597703884112354111516617139610237710863531618939154938211100733609515600693048212418572187997942290571323392826218888287108980695882660326151941781715729025028840650505130793012083758967208470929289178035383218812268508246125412156663415250651642935137934111036183787264752555356897798441078491113878746961040237770205865051507340740671749497597089636022102398580233938206937966829091447620189830084783411036170 :=
  intervalExcluded_join _ 528597369723863746597698121117654904951924429778358864671635664313900655977492649860195849249780092243564704271491816807252633368085695376380654548089494025125927832453634589519470389452447436728741939040249546283634310402892754205616457514825399704986243030057778613366215443723039701741259953480372899383282750955230133659627556259753234006539940167088890471390913829545981424117812269072730761178652345868001819450409030 _ _ midreplayChain674 rw675 (by decide +kernel)
private theorem smallPrime8233 : IsPrimeNat 8233 :=
  primeNatOfCompact 8233 10 14 [2,2,2,3,7,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16383671 : IsPrimeNat 16383671 :=
  primeNatOfCompact 16383671 13 24 [2,5,199,8233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime199 (PrimeFactors.cons smallPrime8233 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98302027 : IsPrimeNat 98302027 :=
  primeNatOfCompact 98302027 2 27 [2,3,16383671]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime16383671 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw676 : intervalExcluded (runQ 98302027 1378 1) 3242399340753949524294966287775771505060954090374547205421921222118810201618430543794985963540805704060096117735761917910315775053696952004320225286324233945823415060770069865317447957816018475055062452595897802276668848232282924283030488555044661773535511028707170044111993583532503141555109806162971674311127477709718019036721335385359031871286445094552324145612769561438832528109503039130100486292697055777431114680893435 :=
  replay_one_prime 98302027 1378 1 3 2 1406 6 3242399340753949524294966287775771505060954090374547205421921222118810201618430543794985963540805704060096117735761917910315775053696952004320225286324233945823415060770069865317447957816018475055062452595897802276668848232282924283030488555044661773535511028707170044111993583532503141555109806162971674311127477709718019036721335385359031871286445094552324145612769561438832528109503039130100486292697055777431114680893435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98302027.2 (lucasChecks_of_half (98302027) (runP 98302027 1378) 3 1406 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98302027 1378) (runQ 98302027 1378 1) 2 1406 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain676 : intervalExcluded (runQ 116063459 497 3) 3242399340753949524294966287775771505060954090374547205421921222118810201618430543794985963540805704060096117735761917910315775053696952004320225286324233945823415060770069865317447957816018475055062452595897802276668848232282924283030488555044661773535511028707170044111993583532503141555109806162971674311127477709718019036721335385359031871286445094552324145612769561438832528109503039130100486292697055777431114680893435 :=
  intervalExcluded_join _ 1306719872826597703884112354111516617139610237710863531618939154938211100733609515600693048212418572187997942290571323392826218888287108980695882660326151941781715729025028840650505130793012083758967208470929289178035383218812268508246125412156663415250651642935137934111036183787264752555356897798441078491113878746961040237770205865051507340740671749497597089636022102398580233938206937966829091447620189830084783411036170 _ _ midreplayChain675 rw676 (by decide +kernel)
private theorem smallPrime3067 : IsPrimeNat 3067 :=
  primeNatOfCompact 3067 2 12 [2,3,7,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4324471 : IsPrimeNat 4324471 :=
  primeNatOfCompact 4324471 6 23 [2,3,5,47,3067]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime3067 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121085189 : IsPrimeNat 121085189 :=
  primeNatOfCompact 121085189 2 27 [2,2,7,4324471]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime4324471 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw677 : intervalExcluded (runQ 121085189 1375 5) 7987760760796262739235602633177801762137012343668663702284290758793145002352713810851299183234249440011950227113851556472443252305639243474949774846802477076291498511191237087820533567834092053453465867583337340813024695383306669521340311720121900930682183209153807386829146060819690534729140932058232939298582631293543793797192011828374326543474894518950072912754601146938061584538576975409522592484143431112642030374748230 :=
  replay_one_prime 121085189 1375 5 3 3 1407 96 7987760760796262739235602633177801762137012343668663702284290758793145002352713810851299183234249440011950227113851556472443252305639243474949774846802477076291498511191237087820533567834092053453465867583337340813024695383306669521340311720121900930682183209153807386829146060819690534729140932058232939298582631293543793797192011828374326543474894518950072912754601146938061584538576975409522592484143431112642030374748230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121085189.2 (lucasChecks_of_half (121085189) (runP 121085189 1375) 3 1407 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121085189 1375) (runQ 121085189 1375 5) 3 1407 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain677 : intervalExcluded (runQ 116063459 497 3) 7987760760796262739235602633177801762137012343668663702284290758793145002352713810851299183234249440011950227113851556472443252305639243474949774846802477076291498511191237087820533567834092053453465867583337340813024695383306669521340311720121900930682183209153807386829146060819690534729140932058232939298582631293543793797192011828374326543474894518950072912754601146938061584538576975409522592484143431112642030374748230 :=
  intervalExcluded_join _ 3242399340753949524294966287775771505060954090374547205421921222118810201618430543794985963540805704060096117735761917910315775053696952004320225286324233945823415060770069865317447957816018475055062452595897802276668848232282924283030488555044661773535511028707170044111993583532503141555109806162971674311127477709718019036721335385359031871286445094552324145612769561438832528109503039130100486292697055777431114680893435 _ _ midreplayChain676 rw677 (by decide +kernel)
private theorem smallPrime631 : IsPrimeNat 631 :=
  primeNatOfCompact 631 3 10 [2,3,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17669 : IsPrimeNat 17669 :=
  primeNatOfCompact 17669 2 15 [2,2,7,631]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime631 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime35339 : IsPrimeNat 35339 :=
  primeNatOfCompact 35339 2 16 [2,17669]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17669 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74706647 : IsPrimeNat 74706647 :=
  primeNatOfCompact 74706647 5 27 [2,7,151,35339]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime35339 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw678 : intervalExcluded (runQ 74706647 1379 3) 19713024471630724031139009602539730089695701653258270726018046793898851814504856086380400416215046457083052210409130617611287976022544824095046873890069304303240623372247097821786167442950667388489708860960596123842605685499098359673912872516393715165194822636667170157494240326192071316905692643367815749619109575371036653615748602213675708825002836579441203423068358443412823930444015840260921911935497128571223203874078730 :=
  replay_one_prime 74706647 1379 3 3 3 1409 24 19713024471630724031139009602539730089695701653258270726018046793898851814504856086380400416215046457083052210409130617611287976022544824095046873890069304303240623372247097821786167442950667388489708860960596123842605685499098359673912872516393715165194822636667170157494240326192071316905692643367815749619109575371036653615748602213675708825002836579441203423068358443412823930444015840260921911935497128571223203874078730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74706647.2 (lucasChecks_of_half (74706647) (runP 74706647 1379) 3 1409 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74706647 1379) (runQ 74706647 1379 3) 3 1409 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain678 : intervalExcluded (runQ 116063459 497 3) 19713024471630724031139009602539730089695701653258270726018046793898851814504856086380400416215046457083052210409130617611287976022544824095046873890069304303240623372247097821786167442950667388489708860960596123842605685499098359673912872516393715165194822636667170157494240326192071316905692643367815749619109575371036653615748602213675708825002836579441203423068358443412823930444015840260921911935497128571223203874078730 :=
  intervalExcluded_join _ 7987760760796262739235602633177801762137012343668663702284290758793145002352713810851299183234249440011950227113851556472443252305639243474949774846802477076291498511191237087820533567834092053453465867583337340813024695383306669521340311720121900930682183209153807386829146060819690534729140932058232939298582631293543793797192011828374326543474894518950072912754601146938061584538576975409522592484143431112642030374748230 _ _ midreplayChain677 rw678 (by decide +kernel)
private theorem smallPrime13709 : IsPrimeNat 13709 :=
  primeNatOfCompact 13709 2 14 [2,2,23,149]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime149 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91713211 : IsPrimeNat 91713211 :=
  primeNatOfCompact 91713211 7 27 [2,3,5,223,13709]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime223 (PrimeFactors.cons smallPrime13709 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw679 : intervalExcluded (runQ 91713211 1380 3) 48401175676237540339633300849621919227597266184850315142383951870218962152629249356482024675443361207022459779175178151404502737934914793035402003786097290919409494448611236070255305972349823725628474266656588536004273515955774274557589566901914839198161647505990531563467772668762988739527278114953820279310368891756694364874789909331037367238340846077827836434254387707812716617804071662999203440729006792194721902724382730 :=
  replay_one_prime 91713211 1380 3 3 3 1410 24 48401175676237540339633300849621919227597266184850315142383951870218962152629249356482024675443361207022459779175178151404502737934914793035402003786097290919409494448611236070255305972349823725628474266656588536004273515955774274557589566901914839198161647505990531563467772668762988739527278114953820279310368891756694364874789909331037367238340846077827836434254387707812716617804071662999203440729006792194721902724382730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91713211.2 (lucasChecks_of_half (91713211) (runP 91713211 1380) 3 1410 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91713211 1380) (runQ 91713211 1380 3) 3 1410 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain679 : intervalExcluded (runQ 116063459 497 3) 48401175676237540339633300849621919227597266184850315142383951870218962152629249356482024675443361207022459779175178151404502737934914793035402003786097290919409494448611236070255305972349823725628474266656588536004273515955774274557589566901914839198161647505990531563467772668762988739527278114953820279310368891756694364874789909331037367238340846077827836434254387707812716617804071662999203440729006792194721902724382730 :=
  intervalExcluded_join _ 19713024471630724031139009602539730089695701653258270726018046793898851814504856086380400416215046457083052210409130617611287976022544824095046873890069304303240623372247097821786167442950667388489708860960596123842605685499098359673912872516393715165194822636667170157494240326192071316905692643367815749619109575371036653615748602213675708825002836579441203423068358443412823930444015840260921911935497128571223203874078730 _ _ midreplayChain678 rw679 (by decide +kernel)
private theorem smallPrime3943 : IsPrimeNat 3943 :=
  primeNatOfCompact 3943 3 12 [2,3,3,3,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime417959 : IsPrimeNat 417959 :=
  primeNatOfCompact 417959 11 19 [2,53,3943]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime3943 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113684849 : IsPrimeNat 113684849 :=
  primeNatOfCompact 113684849 3 27 [2,2,2,2,17,417959]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime417959 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw680 : intervalExcluded (runQ 113684849 1383 1) 119993189381964560408698819245590247504900724477687607395282083589661042600686419453245533981839378121278647186480112940119827048302067628492386521168033225169319162657094333603701387162540582848520929598795532359471677379524554844801238323609007350208298518177708556648890368743378691465548162824209255969165382544367727864417295230215474063117217128007656385142265022083899010121341114064651892523522212892330884328283176955 :=
  replay_one_prime 113684849 1383 1 3 2 1411 6 119993189381964560408698819245590247504900724477687607395282083589661042600686419453245533981839378121278647186480112940119827048302067628492386521168033225169319162657094333603701387162540582848520929598795532359471677379524554844801238323609007350208298518177708556648890368743378691465548162824209255969165382544367727864417295230215474063117217128007656385142265022083899010121341114064651892523522212892330884328283176955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113684849.2 (lucasChecks_of_half (113684849) (runP 113684849 1383) 3 1411 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113684849 1383) (runQ 113684849 1383 1) 2 1411 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain680 : intervalExcluded (runQ 116063459 497 3) 119993189381964560408698819245590247504900724477687607395282083589661042600686419453245533981839378121278647186480112940119827048302067628492386521168033225169319162657094333603701387162540582848520929598795532359471677379524554844801238323609007350208298518177708556648890368743378691465548162824209255969165382544367727864417295230215474063117217128007656385142265022083899010121341114064651892523522212892330884328283176955 :=
  intervalExcluded_join _ 48401175676237540339633300849621919227597266184850315142383951870218962152629249356482024675443361207022459779175178151404502737934914793035402003786097290919409494448611236070255305972349823725628474266656588536004273515955774274557589566901914839198161647505990531563467772668762988739527278114953820279310368891756694364874789909331037367238340846077827836434254387707812716617804071662999203440729006792194721902724382730 _ _ midreplayChain679 rw680 (by decide +kernel)
private theorem smallPrime967 : IsPrimeNat 967 :=
  primeNatOfCompact 967 5 10 [2,3,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime27077 : IsPrimeNat 27077 :=
  primeNatOfCompact 27077 2 15 [2,2,7,967]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime967 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime216617 : IsPrimeNat 216617 :=
  primeNatOfCompact 216617 3 18 [2,2,2,27077]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime27077 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69317441 : IsPrimeNat 69317441 :=
  primeNatOfCompact 69317441 3 27 [2,2,2,2,2,2,5,216617]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime216617 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw681 : intervalExcluded (runQ 69317441 1383 3) 292655385429105152973230981371171685035931329067055067014378653309673570678589455309092227770813898495776634964212380715748415845664103332398529961728159367013417806189900984994364140335272442916574097740312360722448381417165903558732755821268893063019508263380663517992784275091481947126317186179330491868675278752813925399885146049674307634684300785053958035353408694756303601513143251482905263674584890528502542213117378570 :=
  replay_one_prime 69317441 1383 3 3 3 1413 24 292655385429105152973230981371171685035931329067055067014378653309673570678589455309092227770813898495776634964212380715748415845664103332398529961728159367013417806189900984994364140335272442916574097740312360722448381417165903558732755821268893063019508263380663517992784275091481947126317186179330491868675278752813925399885146049674307634684300785053958035353408694756303601513143251482905263674584890528502542213117378570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69317441.2 (lucasChecks_of_half (69317441) (runP 69317441 1383) 3 1413 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69317441 1383) (runQ 69317441 1383 3) 3 1413 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain681 : intervalExcluded (runQ 116063459 497 3) 292655385429105152973230981371171685035931329067055067014378653309673570678589455309092227770813898495776634964212380715748415845664103332398529961728159367013417806189900984994364140335272442916574097740312360722448381417165903558732755821268893063019508263380663517992784275091481947126317186179330491868675278752813925399885146049674307634684300785053958035353408694756303601513143251482905263674584890528502542213117378570 :=
  intervalExcluded_join _ 119993189381964560408698819245590247504900724477687607395282083589661042600686419453245533981839378121278647186480112940119827048302067628492386521168033225169319162657094333603701387162540582848520929598795532359471677379524554844801238323609007350208298518177708556648890368743378691465548162824209255969165382544367727864417295230215474063117217128007656385142265022083899010121341114064651892523522212892330884328283176955 _ _ midreplayChain680 rw681 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime322271 : IsPrimeNat 322271 :=
  primeNatOfCompact 322271 11 19 [2,5,13,37,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime67 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81212293 : IsPrimeNat 81212293 :=
  primeNatOfCompact 81212293 6 27 [2,2,3,3,7,322271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime322271 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw682 : intervalExcluded (runQ 81212293 1384 3) 685749922865629687947420205999616651700739230234223238261388051112003103412482167980563609258053111715744709654462298367734321350492899454064549440627678822263165248922315306889384560910183163540806135122526676958924944416994060395897975358159715538823995819510752457167043094811363093863576970042253534704865237593817090970095524655445443411568479507370506097500782969391397229538252374042555516865737867702694717465307381770 :=
  replay_one_prime 81212293 1384 3 3 3 1414 24 685749922865629687947420205999616651700739230234223238261388051112003103412482167980563609258053111715744709654462298367734321350492899454064549440627678822263165248922315306889384560910183163540806135122526676958924944416994060395897975358159715538823995819510752457167043094811363093863576970042253534704865237593817090970095524655445443411568479507370506097500782969391397229538252374042555516865737867702694717465307381770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81212293.2 (lucasChecks_of_half (81212293) (runP 81212293 1384) 3 1414 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81212293 1384) (runQ 81212293 1384 3) 3 1414 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain682 : intervalExcluded (runQ 116063459 497 3) 685749922865629687947420205999616651700739230234223238261388051112003103412482167980563609258053111715744709654462298367734321350492899454064549440627678822263165248922315306889384560910183163540806135122526676958924944416994060395897975358159715538823995819510752457167043094811363093863576970042253534704865237593817090970095524655445443411568479507370506097500782969391397229538252374042555516865737867702694717465307381770 :=
  intervalExcluded_join _ 292655385429105152973230981371171685035931329067055067014378653309673570678589455309092227770813898495776634964212380715748415845664103332398529961728159367013417806189900984994364140335272442916574097740312360722448381417165903558732755821268893063019508263380663517992784275091481947126317186179330491868675278752813925399885146049674307634684300785053958035353408694756303601513143251482905263674584890528502542213117378570 _ _ midreplayChain681 rw682 (by decide +kernel)
private theorem smallPrime433 : IsPrimeNat 433 :=
  primeNatOfCompact 433 5 9 [2,2,2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12513701 : IsPrimeNat 12513701 :=
  primeNatOfCompact 12513701 3 24 [2,2,5,5,17,17,433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime433 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100109609 : IsPrimeNat 100109609 :=
  primeNatOfCompact 100109609 3 27 [2,2,2,12513701]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime12513701 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw683 : intervalExcluded (runQ 100109609 1387 1) 1690634609956360857812702059313140614109989219235789015366464227136023505441723103570208084691131110288845606842470161379022289797388090535079843276002701745518894982364324000737457188737550376036129351301958995848751253604722337825278040530071083749424352328257890705851192550559198915457614029253790798350490838454940061710452964698497136653037159293295018367549830424308589454868801591619189527236275016448815117480241397755 :=
  replay_one_prime 100109609 1387 1 3 2 1415 6 1690634609956360857812702059313140614109989219235789015366464227136023505441723103570208084691131110288845606842470161379022289797388090535079843276002701745518894982364324000737457188737550376036129351301958995848751253604722337825278040530071083749424352328257890705851192550559198915457614029253790798350490838454940061710452964698497136653037159293295018367549830424308589454868801591619189527236275016448815117480241397755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100109609.2 (lucasChecks_of_half (100109609) (runP 100109609 1387) 3 1415 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100109609 1387) (runQ 100109609 1387 1) 2 1415 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain683 : intervalExcluded (runQ 116063459 497 3) 1690634609956360857812702059313140614109989219235789015366464227136023505441723103570208084691131110288845606842470161379022289797388090535079843276002701745518894982364324000737457188737550376036129351301958995848751253604722337825278040530071083749424352328257890705851192550559198915457614029253790798350490838454940061710452964698497136653037159293295018367549830424308589454868801591619189527236275016448815117480241397755 :=
  intervalExcluded_join _ 685749922865629687947420205999616651700739230234223238261388051112003103412482167980563609258053111715744709654462298367734321350492899454064549440627678822263165248922315306889384560910183163540806135122526676958924944416994060395897975358159715538823995819510752457167043094811363093863576970042253534704865237593817090970095524655445443411568479507370506097500782969391397229538252374042555516865737867702694717465307381770 _ _ midreplayChain682 rw683 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125130517 : IsPrimeNat 125130517 :=
  primeNatOfCompact 125130517 2 27 [2,2,3,7,7,7,7,43,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw684 : intervalExcluded (runQ 125130517 1388 1) 4226367177239355346531558181369341876807858591624318988114849458727504380924614845325880424425212192072936177732489772294096005846371790709867769544583712494843162606138112967113604435156594325864268961579677176910262393851863306618762178569187074865426108281475029501966282755494953524332525063942262861249206673449900920616738874225464127672583145591575735389317249341290767922757171298705842566302714736652777051356145909755 :=
  replay_one_prime 125130517 1388 1 3 2 1416 6 4226367177239355346531558181369341876807858591624318988114849458727504380924614845325880424425212192072936177732489772294096005846371790709867769544583712494843162606138112967113604435156594325864268961579677176910262393851863306618762178569187074865426108281475029501966282755494953524332525063942262861249206673449900920616738874225464127672583145591575735389317249341290767922757171298705842566302714736652777051356145909755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125130517.2 (lucasChecks_of_half (125130517) (runP 125130517 1388) 3 1416 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125130517 1388) (runQ 125130517 1388 1) 2 1416 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain684 : intervalExcluded (runQ 116063459 497 3) 4226367177239355346531558181369341876807858591624318988114849458727504380924614845325880424425212192072936177732489772294096005846371790709867769544583712494843162606138112967113604435156594325864268961579677176910262393851863306618762178569187074865426108281475029501966282755494953524332525063942262861249206673449900920616738874225464127672583145591575735389317249341290767922757171298705842566302714736652777051356145909755 :=
  intervalExcluded_join _ 1690634609956360857812702059313140614109989219235789015366464227136023505441723103570208084691131110288845606842470161379022289797388090535079843276002701745518894982364324000737457188737550376036129351301958995848751253604722337825278040530071083749424352328257890705851192550559198915457614029253790798350490838454940061710452964698497136653037159293295018367549830424308589454868801591619189527236275016448815117480241397755 _ _ midreplayChain683 rw684 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime683 : IsPrimeNat 683 :=
  primeNatOfCompact 683 5 10 [2,11,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1367 : IsPrimeNat 1367 :=
  primeNatOfCompact 1367 5 11 [2,683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime683 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75548623 : IsPrimeNat 75548623 :=
  primeNatOfCompact 75548623 3 27 [2,3,61,151,1367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime1367 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw685 : intervalExcluded (runQ 75548623 1386 5) 10206821747018922261406369691474639498502810539044975986627794160209800402417329367215137529655706532209783606810251240579546371457678492103559437900336864658308589450128325849844513937164456555027541521273647914364414187601956085557427004169804356693606653568428391860889648673194227183200058629784928025876137761711659004462578307681858499203990390368228629915283962197076978725401563073294041866348439989772436898217470197830 :=
  replay_one_prime 75548623 1386 5 3 3 1418 96 10206821747018922261406369691474639498502810539044975986627794160209800402417329367215137529655706532209783606810251240579546371457678492103559437900336864658308589450128325849844513937164456555027541521273647914364414187601956085557427004169804356693606653568428391860889648673194227183200058629784928025876137761711659004462578307681858499203990390368228629915283962197076978725401563073294041866348439989772436898217470197830
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75548623.2 (lucasChecks_of_half (75548623) (runP 75548623 1386) 3 1418 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75548623 1386) (runQ 75548623 1386 5) 3 1418 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain685 : intervalExcluded (runQ 116063459 497 3) 10206821747018922261406369691474639498502810539044975986627794160209800402417329367215137529655706532209783606810251240579546371457678492103559437900336864658308589450128325849844513937164456555027541521273647914364414187601956085557427004169804356693606653568428391860889648673194227183200058629784928025876137761711659004462578307681858499203990390368228629915283962197076978725401563073294041866348439989772436898217470197830 :=
  intervalExcluded_join _ 4226367177239355346531558181369341876807858591624318988114849458727504380924614845325880424425212192072936177732489772294096005846371790709867769544583712494843162606138112967113604435156594325864268961579677176910262393851863306618762178569187074865426108281475029501966282755494953524332525063942262861249206673449900920616738874225464127672583145591575735389317249341290767922757171298705842566302714736652777051356145909755 _ _ midreplayChain684 rw685 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime389 : IsPrimeNat 389 :=
  primeNatOfCompact 389 2 9 [2,2,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime403783 : IsPrimeNat 403783 :=
  primeNatOfCompact 403783 5 19 [2,3,173,389]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime173 (PrimeFactors.cons smallPrime389 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91254959 : IsPrimeNat 91254959 :=
  primeNatOfCompact 91254959 11 27 [2,113,403783]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 (PrimeFactors.cons smallPrime403783 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw686 : intervalExcluded (runQ 91254959 1387 5) 24657579795849359774269493926695682513648317246637762883268008851740018269314502060341015598605755758456007396411225065976004363864294946370952128661783462832472786158373605834383011208844165410832691031168744616450788990518988305249282793969873563627928750826183465811188076669425029775581927921005781556581855648734966678988004864146825876327664521680208480452262152909175051765811585918365759901617541619008572756565593948230 :=
  replay_one_prime 91254959 1387 5 3 3 1419 96 24657579795849359774269493926695682513648317246637762883268008851740018269314502060341015598605755758456007396411225065976004363864294946370952128661783462832472786158373605834383011208844165410832691031168744616450788990518988305249282793969873563627928750826183465811188076669425029775581927921005781556581855648734966678988004864146825876327664521680208480452262152909175051765811585918365759901617541619008572756565593948230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91254959.2 (lucasChecks_of_half (91254959) (runP 91254959 1387) 3 1419 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91254959 1387) (runQ 91254959 1387 5) 3 1419 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain686 : intervalExcluded (runQ 116063459 497 3) 24657579795849359774269493926695682513648317246637762883268008851740018269314502060341015598605755758456007396411225065976004363864294946370952128661783462832472786158373605834383011208844165410832691031168744616450788990518988305249282793969873563627928750826183465811188076669425029775581927921005781556581855648734966678988004864146825876327664521680208480452262152909175051765811585918365759901617541619008572756565593948230 :=
  intervalExcluded_join _ 10206821747018922261406369691474639498502810539044975986627794160209800402417329367215137529655706532209783606810251240579546371457678492103559437900336864658308589450128325849844513937164456555027541521273647914364414187601956085557427004169804356693606653568428391860889648673194227183200058629784928025876137761711659004462578307681858499203990390368228629915283962197076978725401563073294041866348439989772436898217470197830 _ _ midreplayChain685 rw686 (by decide +kernel)
private theorem smallPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10993 : IsPrimeNat 10993 :=
  primeNatOfCompact 10993 7 14 [2,2,2,2,3,229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime229 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime431 : IsPrimeNat 431 :=
  primeNatOfCompact 431 7 9 [2,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113711593 : IsPrimeNat 113711593 :=
  primeNatOfCompact 113711593 5 27 [2,2,2,3,431,10993]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime431 (PrimeFactors.cons smallPrime10993 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw687 : intervalExcluded (runQ 113711593 1388 5) 61450965708299654991074064604168882150266362968494762271772613090965463022187211706120190289172319199945195777595010159035007752070999542582459227818454354458408614116346554023037506963200229756747460784701258857544239808792770526328683323605572315882989713401665941412591800532976066097489639459675732975978706882410664298685305660898585386265741957756828160633683257934768880936057368074292565625249011053553021459479805296710 :=
  replay_one_prime 113711593 1388 5 3 3 1420 96 61450965708299654991074064604168882150266362968494762271772613090965463022187211706120190289172319199945195777595010159035007752070999542582459227818454354458408614116346554023037506963200229756747460784701258857544239808792770526328683323605572315882989713401665941412591800532976066097489639459675732975978706882410664298685305660898585386265741957756828160633683257934768880936057368074292565625249011053553021459479805296710
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113711593.2 (lucasChecks_of_half (113711593) (runP 113711593 1388) 3 1420 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113711593 1388) (runQ 113711593 1388 5) 3 1420 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain687 : intervalExcluded (runQ 116063459 497 3) 61450965708299654991074064604168882150266362968494762271772613090965463022187211706120190289172319199945195777595010159035007752070999542582459227818454354458408614116346554023037506963200229756747460784701258857544239808792770526328683323605572315882989713401665941412591800532976066097489639459675732975978706882410664298685305660898585386265741957756828160633683257934768880936057368074292565625249011053553021459479805296710 :=
  intervalExcluded_join _ 24657579795849359774269493926695682513648317246637762883268008851740018269314502060341015598605755758456007396411225065976004363864294946370952128661783462832472786158373605834383011208844165410832691031168744616450788990518988305249282793969873563627928750826183465811188076669425029775581927921005781556581855648734966678988004864146825876327664521680208480452262152909175051765811585918365759901617541619008572756565593948230 _ _ midreplayChain686 rw687 (by decide +kernel)
private theorem smallPrime571 : IsPrimeNat 571 :=
  primeNatOfCompact 571 3 10 [2,3,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime365441 : IsPrimeNat 365441 :=
  primeNatOfCompact 365441 3 19 [2,2,2,2,2,2,2,5,571]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime571 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70164673 : IsPrimeNat 70164673 :=
  primeNatOfCompact 70164673 7 27 [2,2,2,2,2,2,3,365441]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime365441 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw688 : intervalExcluded (runQ 70164673 1390 5) 151670970415727398294790564115389151318950433508876946153121345433375855256740883197078955716944400464630770924330806419724304257228258360198957981556527948597126152646780347812144752657125018181991527619840387969164944130807393358525544740942576102043797047261192038157504723968733474503580181963541553420849985748320092999841407607472287536765560062759393808089694375438666622547602482015123209941369387170433299228035026780230 :=
  replay_one_prime 70164673 1390 5 3 3 1422 96 151670970415727398294790564115389151318950433508876946153121345433375855256740883197078955716944400464630770924330806419724304257228258360198957981556527948597126152646780347812144752657125018181991527619840387969164944130807393358525544740942576102043797047261192038157504723968733474503580181963541553420849985748320092999841407607472287536765560062759393808089694375438666622547602482015123209941369387170433299228035026780230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70164673.2 (lucasChecks_of_half (70164673) (runP 70164673 1390) 3 1422 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70164673 1390) (runQ 70164673 1390 5) 3 1422 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain688 : intervalExcluded (runQ 116063459 497 3) 151670970415727398294790564115389151318950433508876946153121345433375855256740883197078955716944400464630770924330806419724304257228258360198957981556527948597126152646780347812144752657125018181991527619840387969164944130807393358525544740942576102043797047261192038157504723968733474503580181963541553420849985748320092999841407607472287536765560062759393808089694375438666622547602482015123209941369387170433299228035026780230 :=
  intervalExcluded_join _ 61450965708299654991074064604168882150266362968494762271772613090965463022187211706120190289172319199945195777595010159035007752070999542582459227818454354458408614116346554023037506963200229756747460784701258857544239808792770526328683323605572315882989713401665941412591800532976066097489639459675732975978706882410664298685305660898585386265741957756828160633683257934768880936057368074292565625249011053553021459479805296710 _ _ midreplayChain687 rw688 (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3319 : IsPrimeNat 3319 :=
  primeNatOfCompact 3319 6 12 [2,3,7,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime79 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59743 : IsPrimeNat 59743 :=
  primeNatOfCompact 59743 3 16 [2,3,3,3319]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3319 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86985809 : IsPrimeNat 86985809 :=
  primeNatOfCompact 86985809 3 27 [2,2,2,2,7,13,59743]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime59743 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw689 : intervalExcluded (runQ 86985809 1393 3) 376064520771788220665906266110397027783549151285016887132893731513311673826927360675433330955980759218699230455947339198519806763074179826161799713160543421611369398473151290813848482839360466219239481417027642910034789719837586486651809991520530702974878528624398313478619584979523013955321804876532967792192332399413980894529123293562028756726892617235361240727874832689155297384506955758019214353834691450906110939609232834570 :=
  replay_one_prime 86985809 1393 3 3 3 1423 24 376064520771788220665906266110397027783549151285016887132893731513311673826927360675433330955980759218699230455947339198519806763074179826161799713160543421611369398473151290813848482839360466219239481417027642910034789719837586486651809991520530702974878528624398313478619584979523013955321804876532967792192332399413980894529123293562028756726892617235361240727874832689155297384506955758019214353834691450906110939609232834570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86985809.2 (lucasChecks_of_half (86985809) (runP 86985809 1393) 3 1423 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86985809 1393) (runQ 86985809 1393 3) 3 1423 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain689 : intervalExcluded (runQ 116063459 497 3) 376064520771788220665906266110397027783549151285016887132893731513311673826927360675433330955980759218699230455947339198519806763074179826161799713160543421611369398473151290813848482839360466219239481417027642910034789719837586486651809991520530702974878528624398313478619584979523013955321804876532967792192332399413980894529123293562028756726892617235361240727874832689155297384506955758019214353834691450906110939609232834570 :=
  intervalExcluded_join _ 151670970415727398294790564115389151318950433508876946153121345433375855256740883197078955716944400464630770924330806419724304257228258360198957981556527948597126152646780347812144752657125018181991527619840387969164944130807393358525544740942576102043797047261192038157504723968733474503580181963541553420849985748320092999841407607472287536765560062759393808089694375438666622547602482015123209941369387170433299228035026780230 _ _ midreplayChain688 rw689 (by decide +kernel)
private theorem smallPrime8317 : IsPrimeNat 8317 :=
  primeNatOfCompact 8317 6 14 [2,2,3,3,3,7,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107938027 : IsPrimeNat 107938027 :=
  primeNatOfCompact 107938027 2 27 [2,3,3,7,103,8317]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime103 (PrimeFactors.cons smallPrime8317 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw690 : intervalExcluded (runQ 107938027 1394 3) 933293898475033733387903503452918840258655948057670819818580664811994478523412451877608245580071273465501860006458437582341488884180715617167109265092079356911203151294914387769849436351714028790715944589470403848740285986629194787647677254197010780736232939889783125866190534280104230045866487680811180222369061687313181256293625144000837794550229841404385558026800747313220414982447106338848522416869089057148919016538358415370 :=
  replay_one_prime 107938027 1394 3 3 3 1424 24 933293898475033733387903503452918840258655948057670819818580664811994478523412451877608245580071273465501860006458437582341488884180715617167109265092079356911203151294914387769849436351714028790715944589470403848740285986629194787647677254197010780736232939889783125866190534280104230045866487680811180222369061687313181256293625144000837794550229841404385558026800747313220414982447106338848522416869089057148919016538358415370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime107938027.2 (lucasChecks_of_half (107938027) (runP 107938027 1394) 3 1424 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107938027 1394) (runQ 107938027 1394 3) 3 1424 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain690 : intervalExcluded (runQ 116063459 497 3) 933293898475033733387903503452918840258655948057670819818580664811994478523412451877608245580071273465501860006458437582341488884180715617167109265092079356911203151294914387769849436351714028790715944589470403848740285986629194787647677254197010780736232939889783125866190534280104230045866487680811180222369061687313181256293625144000837794550229841404385558026800747313220414982447106338848522416869089057148919016538358415370 :=
  intervalExcluded_join _ 376064520771788220665906266110397027783549151285016887132893731513311673826927360675433330955980759218699230455947339198519806763074179826161799713160543421611369398473151290813848482839360466219239481417027642910034789719837586486651809991520530702974878528624398313478619584979523013955321804876532967792192332399413980894529123293562028756726892617235361240727874832689155297384506955758019214353834691450906110939609232834570 _ _ midreplayChain689 rw690 (by decide +kernel)
private theorem smallPrime20483 : IsPrimeNat 20483 :=
  primeNatOfCompact 20483 5 15 [2,7,7,11,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime499 : IsPrimeNat 499 :=
  primeNatOfCompact 499 7 9 [2,3,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61326103 : IsPrimeNat 61326103 :=
  primeNatOfCompact 61326103 5 26 [2,3,499,20483]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime499 (PrimeFactors.cons smallPrime20483 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw691 : intervalExcluded (runQ 61326103 1394 5) 2121042206826754825237674919027917990323943249848262304675579039964065640197706409264966337103521288707140589606947357242086521684693074352826505194625844444094209960322380290332923236708677610205508442789533468195761747568925958683841593028252890538069243644917602528515069667630174595002686233935391743333183882675547587949931019355185553305504842475122841123759435009506243001121978797533076174799256713967354155693317984092230 :=
  replay_one_prime 61326103 1394 5 3 3 1425 96 2121042206826754825237674919027917990323943249848262304675579039964065640197706409264966337103521288707140589606947357242086521684693074352826505194625844444094209960322380290332923236708677610205508442789533468195761747568925958683841593028252890538069243644917602528515069667630174595002686233935391743333183882675547587949931019355185553305504842475122841123759435009506243001121978797533076174799256713967354155693317984092230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime61326103.2 (lucasChecks_of_half (61326103) (runP 61326103 1394) 3 1425 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 61326103 1394) (runQ 61326103 1394 5) 3 1425 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain691 : intervalExcluded (runQ 116063459 497 3) 2121042206826754825237674919027917990323943249848262304675579039964065640197706409264966337103521288707140589606947357242086521684693074352826505194625844444094209960322380290332923236708677610205508442789533468195761747568925958683841593028252890538069243644917602528515069667630174595002686233935391743333183882675547587949931019355185553305504842475122841123759435009506243001121978797533076174799256713967354155693317984092230 :=
  intervalExcluded_join _ 933293898475033733387903503452918840258655948057670819818580664811994478523412451877608245580071273465501860006458437582341488884180715617167109265092079356911203151294914387769849436351714028790715944589470403848740285986629194787647677254197010780736232939889783125866190534280104230045866487680811180222369061687313181256293625144000837794550229841404385558026800747313220414982447106338848522416869089057148919016538358415370 _ _ midreplayChain690 rw691 (by decide +kernel)
private theorem smallPrime4027 : IsPrimeNat 4027 :=
  primeNatOfCompact 4027 3 12 [2,3,11,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime426863 : IsPrimeNat 426863 :=
  primeNatOfCompact 426863 5 19 [2,53,4027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime4027 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75127889 : IsPrimeNat 75127889 :=
  primeNatOfCompact 75127889 3 27 [2,2,2,2,11,426863]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime426863 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw692 : intervalExcluded (runQ 75127889 1399 1) 5196789480616287610535775930024883879484736948535585809799493802015982897380165348835126946274408758277923243333602811309462214793714001003712775244165566428611206925761912204593193536950171343393683615554535423860088381673438120573819513514816261006286879532173275608541422852744667308274317253940826602487750730035383536492451026270925182483535629010488863748946646621158985725713531758618949607440836594147980758947501084508155 :=
  replay_one_prime 75127889 1399 1 3 2 1427 6 5196789480616287610535775930024883879484736948535585809799493802015982897380165348835126946274408758277923243333602811309462214793714001003712775244165566428611206925761912204593193536950171343393683615554535423860088381673438120573819513514816261006286879532173275608541422852744667308274317253940826602487750730035383536492451026270925182483535629010488863748946646621158985725713531758618949607440836594147980758947501084508155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75127889.2 (lucasChecks_of_half (75127889) (runP 75127889 1399) 3 1427 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75127889 1399) (runQ 75127889 1399 1) 2 1427 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain692 : intervalExcluded (runQ 116063459 497 3) 5196789480616287610535775930024883879484736948535585809799493802015982897380165348835126946274408758277923243333602811309462214793714001003712775244165566428611206925761912204593193536950171343393683615554535423860088381673438120573819513514816261006286879532173275608541422852744667308274317253940826602487750730035383536492451026270925182483535629010488863748946646621158985725713531758618949607440836594147980758947501084508155 :=
  intervalExcluded_join _ 2121042206826754825237674919027917990323943249848262304675579039964065640197706409264966337103521288707140589606947357242086521684693074352826505194625844444094209960322380290332923236708677610205508442789533468195761747568925958683841593028252890538069243644917602528515069667630174595002686233935391743333183882675547587949931019355185553305504842475122841123759435009506243001121978797533076174799256713967354155693317984092230 _ _ midreplayChain691 rw692 (by decide +kernel)
private theorem smallPrime3061 : IsPrimeNat 3061 :=
  primeNatOfCompact 3061 6 12 [2,2,3,3,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime18367 : IsPrimeNat 18367 :=
  primeNatOfCompact 18367 3 15 [2,3,3061]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3061 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93451297 : IsPrimeNat 93451297 :=
  primeNatOfCompact 93451297 15 27 [2,2,2,2,2,3,53,18367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime18367 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw693 : intervalExcluded (runQ 93451297 1398 3) 12928533562271354024857509987062371493287675354340722779540844166188532636395369871848789795996871850591500409547559266565190254313285997982886506022730490017984538230478788209245791357188565125591965334769907073847636150192209522002297117169593526253027928053837525884872400549266842032303976467919885443728725888584556059539124787973186141115933276835211246821945083816955774153920810773576554762319676797738624383674305856143370 :=
  replay_one_prime 93451297 1398 3 3 3 1428 24 12928533562271354024857509987062371493287675354340722779540844166188532636395369871848789795996871850591500409547559266565190254313285997982886506022730490017984538230478788209245791357188565125591965334769907073847636150192209522002297117169593526253027928053837525884872400549266842032303976467919885443728725888584556059539124787973186141115933276835211246821945083816955774153920810773576554762319676797738624383674305856143370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93451297.2 (lucasChecks_of_half (93451297) (runP 93451297 1398) 3 1428 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93451297 1398) (runQ 93451297 1398 3) 3 1428 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain693 : intervalExcluded (runQ 116063459 497 3) 12928533562271354024857509987062371493287675354340722779540844166188532636395369871848789795996871850591500409547559266565190254313285997982886506022730490017984538230478788209245791357188565125591965334769907073847636150192209522002297117169593526253027928053837525884872400549266842032303976467919885443728725888584556059539124787973186141115933276835211246821945083816955774153920810773576554762319676797738624383674305856143370 :=
  intervalExcluded_join _ 5196789480616287610535775930024883879484736948535585809799493802015982897380165348835126946274408758277923243333602811309462214793714001003712775244165566428611206925761912204593193536950171343393683615554535423860088381673438120573819513514816261006286879532173275608541422852744667308274317253940826602487750730035383536492451026270925182483535629010488863748946646621158985725713531758618949607440836594147980758947501084508155 _ _ midreplayChain692 rw693 (by decide +kernel)
private theorem smallPrime1667 : IsPrimeNat 1667 :=
  primeNatOfCompact 1667 2 11 [2,7,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113746079 : IsPrimeNat 113746079 :=
  primeNatOfCompact 113746079 13 27 [2,109,313,1667]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime313 (PrimeFactors.cons smallPrime1667 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw694 : intervalExcluded (runQ 113746079 1397 5) 31472436384232716520743640288517033333477391770842791966787843388711233449301533325482519952395183327851661648161587967942407248069529091204699901855733005252872642449094322392831857949115200544990373129524340295555920545501234284083302258951951017545866456912162909252404297348522612926109921392191191425696696526154882831177099483673432176956903972464433713802762190395390082738349467787382125055848934451707922052633339143127110 :=
  replay_one_prime 113746079 1397 5 3 3 1429 96 31472436384232716520743640288517033333477391770842791966787843388711233449301533325482519952395183327851661648161587967942407248069529091204699901855733005252872642449094322392831857949115200544990373129524340295555920545501234284083302258951951017545866456912162909252404297348522612926109921392191191425696696526154882831177099483673432176956903972464433713802762190395390082738349467787382125055848934451707922052633339143127110
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113746079.2 (lucasChecks_of_half (113746079) (runP 113746079 1397) 3 1429 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113746079 1397) (runQ 113746079 1397 5) 3 1429 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain694 : intervalExcluded (runQ 116063459 497 3) 31472436384232716520743640288517033333477391770842791966787843388711233449301533325482519952395183327851661648161587967942407248069529091204699901855733005252872642449094322392831857949115200544990373129524340295555920545501234284083302258951951017545866456912162909252404297348522612926109921392191191425696696526154882831177099483673432176956903972464433713802762190395390082738349467787382125055848934451707922052633339143127110 :=
  intervalExcluded_join _ 12928533562271354024857509987062371493287675354340722779540844166188532636395369871848789795996871850591500409547559266565190254313285997982886506022730490017984538230478788209245791357188565125591965334769907073847636150192209522002297117169593526253027928053837525884872400549266842032303976467919885443728725888584556059539124787973186141115933276835211246821945083816955774153920810773576554762319676797738624383674305856143370 _ _ midreplayChain693 rw694 (by decide +kernel)
private theorem smallPrime20287 : IsPrimeNat 20287 :=
  primeNatOfCompact 20287 5 15 [2,3,3,7,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70923353 : IsPrimeNat 70923353 :=
  primeNatOfCompact 70923353 3 27 [2,2,2,19,23,20287]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime20287 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw695 : intervalExcluded (runQ 70923353 1401 3) 78495214431047969150642389095012774958967465562756794180696408630183481752904036419029816681883752060093012286045520900669711275923411136810443422788384890359177679767226126796427630036230203800454330036887496012019434413683362256935197828396234460305736971010336804890311377838922546245866000240786403300117627040431221816770064916143212884124927637327957906281209929160387512285189749397748696066301105387284335616892742003589130 :=
  replay_one_prime 70923353 1401 3 3 3 1431 24 78495214431047969150642389095012774958967465562756794180696408630183481752904036419029816681883752060093012286045520900669711275923411136810443422788384890359177679767226126796427630036230203800454330036887496012019434413683362256935197828396234460305736971010336804890311377838922546245866000240786403300117627040431221816770064916143212884124927637327957906281209929160387512285189749397748696066301105387284335616892742003589130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70923353.2 (lucasChecks_of_half (70923353) (runP 70923353 1401) 3 1431 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70923353 1401) (runQ 70923353 1401 3) 3 1431 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain695 : intervalExcluded (runQ 116063459 497 3) 78495214431047969150642389095012774958967465562756794180696408630183481752904036419029816681883752060093012286045520900669711275923411136810443422788384890359177679767226126796427630036230203800454330036887496012019434413683362256935197828396234460305736971010336804890311377838922546245866000240786403300117627040431221816770064916143212884124927637327957906281209929160387512285189749397748696066301105387284335616892742003589130 :=
  intervalExcluded_join _ 31472436384232716520743640288517033333477391770842791966787843388711233449301533325482519952395183327851661648161587967942407248069529091204699901855733005252872642449094322392831857949115200544990373129524340295555920545501234284083302258951951017545866456912162909252404297348522612926109921392191191425696696526154882831177099483673432176956903972464433713802762190395390082738349467787382125055848934451707922052633339143127110 _ _ midreplayChain694 rw695 (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime58937 : IsPrimeNat 58937 :=
  primeNatOfCompact 58937 3 16 [2,2,2,53,139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime139 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80979439 : IsPrimeNat 80979439 :=
  primeNatOfCompact 80979439 17 27 [2,3,229,58937]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime229 (PrimeFactors.cons smallPrime58937 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw696 : intervalExcluded (runQ 80979439 1402 3) 179249800240295145772601223705084902401905149084642529131166706125329884485774537197884693330045681992542750277022966215345400926441028269638124912640360478652573490395233353790184642974605884146973694024533745130974590440397610620591673929954928563741941202186995802667983616417937266994181303545328655233524395603387523452440288571885748915847468350415228966015381599475081832847363375918797219596500755381437288554129502890885130 :=
  replay_one_prime 80979439 1402 3 3 3 1432 24 179249800240295145772601223705084902401905149084642529131166706125329884485774537197884693330045681992542750277022966215345400926441028269638124912640360478652573490395233353790184642974605884146973694024533745130974590440397610620591673929954928563741941202186995802667983616417937266994181303545328655233524395603387523452440288571885748915847468350415228966015381599475081832847363375918797219596500755381437288554129502890885130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80979439.2 (lucasChecks_of_half (80979439) (runP 80979439 1402) 3 1432 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80979439 1402) (runQ 80979439 1402 3) 3 1432 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain696 : intervalExcluded (runQ 116063459 497 3) 179249800240295145772601223705084902401905149084642529131166706125329884485774537197884693330045681992542750277022966215345400926441028269638124912640360478652573490395233353790184642974605884146973694024533745130974590440397610620591673929954928563741941202186995802667983616417937266994181303545328655233524395603387523452440288571885748915847468350415228966015381599475081832847363375918797219596500755381437288554129502890885130 :=
  intervalExcluded_join _ 78495214431047969150642389095012774958967465562756794180696408630183481752904036419029816681883752060093012286045520900669711275923411136810443422788384890359177679767226126796427630036230203800454330036887496012019434413683362256935197828396234460305736971010336804890311377838922546245866000240786403300117627040431221816770064916143212884124927637327957906281209929160387512285189749397748696066301105387284335616892742003589130 _ _ midreplayChain695 rw696 (by decide +kernel)
private theorem smallPrime1973 : IsPrimeNat 1973 :=
  primeNatOfCompact 1973 2 11 [2,2,17,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3947 : IsPrimeNat 3947 :=
  primeNatOfCompact 3947 2 12 [2,1973]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1973 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95991041 : IsPrimeNat 95991041 :=
  primeNatOfCompact 95991041 3 27 [2,2,2,2,2,2,2,2,5,19,3947]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime3947 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw697 : intervalExcluded (runQ 95991041 1403 3) 424956634340427603850373444580789866300315457702665326791743214361153874632281597231568243161497861006894178066471241123782919995072791964216800851198345816179803534377212740835142596168041010607480298524430966600075663179697135155091672503903976808587764885818021133999960773027891421462339453106191271663319496023305162749069113466091469749421699109842206012347655353499254513116753119510242015308940519243422207568720643552706570 :=
  replay_one_prime 95991041 1403 3 3 3 1433 24 424956634340427603850373444580789866300315457702665326791743214361153874632281597231568243161497861006894178066471241123782919995072791964216800851198345816179803534377212740835142596168041010607480298524430966600075663179697135155091672503903976808587764885818021133999960773027891421462339453106191271663319496023305162749069113466091469749421699109842206012347655353499254513116753119510242015308940519243422207568720643552706570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95991041.2 (lucasChecks_of_half (95991041) (runP 95991041 1403) 3 1433 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95991041 1403) (runQ 95991041 1403 3) 3 1433 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain697 : intervalExcluded (runQ 116063459 497 3) 424956634340427603850373444580789866300315457702665326791743214361153874632281597231568243161497861006894178066471241123782919995072791964216800851198345816179803534377212740835142596168041010607480298524430966600075663179697135155091672503903976808587764885818021133999960773027891421462339453106191271663319496023305162749069113466091469749421699109842206012347655353499254513116753119510242015308940519243422207568720643552706570 :=
  intervalExcluded_join _ 179249800240295145772601223705084902401905149084642529131166706125329884485774537197884693330045681992542750277022966215345400926441028269638124912640360478652573490395233353790184642974605884146973694024533745130974590440397610620591673929954928563741941202186995802667983616417937266994181303545328655233524395603387523452440288571885748915847468350415228966015381599475081832847363375918797219596500755381437288554129502890885130 _ _ midreplayChain696 rw697 (by decide +kernel)
private theorem smallPrime116896447 : IsPrimeNat 116896447 :=
  primeNatOfCompact 116896447 21 27 [2,3,3,3,3,43,97,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime173 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw698 : intervalExcluded (runQ 116896447 1406 1) 1035011604540764910567688817848026876260502518867783903542596036544249223524873539393230746682102283895551709267447530130452706450162716476573999384206330634308552739348634153613564462341851446122013793349846527705111875114997818092399070346449696656468363601213312378506371495780193467653445416349571067988601755260785279370455664120278637059793464072206834666695177096883278299525126221871344674754277412907547990560493068657623035 :=
  replay_one_prime 116896447 1406 1 3 2 1434 6 1035011604540764910567688817848026876260502518867783903542596036544249223524873539393230746682102283895551709267447530130452706450162716476573999384206330634308552739348634153613564462341851446122013793349846527705111875114997818092399070346449696656468363601213312378506371495780193467653445416349571067988601755260785279370455664120278637059793464072206834666695177096883278299525126221871344674754277412907547990560493068657623035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116896447.2 (lucasChecks_of_half (116896447) (runP 116896447 1406) 3 1434 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116896447 1406) (runQ 116896447 1406 1) 2 1434 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain698 : intervalExcluded (runQ 116063459 497 3) 1035011604540764910567688817848026876260502518867783903542596036544249223524873539393230746682102283895551709267447530130452706450162716476573999384206330634308552739348634153613564462341851446122013793349846527705111875114997818092399070346449696656468363601213312378506371495780193467653445416349571067988601755260785279370455664120278637059793464072206834666695177096883278299525126221871344674754277412907547990560493068657623035 :=
  intervalExcluded_join _ 424956634340427603850373444580789866300315457702665326791743214361153874632281597231568243161497861006894178066471241123782919995072791964216800851198345816179803534377212740835142596168041010607480298524430966600075663179697135155091672503903976808587764885818021133999960773027891421462339453106191271663319496023305162749069113466091469749421699109842206012347655353499254513116753119510242015308940519243422207568720643552706570 _ _ midreplayChain697 rw698 (by decide +kernel)
private theorem smallPrime241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime36151 : IsPrimeNat 36151 :=
  primeNatOfCompact 36151 3 16 [2,3,5,5,241]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime241 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime62252023 : IsPrimeNat 62252023 :=
  primeNatOfCompact 62252023 6 26 [2,3,7,41,36151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime36151 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw699 : intervalExcluded (runQ 62252023 1404 5) 2204739934008040523259110085544967148764990497824633370503158917966478251664999489553307175769385191507776608574132515660604633512865546027833115265431406358914590936254689703249480218049315736228351353396802319891510874311927438370743400007215086172858330576124146873102596317640107802175100842469166720338762741226336030878031101263355266243632369790424632236369185750333406421409507737795933241109742090166390579244058543589949510 :=
  replay_one_prime 62252023 1404 5 3 3 1435 96 2204739934008040523259110085544967148764990497824633370503158917966478251664999489553307175769385191507776608574132515660604633512865546027833115265431406358914590936254689703249480218049315736228351353396802319891510874311927438370743400007215086172858330576124146873102596317640107802175100842469166720338762741226336030878031101263355266243632369790424632236369185750333406421409507737795933241109742090166390579244058543589949510
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime62252023.2 (lucasChecks_of_half (62252023) (runP 62252023 1404) 3 1435 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 62252023 1404) (runQ 62252023 1404 5) 3 1435 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain699 : intervalExcluded (runQ 116063459 497 3) 2204739934008040523259110085544967148764990497824633370503158917966478251664999489553307175769385191507776608574132515660604633512865546027833115265431406358914590936254689703249480218049315736228351353396802319891510874311927438370743400007215086172858330576124146873102596317640107802175100842469166720338762741226336030878031101263355266243632369790424632236369185750333406421409507737795933241109742090166390579244058543589949510 :=
  intervalExcluded_join _ 1035011604540764910567688817848026876260502518867783903542596036544249223524873539393230746682102283895551709267447530130452706450162716476573999384206330634308552739348634153613564462341851446122013793349846527705111875114997818092399070346449696656468363601213312378506371495780193467653445416349571067988601755260785279370455664120278637059793464072206834666695177096883278299525126221871344674754277412907547990560493068657623035 _ _ midreplayChain698 rw699 (by decide +kernel)
private theorem smallPrime907 : IsPrimeNat 907 :=
  primeNatOfCompact 907 2 10 [2,3,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime151 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73410767 : IsPrimeNat 73410767 :=
  primeNatOfCompact 73410767 5 27 [2,11,13,283,907]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime283 (PrimeFactors.cons smallPrime907 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw700 : intervalExcluded (runQ 73410767 1407 3) 5199884013120654375506242138260844997138199193719958858925181342004234906343417613359063597333515796812828630487585739479807678858351771211580781547765222881081227131259810736192355874389094536628728033411775667133425369070469902613173016231696277883872934697490088287576237172865400493743261039019011568216604709037258070359960722677159554748421947101789816795665812212960400375049568561781015492802927802404040429140129883902443530 :=
  replay_one_prime 73410767 1407 3 3 3 1437 24 5199884013120654375506242138260844997138199193719958858925181342004234906343417613359063597333515796812828630487585739479807678858351771211580781547765222881081227131259810736192355874389094536628728033411775667133425369070469902613173016231696277883872934697490088287576237172865400493743261039019011568216604709037258070359960722677159554748421947101789816795665812212960400375049568561781015492802927802404040429140129883902443530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73410767.2 (lucasChecks_of_half (73410767) (runP 73410767 1407) 3 1437 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73410767 1407) (runQ 73410767 1407 3) 3 1437 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain700 : intervalExcluded (runQ 116063459 497 3) 5199884013120654375506242138260844997138199193719958858925181342004234906343417613359063597333515796812828630487585739479807678858351771211580781547765222881081227131259810736192355874389094536628728033411775667133425369070469902613173016231696277883872934697490088287576237172865400493743261039019011568216604709037258070359960722677159554748421947101789816795665812212960400375049568561781015492802927802404040429140129883902443530 :=
  intervalExcluded_join _ 2204739934008040523259110085544967148764990497824633370503158917966478251664999489553307175769385191507776608574132515660604633512865546027833115265431406358914590936254689703249480218049315736228351353396802319891510874311927438370743400007215086172858330576124146873102596317640107802175100842469166720338762741226336030878031101263355266243632369790424632236369185750333406421409507737795933241109742090166390579244058543589949510 _ _ midreplayChain699 rw700 (by decide +kernel)
private theorem smallPrime439 : IsPrimeNat 439 :=
  primeNatOfCompact 439 15 9 [2,3,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3012419 : IsPrimeNat 3012419 :=
  primeNatOfCompact 3012419 2 22 [2,47,73,439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime439 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90372571 : IsPrimeNat 90372571 :=
  primeNatOfCompact 90372571 3 27 [2,3,5,3012419]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3012419 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw701 : intervalExcluded (runQ 90372571 1408 3) 12802669318725719596878712044601578158796970570995389166695259689035887647766951097131093139063335682818541566786030361451649797473757340984990395282504063638276324117057748904955752632730169612236630761239589519997464422065560090858935282468391164568435487015883828745863720830423081659513185961407524683633300070176461897174526073739371554034577776647252424033202135225979341779185981352542542133511085147240952117264674727678443530 :=
  replay_one_prime 90372571 1408 3 3 3 1438 24 12802669318725719596878712044601578158796970570995389166695259689035887647766951097131093139063335682818541566786030361451649797473757340984990395282504063638276324117057748904955752632730169612236630761239589519997464422065560090858935282468391164568435487015883828745863720830423081659513185961407524683633300070176461897174526073739371554034577776647252424033202135225979341779185981352542542133511085147240952117264674727678443530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90372571.2 (lucasChecks_of_half (90372571) (runP 90372571 1408) 3 1438 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90372571 1408) (runQ 90372571 1408 3) 3 1438 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain701 : intervalExcluded (runQ 116063459 497 3) 12802669318725719596878712044601578158796970570995389166695259689035887647766951097131093139063335682818541566786030361451649797473757340984990395282504063638276324117057748904955752632730169612236630761239589519997464422065560090858935282468391164568435487015883828745863720830423081659513185961407524683633300070176461897174526073739371554034577776647252424033202135225979341779185981352542542133511085147240952117264674727678443530 :=
  intervalExcluded_join _ 5199884013120654375506242138260844997138199193719958858925181342004234906343417613359063597333515796812828630487585739479807678858351771211580781547765222881081227131259810736192355874389094536628728033411775667133425369070469902613173016231696277883872934697490088287576237172865400493743261039019011568216604709037258070359960722677159554748421947101789816795665812212960400375049568561781015492802927802404040429140129883902443530 _ _ midreplayChain700 rw701 (by decide +kernel)
private theorem smallPrime1453 : IsPrimeNat 1453 :=
  primeNatOfCompact 1453 2 11 [2,2,3,11,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime56428709 : IsPrimeNat 56428709 :=
  primeNatOfCompact 56428709 2 26 [2,2,7,19,73,1453]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime1453 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112857419 : IsPrimeNat 112857419 :=
  primeNatOfCompact 112857419 2 27 [2,56428709]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime56428709 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw702 : intervalExcluded (runQ 112857419 1407 5) 31975990051713214679295820794961050611885286381008146426503408164393881818432701539971314445027709628699248726069495396984341397895186001422244228315097608083488419260719968127572304019819948817639745249020420451385912684029886914332556259075966222441494509050111253692144853523268374739917379667587123154295251561950901325291728288452237400004067265656686518697819569322488573673925859128873967586621265375018462782409422204892610630 :=
  replay_one_prime 112857419 1407 5 3 3 1439 96 31975990051713214679295820794961050611885286381008146426503408164393881818432701539971314445027709628699248726069495396984341397895186001422244228315097608083488419260719968127572304019819948817639745249020420451385912684029886914332556259075966222441494509050111253692144853523268374739917379667587123154295251561950901325291728288452237400004067265656686518697819569322488573673925859128873967586621265375018462782409422204892610630
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112857419.2 (lucasChecks_of_half (112857419) (runP 112857419 1407) 3 1439 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112857419 1407) (runQ 112857419 1407 5) 3 1439 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain702 : intervalExcluded (runQ 116063459 497 3) 31975990051713214679295820794961050611885286381008146426503408164393881818432701539971314445027709628699248726069495396984341397895186001422244228315097608083488419260719968127572304019819948817639745249020420451385912684029886914332556259075966222441494509050111253692144853523268374739917379667587123154295251561950901325291728288452237400004067265656686518697819569322488573673925859128873967586621265375018462782409422204892610630 :=
  intervalExcluded_join _ 12802669318725719596878712044601578158796970570995389166695259689035887647766951097131093139063335682818541566786030361451649797473757340984990395282504063638276324117057748904955752632730169612236630761239589519997464422065560090858935282468391164568435487015883828745863720830423081659513185961407524683633300070176461897174526073739371554034577776647252424033202135225979341779185981352542542133511085147240952117264674727678443530 _ _ midreplayChain701 rw702 (by decide +kernel)
private theorem smallPrime209669 : IsPrimeNat 209669 :=
  primeNatOfCompact 209669 2 18 [2,2,23,43,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1677353 : IsPrimeNat 1677353 :=
  primeNatOfCompact 1677353 3 21 [2,2,2,209669]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime209669 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3354707 : IsPrimeNat 3354707 :=
  primeNatOfCompact 3354707 2 22 [2,1677353]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1677353 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67094141 : IsPrimeNat 67094141 :=
  primeNatOfCompact 67094141 2 26 [2,2,5,3354707]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3354707 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw703 : intervalExcluded (runQ 67094141 1409 5) 76039363797403295826070365161473303558783944200345049481894169646477358702072039274041966433062797536952534440681373369494419380351652833763644897497056931472668598729725027756193579213455747754908495823100693154946953767779845500251372948264053688476678590033463037849821371325690697060539901227676439089880315761181956805027061053703632470324216423749835458431337777685038954611119349307068847728520068057551683670037858765619855430 :=
  replay_one_prime 67094141 1409 5 3 3 1440 96 76039363797403295826070365161473303558783944200345049481894169646477358702072039274041966433062797536952534440681373369494419380351652833763644897497056931472668598729725027756193579213455747754908495823100693154946953767779845500251372948264053688476678590033463037849821371325690697060539901227676439089880315761181956805027061053703632470324216423749835458431337777685038954611119349307068847728520068057551683670037858765619855430
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67094141.2 (lucasChecks_of_half (67094141) (runP 67094141 1409) 3 1440 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67094141 1409) (runQ 67094141 1409 5) 3 1440 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain703 : intervalExcluded (runQ 116063459 497 3) 76039363797403295826070365161473303558783944200345049481894169646477358702072039274041966433062797536952534440681373369494419380351652833763644897497056931472668598729725027756193579213455747754908495823100693154946953767779845500251372948264053688476678590033463037849821371325690697060539901227676439089880315761181956805027061053703632470324216423749835458431337777685038954611119349307068847728520068057551683670037858765619855430 :=
  intervalExcluded_join _ 31975990051713214679295820794961050611885286381008146426503408164393881818432701539971314445027709628699248726069495396984341397895186001422244228315097608083488419260719968127572304019819948817639745249020420451385912684029886914332556259075966222441494509050111253692144853523268374739917379667587123154295251561950901325291728288452237400004067265656686518697819569322488573673925859128873967586621265375018462782409422204892610630 _ _ midreplayChain702 rw703 (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime251 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime30181 : IsPrimeNat 30181 :=
  primeNatOfCompact 30181 2 15 [2,2,3,5,503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime503 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80583271 : IsPrimeNat 80583271 :=
  primeNatOfCompact 80583271 3 27 [2,3,5,89,30181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime30181 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw704 : intervalExcluded (runQ 80583271 1412 3) 182653822471733824980199004287899355621610864827832982194611820604188350564120923832761106411613579610129552056423541807805600489453447674398089297328437677182288771969751804920190247974644205306732607221703344165116753371757881460465734389893484676614781251929716219111752630296876822773791537682644545415517543999822485409859851196966524067743435002400100090771911873250787925729149141012333436750164729680945789936827281332051640330 :=
  replay_one_prime 80583271 1412 3 3 3 1442 24 182653822471733824980199004287899355621610864827832982194611820604188350564120923832761106411613579610129552056423541807805600489453447674398089297328437677182288771969751804920190247974644205306732607221703344165116753371757881460465734389893484676614781251929716219111752630296876822773791537682644545415517543999822485409859851196966524067743435002400100090771911873250787925729149141012333436750164729680945789936827281332051640330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80583271.2 (lucasChecks_of_half (80583271) (runP 80583271 1412) 3 1442 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80583271 1412) (runQ 80583271 1412 3) 3 1442 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain704 : intervalExcluded (runQ 116063459 497 3) 182653822471733824980199004287899355621610864827832982194611820604188350564120923832761106411613579610129552056423541807805600489453447674398089297328437677182288771969751804920190247974644205306732607221703344165116753371757881460465734389893484676614781251929716219111752630296876822773791537682644545415517543999822485409859851196966524067743435002400100090771911873250787925729149141012333436750164729680945789936827281332051640330 :=
  intervalExcluded_join _ 76039363797403295826070365161473303558783944200345049481894169646477358702072039274041966433062797536952534440681373369494419380351652833763644897497056931472668598729725027756193579213455747754908495823100693154946953767779845500251372948264053688476678590033463037849821371325690697060539901227676439089880315761181956805027061053703632470324216423749835458431337777685038954611119349307068847728520068057551683670037858765619855430 _ _ midreplayChain703 rw704 (by decide +kernel)
private theorem smallPrime2417 : IsPrimeNat 2417 :=
  primeNatOfCompact 2417 3 12 [2,2,2,2,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime151 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14503 : IsPrimeNat 14503 :=
  primeNatOfCompact 14503 3 14 [2,3,2417]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2417 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99780641 : IsPrimeNat 99780641 :=
  primeNatOfCompact 99780641 3 27 [2,2,2,2,2,5,43,14503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime14503 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw705 : intervalExcluded (runQ 99780641 1415 1) 452334963849501851020817185626737496109118865256425979638378149381970878397842584015858080459901232299276032049699475938948708602994751816699042640318512237057238530668348464182932876598145303693154405811667505843463700828746768269738942117634212757541216796531616873459185544465138171777919455028077162981233459412388248186375151552185987263320878798313325492120555679812857757643392104914927546802223840805779562017232475896875581435 :=
  replay_one_prime 99780641 1415 1 3 2 1443 6 452334963849501851020817185626737496109118865256425979638378149381970878397842584015858080459901232299276032049699475938948708602994751816699042640318512237057238530668348464182932876598145303693154405811667505843463700828746768269738942117634212757541216796531616873459185544465138171777919455028077162981233459412388248186375151552185987263320878798313325492120555679812857757643392104914927546802223840805779562017232475896875581435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99780641.2 (lucasChecks_of_half (99780641) (runP 99780641 1415) 3 1443 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99780641 1415) (runQ 99780641 1415 1) 2 1443 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain705 : intervalExcluded (runQ 116063459 497 3) 452334963849501851020817185626737496109118865256425979638378149381970878397842584015858080459901232299276032049699475938948708602994751816699042640318512237057238530668348464182932876598145303693154405811667505843463700828746768269738942117634212757541216796531616873459185544465138171777919455028077162981233459412388248186375151552185987263320878798313325492120555679812857757643392104914927546802223840805779562017232475896875581435 :=
  intervalExcluded_join _ 182653822471733824980199004287899355621610864827832982194611820604188350564120923832761106411613579610129552056423541807805600489453447674398089297328437677182288771969751804920190247974644205306732607221703344165116753371757881460465734389893484676614781251929716219111752630296876822773791537682644545415517543999822485409859851196966524067743435002400100090771911873250787925729149141012333436750164729680945789936827281332051640330 _ _ midreplayChain704 rw705 (by decide +kernel)
private theorem smallPrime20201 : IsPrimeNat 20201 :=
  primeNatOfCompact 20201 6 15 [2,2,2,5,5,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime606031 : IsPrimeNat 606031 :=
  primeNatOfCompact 606031 6 20 [2,3,5,20201]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime20201 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116357953 : IsPrimeNat 116357953 :=
  primeNatOfCompact 116357953 5 27 [2,2,2,2,2,2,3,606031]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime606031 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw706 : intervalExcluded (runQ 116357953 1416 1) 1054969579998128804454027271818151521307676020941187320829926552626863692246372373821807093438564019097076004377751497616232485518668074925157713081582174881186241713185561699949790602314567033785617528217260791029814584138367632078695007565513679136095774321065675238064883928760368607578720172502051098479988773620608017545659485684745884790298940635846153902456198655319272838897781971640414867433422520586100071366783895895843799035 :=
  replay_one_prime 116357953 1416 1 3 2 1444 6 1054969579998128804454027271818151521307676020941187320829926552626863692246372373821807093438564019097076004377751497616232485518668074925157713081582174881186241713185561699949790602314567033785617528217260791029814584138367632078695007565513679136095774321065675238064883928760368607578720172502051098479988773620608017545659485684745884790298940635846153902456198655319272838897781971640414867433422520586100071366783895895843799035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116357953.2 (lucasChecks_of_half (116357953) (runP 116357953 1416) 3 1444 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116357953 1416) (runQ 116357953 1416 1) 2 1444 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain706 : intervalExcluded (runQ 116063459 497 3) 1054969579998128804454027271818151521307676020941187320829926552626863692246372373821807093438564019097076004377751497616232485518668074925157713081582174881186241713185561699949790602314567033785617528217260791029814584138367632078695007565513679136095774321065675238064883928760368607578720172502051098479988773620608017545659485684745884790298940635846153902456198655319272838897781971640414867433422520586100071366783895895843799035 :=
  intervalExcluded_join _ 452334963849501851020817185626737496109118865256425979638378149381970878397842584015858080459901232299276032049699475938948708602994751816699042640318512237057238530668348464182932876598145303693154405811667505843463700828746768269738942117634212757541216796531616873459185544465138171777919455028077162981233459412388248186375151552185987263320878798313325492120555679812857757643392104914927546802223840805779562017232475896875581435 _ _ midreplayChain705 rw706 (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime853 : IsPrimeNat 853 :=
  primeNatOfCompact 853 2 10 [2,2,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3413 : IsPrimeNat 3413 :=
  primeNatOfCompact 3413 2 12 [2,2,853]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime853 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2853269 : IsPrimeNat 2853269 :=
  primeNatOfCompact 2853269 2 22 [2,2,11,19,3413]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime3413 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68478457 : IsPrimeNat 68478457 :=
  primeNatOfCompact 68478457 5 27 [2,2,2,3,2853269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2853269 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw707 : intervalExcluded (runQ 68478457 1414 5) 2483463730930705644719154349854422095973182896057038592914996699786113370157154414936967573168898504891583920920769985914027853741745850961650749338138062795511439158713416688960096708459702074570045319531256440591427170187226994049740173469352908249698467271138743252583376654128934873862185026500570650604851276297771943215800251388230820029618088021103070062593108491750061858504151929876365871156235429435128290192153594981032919110 :=
  replay_one_prime 68478457 1414 5 3 3 1446 96 2483463730930705644719154349854422095973182896057038592914996699786113370157154414936967573168898504891583920920769985914027853741745850961650749338138062795511439158713416688960096708459702074570045319531256440591427170187226994049740173469352908249698467271138743252583376654128934873862185026500570650604851276297771943215800251388230820029618088021103070062593108491750061858504151929876365871156235429435128290192153594981032919110
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68478457.2 (lucasChecks_of_half (68478457) (runP 68478457 1414) 3 1446 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68478457 1414) (runQ 68478457 1414 5) 3 1446 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain707 : intervalExcluded (runQ 116063459 497 3) 2483463730930705644719154349854422095973182896057038592914996699786113370157154414936967573168898504891583920920769985914027853741745850961650749338138062795511439158713416688960096708459702074570045319531256440591427170187226994049740173469352908249698467271138743252583376654128934873862185026500570650604851276297771943215800251388230820029618088021103070062593108491750061858504151929876365871156235429435128290192153594981032919110 :=
  intervalExcluded_join _ 1054969579998128804454027271818151521307676020941187320829926552626863692246372373821807093438564019097076004377751497616232485518668074925157713081582174881186241713185561699949790602314567033785617528217260791029814584138367632078695007565513679136095774321065675238064883928760368607578720172502051098479988773620608017545659485684745884790298940635846153902456198655319272838897781971640414867433422520586100071366783895895843799035 _ _ midreplayChain706 rw707 (by decide +kernel)
private theorem smallPrime2551 : IsPrimeNat 2551 :=
  primeNatOfCompact 2551 6 12 [2,3,5,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84820751 : IsPrimeNat 84820751 :=
  primeNatOfCompact 84820751 7 27 [2,5,5,5,7,19,2551]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime2551 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw708 : intervalExcluded (runQ 84820751 1419 1) 6152278189878150488846962659791496845539012337965294757942145198697443647945245772635303602674149653450320054729747246013071351455627661987222894305974897419211408298317241503660890368606873931206985172188565500666924686608677652966727707329643515822020333124238147710609329235297562467889158321681614540843468172738924764332628943106546069408603890392392055536962944994356912894073471991642939336154759662808847674691163156133644861435 :=
  replay_one_prime 84820751 1419 1 3 2 1447 6 6152278189878150488846962659791496845539012337965294757942145198697443647945245772635303602674149653450320054729747246013071351455627661987222894305974897419211408298317241503660890368606873931206985172188565500666924686608677652966727707329643515822020333124238147710609329235297562467889158321681614540843468172738924764332628943106546069408603890392392055536962944994356912894073471991642939336154759662808847674691163156133644861435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime84820751.2 (lucasChecks_of_half (84820751) (runP 84820751 1419) 3 1447 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84820751 1419) (runQ 84820751 1419 1) 2 1447 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain708 : intervalExcluded (runQ 116063459 497 3) 6152278189878150488846962659791496845539012337965294757942145198697443647945245772635303602674149653450320054729747246013071351455627661987222894305974897419211408298317241503660890368606873931206985172188565500666924686608677652966727707329643515822020333124238147710609329235297562467889158321681614540843468172738924764332628943106546069408603890392392055536962944994356912894073471991642939336154759662808847674691163156133644861435 :=
  intervalExcluded_join _ 2483463730930705644719154349854422095973182896057038592914996699786113370157154414936967573168898504891583920920769985914027853741745850961650749338138062795511439158713416688960096708459702074570045319531256440591427170187226994049740173469352908249698467271138743252583376654128934873862185026500570650604851276297771943215800251388230820029618088021103070062593108491750061858504151929876365871156235429435128290192153594981032919110 _ _ midreplayChain707 rw708 (by decide +kernel)
private theorem smallPrime167987 : IsPrimeNat 167987 :=
  primeNatOfCompact 167987 2 18 [2,7,13,13,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime71 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104823889 : IsPrimeNat 104823889 :=
  primeNatOfCompact 104823889 19 27 [2,2,2,2,3,13,167987]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime167987 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw709 : intervalExcluded (runQ 104823889 1418 3) 15206319643949112649761607317933995384705602865612556143456199691750990922869039934542487187551903812845628222071859522067421541553309342084890809113167240970497965315032058845268707079474362060336736460023563741168458631554153835100205276096813580726188174286694603899050986948353866145433661539152839049259577390778298472640372057313850011846129253240407439309006805261641096848836586837025019988488906770371605808341277147132141240330 :=
  replay_one_prime 104823889 1418 3 3 3 1448 24 15206319643949112649761607317933995384705602865612556143456199691750990922869039934542487187551903812845628222071859522067421541553309342084890809113167240970497965315032058845268707079474362060336736460023563741168458631554153835100205276096813580726188174286694603899050986948353866145433661539152839049259577390778298472640372057313850011846129253240407439309006805261641096848836586837025019988488906770371605808341277147132141240330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104823889.2 (lucasChecks_of_half (104823889) (runP 104823889 1418) 3 1448 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104823889 1418) (runQ 104823889 1418 3) 3 1448 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain709 : intervalExcluded (runQ 116063459 497 3) 15206319643949112649761607317933995384705602865612556143456199691750990922869039934542487187551903812845628222071859522067421541553309342084890809113167240970497965315032058845268707079474362060336736460023563741168458631554153835100205276096813580726188174286694603899050986948353866145433661539152839049259577390778298472640372057313850011846129253240407439309006805261641096848836586837025019988488906770371605808341277147132141240330 :=
  intervalExcluded_join _ 6152278189878150488846962659791496845539012337965294757942145198697443647945245772635303602674149653450320054729747246013071351455627661987222894305974897419211408298317241503660890368606873931206985172188565500666924686608677652966727707329643515822020333124238147710609329235297562467889158321681614540843468172738924764332628943106546069408603890392392055536962944994356912894073471991642939336154759662808847674691163156133644861435 _ _ midreplayChain708 rw709 (by decide +kernel)
private theorem smallPrime1451 : IsPrimeNat 1451 :=
  primeNatOfCompact 1451 2 11 [2,5,5,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2903 : IsPrimeNat 2903 :=
  primeNatOfCompact 2903 5 12 [2,1451]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1451 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128637737 : IsPrimeNat 128637737 :=
  primeNatOfCompact 128637737 5 27 [2,2,2,29,191,2903]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime191 (PrimeFactors.cons smallPrime2903 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw710 : intervalExcluded (runQ 128637737 1419 3) 37321770175809058074985307115664611177648124920324494754810191920411291739527329396110722092330908969159370624584582247290112820188710583457921802088774072882919694407258943279736542413904545841842888240538799439871273124416193760892835696117977304495612891759854150339438282215474322196717946689052113157564370868287189463672996835499739268046222924363089218158572215279232839850697957094854330079262352430839157670272615355778198405130 :=
  replay_one_prime 128637737 1419 3 3 3 1449 24 37321770175809058074985307115664611177648124920324494754810191920411291739527329396110722092330908969159370624584582247290112820188710583457921802088774072882919694407258943279736542413904545841842888240538799439871273124416193760892835696117977304495612891759854150339438282215474322196717946689052113157564370868287189463672996835499739268046222924363089218158572215279232839850697957094854330079262352430839157670272615355778198405130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128637737.2 (lucasChecks_of_half (128637737) (runP 128637737 1419) 3 1449 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128637737 1419) (runQ 128637737 1419 3) 3 1449 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain710 : intervalExcluded (runQ 116063459 497 3) 37321770175809058074985307115664611177648124920324494754810191920411291739527329396110722092330908969159370624584582247290112820188710583457921802088774072882919694407258943279736542413904545841842888240538799439871273124416193760892835696117977304495612891759854150339438282215474322196717946689052113157564370868287189463672996835499739268046222924363089218158572215279232839850697957094854330079262352430839157670272615355778198405130 :=
  intervalExcluded_join _ 15206319643949112649761607317933995384705602865612556143456199691750990922869039934542487187551903812845628222071859522067421541553309342084890809113167240970497965315032058845268707079474362060336736460023563741168458631554153835100205276096813580726188174286694603899050986948353866145433661539152839049259577390778298472640372057313850011846129253240407439309006805261641096848836586837025019988488906770371605808341277147132141240330 _ _ midreplayChain709 rw710 (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79541879 : IsPrimeNat 79541879 :=
  primeNatOfCompact 79541879 7 27 [2,13,13,17,109,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime127 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw711 : intervalExcluded (runQ 79541879 1421 3) 92310197508838726679542076377541794189819575479296113628716803489791882697040366996461765407792022621943027182975436403378216513239786685470980185952966960654489109964960518172817894287588821712615176165279091619950017697785365417909765278520001342341281910679209659415802962141695961699896916335492867368252696246247695155568615447788953731065129986131985349119559028327828551904037147941621350064351534614112937881385343949041995612170 :=
  replay_one_prime 79541879 1421 3 3 3 1451 24 92310197508838726679542076377541794189819575479296113628716803489791882697040366996461765407792022621943027182975436403378216513239786685470980185952966960654489109964960518172817894287588821712615176165279091619950017697785365417909765278520001342341281910679209659415802962141695961699896916335492867368252696246247695155568615447788953731065129986131985349119559028327828551904037147941621350064351534614112937881385343949041995612170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79541879.2 (lucasChecks_of_half (79541879) (runP 79541879 1421) 3 1451 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79541879 1421) (runQ 79541879 1421 3) 3 1451 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain711 : intervalExcluded (runQ 116063459 497 3) 92310197508838726679542076377541794189819575479296113628716803489791882697040366996461765407792022621943027182975436403378216513239786685470980185952966960654489109964960518172817894287588821712615176165279091619950017697785365417909765278520001342341281910679209659415802962141695961699896916335492867368252696246247695155568615447788953731065129986131985349119559028327828551904037147941621350064351534614112937881385343949041995612170 :=
  intervalExcluded_join _ 37321770175809058074985307115664611177648124920324494754810191920411291739527329396110722092330908969159370624584582247290112820188710583457921802088774072882919694407258943279736542413904545841842888240538799439871273124416193760892835696117977304495612891759854150339438282215474322196717946689052113157564370868287189463672996835499739268046222924363089218158572215279232839850697957094854330079262352430839157670272615355778198405130 _ _ midreplayChain710 rw711 (by decide +kernel)
private theorem smallPrime5441 : IsPrimeNat 5441 :=
  primeNatOfCompact 5441 3 13 [2,2,2,2,2,2,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10883 : IsPrimeNat 10883 :=
  primeNatOfCompact 10883 2 14 [2,5441]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5441 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97751107 : IsPrimeNat 97751107 :=
  primeNatOfCompact 97751107 3 27 [2,3,3,499,10883]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime499 (PrimeFactors.cons smallPrime10883 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw712 : intervalExcluded (runQ 97751107 1420 5) 226884858827074673893375644771561414102903745418718375712619374521655937578488471402351524830988129839476721390173356660038649674214241404798826277462426311010373667901901635054071741906443615274257459649804002487910488376270591193858952768402502859037219338707547154951864107792320850594804916732751841978761344418465568248780478884052284698564808740394383089296102003597113914164049078609678263789189182862485747939840648335566894530630 :=
  replay_one_prime 97751107 1420 5 3 3 1452 96 226884858827074673893375644771561414102903745418718375712619374521655937578488471402351524830988129839476721390173356660038649674214241404798826277462426311010373667901901635054071741906443615274257459649804002487910488376270591193858952768402502859037219338707547154951864107792320850594804916732751841978761344418465568248780478884052284698564808740394383089296102003597113914164049078609678263789189182862485747939840648335566894530630
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97751107.2 (lucasChecks_of_half (97751107) (runP 97751107 1420) 3 1452 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97751107 1420) (runQ 97751107 1420 5) 3 1452 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain712 : intervalExcluded (runQ 116063459 497 3) 226884858827074673893375644771561414102903745418718375712619374521655937578488471402351524830988129839476721390173356660038649674214241404798826277462426311010373667901901635054071741906443615274257459649804002487910488376270591193858952768402502859037219338707547154951864107792320850594804916732751841978761344418465568248780478884052284698564808740394383089296102003597113914164049078609678263789189182862485747939840648335566894530630 :=
  intervalExcluded_join _ 92310197508838726679542076377541794189819575479296113628716803489791882697040366996461765407792022621943027182975436403378216513239786685470980185952966960654489109964960518172817894287588821712615176165279091619950017697785365417909765278520001342341281910679209659415802962141695961699896916335492867368252696246247695155568615447788953731065129986131985349119559028327828551904037147941621350064351534614112937881385343949041995612170 _ _ midreplayChain711 rw712 (by decide +kernel)
private theorem smallPrime7103 : IsPrimeNat 7103 :=
  primeNatOfCompact 7103 5 13 [2,53,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime170473 : IsPrimeNat 170473 :=
  primeNatOfCompact 170473 5 18 [2,2,2,3,7103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7103 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121376777 : IsPrimeNat 121376777 :=
  primeNatOfCompact 121376777 3 27 [2,2,2,89,170473]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime170473 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw713 : intervalExcluded (runQ 121376777 1423 3) 563442272107063181504511809010388510513191486622295784633371321456124571687768511725889678262585996599981457168893268956370509295372473463946221436475334120368350802934664926789902210711127016785954997328076468815489865370172997406467875184757206601521617681002700444989883450543685202359825014294207203611420061722682894210303085518260637522973791192574421244806241628749229272730117039625185803076124559062275464427676461782914113208330 :=
  replay_one_prime 121376777 1423 3 3 3 1453 24 563442272107063181504511809010388510513191486622295784633371321456124571687768511725889678262585996599981457168893268956370509295372473463946221436475334120368350802934664926789902210711127016785954997328076468815489865370172997406467875184757206601521617681002700444989883450543685202359825014294207203611420061722682894210303085518260637522973791192574421244806241628749229272730117039625185803076124559062275464427676461782914113208330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121376777.2 (lucasChecks_of_half (121376777) (runP 121376777 1423) 3 1453 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121376777 1423) (runQ 121376777 1423 3) 3 1453 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain713 : intervalExcluded (runQ 116063459 497 3) 563442272107063181504511809010388510513191486622295784633371321456124571687768511725889678262585996599981457168893268956370509295372473463946221436475334120368350802934664926789902210711127016785954997328076468815489865370172997406467875184757206601521617681002700444989883450543685202359825014294207203611420061722682894210303085518260637522973791192574421244806241628749229272730117039625185803076124559062275464427676461782914113208330 :=
  intervalExcluded_join _ 226884858827074673893375644771561414102903745418718375712619374521655937578488471402351524830988129839476721390173356660038649674214241404798826277462426311010373667901901635054071741906443615274257459649804002487910488376270591193858952768402502859037219338707547154951864107792320850594804916732751841978761344418465568248780478884052284698564808740394383089296102003597113914164049078609678263789189182862485747939840648335566894530630 _ _ midreplayChain712 rw713 (by decide +kernel)
private theorem smallPrime2129 : IsPrimeNat 2129 :=
  primeNatOfCompact 2129 3 12 [2,2,2,2,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1601 : IsPrimeNat 1601 :=
  primeNatOfCompact 1601 3 11 [2,2,2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74987639 : IsPrimeNat 74987639 :=
  primeNatOfCompact 74987639 11 27 [2,11,1601,2129]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1601 (PrimeFactors.cons smallPrime2129 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw714 : intervalExcluded (runQ 74987639 1423 5) 1392398339860489892719817676665049719555855662132338401086692094528258028164712459711079069017657172409336158823031871476706569701963182319513353645647512536028681566847826058722340792493045882010596923656450782440226160644787399390713737256398947264296527410974099567466377488057512671775771613216055310996193740284214763175575105522185898690739262599142838697701161473530285821701084087779398799129343101736705071516603019537236843561030 :=
  replay_one_prime 74987639 1423 5 3 3 1455 96 1392398339860489892719817676665049719555855662132338401086692094528258028164712459711079069017657172409336158823031871476706569701963182319513353645647512536028681566847826058722340792493045882010596923656450782440226160644787399390713737256398947264296527410974099567466377488057512671775771613216055310996193740284214763175575105522185898690739262599142838697701161473530285821701084087779398799129343101736705071516603019537236843561030
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74987639.2 (lucasChecks_of_half (74987639) (runP 74987639 1423) 3 1455 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74987639 1423) (runQ 74987639 1423 5) 3 1455 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain714 : intervalExcluded (runQ 116063459 497 3) 1392398339860489892719817676665049719555855662132338401086692094528258028164712459711079069017657172409336158823031871476706569701963182319513353645647512536028681566847826058722340792493045882010596923656450782440226160644787399390713737256398947264296527410974099567466377488057512671775771613216055310996193740284214763175575105522185898690739262599142838697701161473530285821701084087779398799129343101736705071516603019537236843561030 :=
  intervalExcluded_join _ 563442272107063181504511809010388510513191486622295784633371321456124571687768511725889678262585996599981457168893268956370509295372473463946221436475334120368350802934664926789902210711127016785954997328076468815489865370172997406467875184757206601521617681002700444989883450543685202359825014294207203611420061722682894210303085518260637522973791192574421244806241628749229272730117039625185803076124559062275464427676461782914113208330 _ _ midreplayChain713 rw714 (by decide +kernel)
private theorem smallPrime1151 : IsPrimeNat 1151 :=
  primeNatOfCompact 1151 17 11 [2,5,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29927 : IsPrimeNat 29927 :=
  primeNatOfCompact 29927 5 15 [2,13,1151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime1151 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179563 : IsPrimeNat 179563 :=
  primeNatOfCompact 179563 2 18 [2,3,29927]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29927 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93731887 : IsPrimeNat 93731887 :=
  primeNatOfCompact 93731887 3 27 [2,3,3,29,179563]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime179563 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw715 : intervalExcluded (runQ 93731887 1424 5) 3480897000925473447405273637959743662893324408074736745783355056907872504234401770167238254967015112691077381001806881122185573103909477222853317435554163449741998394769126637840079523971907553948527534003679501384191139662393148788542305482226908141380507840174214861852294643119798111044800708761480088632876922406567996245481657338714308609551515774651415646574828872947826553584069008846556408261561242012549388725817940504116314767430 :=
  replay_one_prime 93731887 1424 5 3 3 1456 96 3480897000925473447405273637959743662893324408074736745783355056907872504234401770167238254967015112691077381001806881122185573103909477222853317435554163449741998394769126637840079523971907553948527534003679501384191139662393148788542305482226908141380507840174214861852294643119798111044800708761480088632876922406567996245481657338714308609551515774651415646574828872947826553584069008846556408261561242012549388725817940504116314767430
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93731887.2 (lucasChecks_of_half (93731887) (runP 93731887 1424) 3 1456 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93731887 1424) (runQ 93731887 1424 5) 3 1456 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain715 : intervalExcluded (runQ 116063459 497 3) 3480897000925473447405273637959743662893324408074736745783355056907872504234401770167238254967015112691077381001806881122185573103909477222853317435554163449741998394769126637840079523971907553948527534003679501384191139662393148788542305482226908141380507840174214861852294643119798111044800708761480088632876922406567996245481657338714308609551515774651415646574828872947826553584069008846556408261561242012549388725817940504116314767430 :=
  intervalExcluded_join _ 1392398339860489892719817676665049719555855662132338401086692094528258028164712459711079069017657172409336158823031871476706569701963182319513353645647512536028681566847826058722340792493045882010596923656450782440226160644787399390713737256398947264296527410974099567466377488057512671775771613216055310996193740284214763175575105522185898690739262599142838697701161473530285821701084087779398799129343101736705071516603019537236843561030 _ _ midreplayChain714 rw715 (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11489 : IsPrimeNat 11489 :=
  primeNatOfCompact 11489 3 14 [2,2,2,2,2,359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime359 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4801 : IsPrimeNat 4801 :=
  primeNatOfCompact 4801 7 13 [2,2,2,2,2,2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110317379 : IsPrimeNat 110317379 :=
  primeNatOfCompact 110317379 2 27 [2,4801,11489]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4801 (PrimeFactors.cons smallPrime11489 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw716 : intervalExcluded (runQ 110317379 1429 1) 8193656310601296334764798632881760470740359794432206275966876282016435647631965521355824532936050645933742769060090071366302295321040281211566281194047373106083642360323704158555984138805367504911165577208944890840207635264574520769202317913787515862789769006079442035395963599126442650612877680952029047247638902425573780053811933396434828109304095963344871372742670776213610831029093636215387750276901662436586466509190940060601800458235 :=
  replay_one_prime 110317379 1429 1 3 2 1457 6 8193656310601296334764798632881760470740359794432206275966876282016435647631965521355824532936050645933742769060090071366302295321040281211566281194047373106083642360323704158555984138805367504911165577208944890840207635264574520769202317913787515862789769006079442035395963599126442650612877680952029047247638902425573780053811933396434828109304095963344871372742670776213610831029093636215387750276901662436586466509190940060601800458235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110317379.2 (lucasChecks_of_half (110317379) (runP 110317379 1429) 3 1457 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110317379 1429) (runQ 110317379 1429 1) 2 1457 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain716 : intervalExcluded (runQ 116063459 497 3) 8193656310601296334764798632881760470740359794432206275966876282016435647631965521355824532936050645933742769060090071366302295321040281211566281194047373106083642360323704158555984138805367504911165577208944890840207635264574520769202317913787515862789769006079442035395963599126442650612877680952029047247638902425573780053811933396434828109304095963344871372742670776213610831029093636215387750276901662436586466509190940060601800458235 :=
  intervalExcluded_join _ 3480897000925473447405273637959743662893324408074736745783355056907872504234401770167238254967015112691077381001806881122185573103909477222853317435554163449741998394769126637840079523971907553948527534003679501384191139662393148788542305482226908141380507840174214861852294643119798111044800708761480088632876922406567996245481657338714308609551515774651415646574828872947826553584069008846556408261561242012549388725817940504116314767430 _ _ midreplayChain715 rw716 (by decide +kernel)
private theorem smallPrime3181 : IsPrimeNat 3181 :=
  primeNatOfCompact 3181 7 12 [2,2,3,5,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4141663 : IsPrimeNat 4141663 :=
  primeNatOfCompact 4141663 5 22 [2,3,7,31,3181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime3181 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime66266609 : IsPrimeNat 66266609 :=
  primeNatOfCompact 66266609 3 26 [2,2,2,2,4141663]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4141663 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw717 : intervalExcluded (runQ 66266609 1427 5) 19687408237463606132592835367087906044113225823356785526851325484509811373792310098490196152926399390191776473727944035509141310539725777505896293401604126258219396223596212049479652903516390306889136263440938435778309085638888187116015845267195951882097825109720382617057951676010892778338657797461807232769800062788824933321809770332400255749421450243173486687454089058554367917605077097253129620890977991641199621715311090969205706588230 :=
  replay_one_prime 66266609 1427 5 3 3 1458 96 19687408237463606132592835367087906044113225823356785526851325484509811373792310098490196152926399390191776473727944035509141310539725777505896293401604126258219396223596212049479652903516390306889136263440938435778309085638888187116015845267195951882097825109720382617057951676010892778338657797461807232769800062788824933321809770332400255749421450243173486687454089058554367917605077097253129620890977991641199621715311090969205706588230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime66266609.2 (lucasChecks_of_half (66266609) (runP 66266609 1427) 3 1458 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 66266609 1427) (runQ 66266609 1427 5) 3 1458 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain717 : intervalExcluded (runQ 116063459 497 3) 19687408237463606132592835367087906044113225823356785526851325484509811373792310098490196152926399390191776473727944035509141310539725777505896293401604126258219396223596212049479652903516390306889136263440938435778309085638888187116015845267195951882097825109720382617057951676010892778338657797461807232769800062788824933321809770332400255749421450243173486687454089058554367917605077097253129620890977991641199621715311090969205706588230 :=
  intervalExcluded_join _ 8193656310601296334764798632881760470740359794432206275966876282016435647631965521355824532936050645933742769060090071366302295321040281211566281194047373106083642360323704158555984138805367504911165577208944890840207635264574520769202317913787515862789769006079442035395963599126442650612877680952029047247638902425573780053811933396434828109304095963344871372742670776213610831029093636215387750276901662436586466509190940060601800458235 _ _ midreplayChain716 rw717 (by decide +kernel)
private theorem smallPrime1321 : IsPrimeNat 1321 :=
  primeNatOfCompact 1321 13 11 [2,2,2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81772543 : IsPrimeNat 81772543 :=
  primeNatOfCompact 81772543 3 27 [2,3,3,19,181,1321]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime181 (PrimeFactors.cons smallPrime1321 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw718 : intervalExcluded (runQ 81772543 1432 1) 48588254656475539390057255881227197902105075438797634834045232880079147689157317544289124557244465911018045904365098082663767651342656732270979413047174020430943574647921364573014232391999079885764943588258257373635476599464948229149207006979733260976271634300499357241286449014420605049674033065589063801329549992087323701127662116597103201900087048822198353219183648225200917354324909667656201445554010350326923673981839328602321730928635 :=
  replay_one_prime 81772543 1432 1 3 2 1460 6 48588254656475539390057255881227197902105075438797634834045232880079147689157317544289124557244465911018045904365098082663767651342656732270979413047174020430943574647921364573014232391999079885764943588258257373635476599464948229149207006979733260976271634300499357241286449014420605049674033065589063801329549992087323701127662116597103201900087048822198353219183648225200917354324909667656201445554010350326923673981839328602321730928635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81772543.2 (lucasChecks_of_half (81772543) (runP 81772543 1432) 3 1460 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81772543 1432) (runQ 81772543 1432 1) 2 1460 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain718 : intervalExcluded (runQ 116063459 497 3) 48588254656475539390057255881227197902105075438797634834045232880079147689157317544289124557244465911018045904365098082663767651342656732270979413047174020430943574647921364573014232391999079885764943588258257373635476599464948229149207006979733260976271634300499357241286449014420605049674033065589063801329549992087323701127662116597103201900087048822198353219183648225200917354324909667656201445554010350326923673981839328602321730928635 :=
  intervalExcluded_join _ 19687408237463606132592835367087906044113225823356785526851325484509811373792310098490196152926399390191776473727944035509141310539725777505896293401604126258219396223596212049479652903516390306889136263440938435778309085638888187116015845267195951882097825109720382617057951676010892778338657797461807232769800062788824933321809770332400255749421450243173486687454089058554367917605077097253129620890977991641199621715311090969205706588230 _ _ midreplayChain717 rw718 (by decide +kernel)
private theorem smallPrime9907 : IsPrimeNat 9907 :=
  primeNatOfCompact 9907 2 14 [2,3,13,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime127 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101447681 : IsPrimeNat 101447681 :=
  primeNatOfCompact 101447681 7 27 [2,2,2,2,2,2,2,2,2,2,2,5,9907]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime9907 PrimeFactors.nil))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw719 : intervalExcluded (runQ 101447681 1433 1) 120557966718410484173042363776655708537684218077847413457563835939136211760505447630477787143114842759783882620585420165391836498261502320355347761469933690974141437423121692724851398009314437207721384869359365273902993095016864979538270048591854440056011302616960730550328310304296295173462331003239838624217118048311823663738534013313679902322192054150640863794710794931897833351444565110765904441061643644631768357490304196637311641845755 :=
  replay_one_prime 101447681 1433 1 3 2 1461 6 120557966718410484173042363776655708537684218077847413457563835939136211760505447630477787143114842759783882620585420165391836498261502320355347761469933690974141437423121692724851398009314437207721384869359365273902993095016864979538270048591854440056011302616960730550328310304296295173462331003239838624217118048311823663738534013313679902322192054150640863794710794931897833351444565110765904441061643644631768357490304196637311641845755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101447681.2 (lucasChecks_of_half (101447681) (runP 101447681 1433) 3 1461 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101447681 1433) (runQ 101447681 1433 1) 2 1461 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain719 : intervalExcluded (runQ 116063459 497 3) 120557966718410484173042363776655708537684218077847413457563835939136211760505447630477787143114842759783882620585420165391836498261502320355347761469933690974141437423121692724851398009314437207721384869359365273902993095016864979538270048591854440056011302616960730550328310304296295173462331003239838624217118048311823663738534013313679902322192054150640863794710794931897833351444565110765904441061643644631768357490304196637311641845755 :=
  intervalExcluded_join _ 48588254656475539390057255881227197902105075438797634834045232880079147689157317544289124557244465911018045904365098082663767651342656732270979413047174020430943574647921364573014232391999079885764943588258257373635476599464948229149207006979733260976271634300499357241286449014420605049674033065589063801329549992087323701127662116597103201900087048822198353219183648225200917354324909667656201445554010350326923673981839328602321730928635 _ _ midreplayChain718 rw719 (by decide +kernel)
#print axioms midreplayChain719
end Erdos287
