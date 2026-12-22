module

public import CompactPrime
public import MidReplay192

@[expose] public section

namespace Erdos287
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1361 : IsPrimeNat 1361 :=
  primeNatOfCompact 1361 3 11 [2,2,2,2,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8167 : IsPrimeNat 8167 :=
  primeNatOfCompact 8167 3 13 [2,3,1361]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1361 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime677 : IsPrimeNat 677 :=
  primeNatOfCompact 677 2 10 [2,2,13,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110581181 : IsPrimeNat 110581181 :=
  primeNatOfCompact 110581181 2 27 [2,2,5,677,8167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime677 (PrimeFactors.cons smallPrime8167 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw192 : intervalExcluded (runQ 110581181 751 1) 6549044958895851180497229109915138503106087270933171313417592223563294338769328258574344299914266745119300567111919684865414039990014964103763793280690217361761246937168589141063186269700793722020756572206238361115391762143978654269435 :=
  replay_one_prime 110581181 751 1 3 2 779 6 6549044958895851180497229109915138503106087270933171313417592223563294338769328258574344299914266745119300567111919684865414039990014964103763793280690217361761246937168589141063186269700793722020756572206238361115391762143978654269435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110581181.2 (lucasChecks_of_half (110581181) (runP 110581181 751) 3 779 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110581181 751) (runQ 110581181 751 1) 2 779 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain192 : intervalExcluded (runQ 116063459 497 3) 6549044958895851180497229109915138503106087270933171313417592223563294338769328258574344299914266745119300567111919684865414039990014964103763793280690217361761246937168589141063186269700793722020756572206238361115391762143978654269435 :=
  intervalExcluded_join _ 2624339375239558201656361786662347058211806312481665508788602039931477655651019187966208994941218989335460500413023453169805162396070640240870056236313344539984826849345159952133181736497503662162633045526974035164881405927740607037435 _ _ midreplayChain191 rw192 (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1931 : IsPrimeNat 1931 :=
  primeNatOfCompact 1931 2 11 [2,5,193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime193 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1553 : IsPrimeNat 1553 :=
  primeNatOfCompact 1553 3 11 [2,2,2,2,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65974547 : IsPrimeNat 65974547 :=
  primeNatOfCompact 65974547 2 26 [2,11,1553,1931]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1553 (PrimeFactors.cons smallPrime1931 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw193 : intervalExcluded (runQ 65974547 751 3) 15629070716681436122941024667908528529268726136765793618215043978606488922485679343711882802513237305592180856598086052612458434705309279703463368028061879273064858615855626689708181449794054608650393757273377879681367708850233404293130 :=
  replay_one_prime 65974547 751 3 3 3 780 24 15629070716681436122941024667908528529268726136765793618215043978606488922485679343711882802513237305592180856598086052612458434705309279703463368028061879273064858615855626689708181449794054608650393757273377879681367708850233404293130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime65974547.2 (lucasChecks_of_half (65974547) (runP 65974547 751) 3 780 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 65974547 751) (runQ 65974547 751 3) 3 780 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain193 : intervalExcluded (runQ 116063459 497 3) 15629070716681436122941024667908528529268726136765793618215043978606488922485679343711882802513237305592180856598086052612458434705309279703463368028061879273064858615855626689708181449794054608650393757273377879681367708850233404293130 :=
  intervalExcluded_join _ 6549044958895851180497229109915138503106087270933171313417592223563294338769328258574344299914266745119300567111919684865414039990014964103763793280690217361761246937168589141063186269700793722020756572206238361115391762143978654269435 _ _ midreplayChain192 rw193 (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime523 : IsPrimeNat 523 :=
  primeNatOfCompact 523 2 10 [2,3,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82102633 : IsPrimeNat 82102633 :=
  primeNatOfCompact 82102633 5 27 [2,2,2,3,31,211,523]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime211 (PrimeFactors.cons smallPrime523 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw194 : intervalExcluded (runQ 82102633 754 1) 38899482164924692182115925068897882554876200374195513927213531935411043032138051024812874318750708516208339332406429033307628958554712651319539995754783982836494530902485241743004789367325225927386266220483703350802772164173603652239355 :=
  replay_one_prime 82102633 754 1 3 2 782 6 38899482164924692182115925068897882554876200374195513927213531935411043032138051024812874318750708516208339332406429033307628958554712651319539995754783982836494530902485241743004789367325225927386266220483703350802772164173603652239355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82102633.2 (lucasChecks_of_half (82102633) (runP 82102633 754) 3 782 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82102633 754) (runQ 82102633 754 1) 2 782 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain194 : intervalExcluded (runQ 116063459 497 3) 38899482164924692182115925068897882554876200374195513927213531935411043032138051024812874318750708516208339332406429033307628958554712651319539995754783982836494530902485241743004789367325225927386266220483703350802772164173603652239355 :=
  intervalExcluded_join _ 15629070716681436122941024667908528529268726136765793618215043978606488922485679343711882802513237305592180856598086052612458434705309279703463368028061879273064858615855626689708181449794054608650393757273377879681367708850233404293130 _ _ midreplayChain193 rw194 (by decide +kernel)
private theorem smallPrime401 : IsPrimeNat 401 :=
  primeNatOfCompact 401 3 9 [2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10427 : IsPrimeNat 10427 :=
  primeNatOfCompact 10427 2 14 [2,13,401]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime401 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83417 : IsPrimeNat 83417 :=
  primeNatOfCompact 83417 3 17 [2,2,2,10427]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime10427 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime607 : IsPrimeNat 607 :=
  primeNatOfCompact 607 3 10 [2,3,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101268239 : IsPrimeNat 101268239 :=
  primeNatOfCompact 101268239 7 27 [2,607,83417]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime607 (PrimeFactors.cons smallPrime83417 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw195 : intervalExcluded (runQ 101268239 755 1) 95959944594074861031556613430003937563394189195026686588940175793615244203382389263324723989989673813231336473879825522319995021310455058125866478853472330595244760971935240001459772618862290809688138818485160312317778490345851201781755 :=
  replay_one_prime 101268239 755 1 3 2 783 6 95959944594074861031556613430003937563394189195026686588940175793615244203382389263324723989989673813231336473879825522319995021310455058125866478853472330595244760971935240001459772618862290809688138818485160312317778490345851201781755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101268239.2 (lucasChecks_of_half (101268239) (runP 101268239 755) 3 783 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101268239 755) (runQ 101268239 755 1) 2 783 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain195 : intervalExcluded (runQ 116063459 497 3) 95959944594074861031556613430003937563394189195026686588940175793615244203382389263324723989989673813231336473879825522319995021310455058125866478853472330595244760971935240001459772618862290809688138818485160312317778490345851201781755 :=
  intervalExcluded_join _ 38899482164924692182115925068897882554876200374195513927213531935411043032138051024812874318750708516208339332406429033307628958554712651319539995754783982836494530902485241743004789367325225927386266220483703350802772164173603652239355 _ _ midreplayChain194 rw195 (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime254413 : IsPrimeNat 254413 :=
  primeNatOfCompact 254413 2 18 [2,2,3,3,37,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime191 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125171197 : IsPrimeNat 125171197 :=
  primeNatOfCompact 125171197 2 27 [2,2,3,41,254413]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime254413 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw196 : intervalExcluded (runQ 125171197 754 3) 237219907199018824903800214720824138741532062078929935915672213189709857093193555243126206658370419354121894513151295042860259352420854642101938472935513754257867745460371190960771056481999607375630646299911529873245059154577441381416970 :=
  replay_one_prime 125171197 754 3 3 3 784 24 237219907199018824903800214720824138741532062078929935915672213189709857093193555243126206658370419354121894513151295042860259352420854642101938472935513754257867745460371190960771056481999607375630646299911529873245059154577441381416970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125171197.2 (lucasChecks_of_half (125171197) (runP 125171197 754) 3 784 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125171197 754) (runQ 125171197 754 3) 3 784 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain196 : intervalExcluded (runQ 116063459 497 3) 237219907199018824903800214720824138741532062078929935915672213189709857093193555243126206658370419354121894513151295042860259352420854642101938472935513754257867745460371190960771056481999607375630646299911529873245059154577441381416970 :=
  intervalExcluded_join _ 95959944594074861031556613430003937563394189195026686588940175793615244203382389263324723989989673813231336473879825522319995021310455058125866478853472330595244760971935240001459772618862290809688138818485160312317778490345851201781755 _ _ midreplayChain195 rw196 (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1279 : IsPrimeNat 1279 :=
  primeNatOfCompact 1279 3 11 [2,3,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77814361 : IsPrimeNat 77814361 :=
  primeNatOfCompact 77814361 31 27 [2,2,2,3,3,5,13,13,1279]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime1279 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw197 : intervalExcluded (runQ 77814361 756 3) 589883805143157644705118548324299359366121954452005904427005939866918243343416263745151064217274825081141564465514350560461243933072002404803911530311331831213118712462562295299337141513209542932966781929700010893687475866213657000017930 :=
  replay_one_prime 77814361 756 3 3 3 786 24 589883805143157644705118548324299359366121954452005904427005939866918243343416263745151064217274825081141564465514350560461243933072002404803911530311331831213118712462562295299337141513209542932966781929700010893687475866213657000017930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77814361.2 (lucasChecks_of_half (77814361) (runP 77814361 756) 3 786 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77814361 756) (runQ 77814361 756 3) 3 786 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain197 : intervalExcluded (runQ 116063459 497 3) 589883805143157644705118548324299359366121954452005904427005939866918243343416263745151064217274825081141564465514350560461243933072002404803911530311331831213118712462562295299337141513209542932966781929700010893687475866213657000017930 :=
  intervalExcluded_join _ 237219907199018824903800214720824138741532062078929935915672213189709857093193555243126206658370419354121894513151295042860259352420854642101938472935513754257867745460371190960771056481999607375630646299911529873245059154577441381416970 _ _ midreplayChain196 rw197 (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7349 : IsPrimeNat 7349 :=
  primeNatOfCompact 7349 2 13 [2,2,11,167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime167 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14699 : IsPrimeNat 14699 :=
  primeNatOfCompact 14699 2 14 [2,7349]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7349 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29399 : IsPrimeNat 29399 :=
  primeNatOfCompact 29399 13 15 [2,14699]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime14699 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23460403 : IsPrimeNat 23460403 :=
  primeNatOfCompact 23460403 5 25 [2,3,7,19,29399]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime29399 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93841613 : IsPrimeNat 93841613 :=
  primeNatOfCompact 93841613 2 27 [2,2,23460403]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23460403 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw198 : intervalExcluded (runQ 93841613 757 3) 1422761738214662182791920219738634080096951300814222843954320415422870677932385645890696109290562754859792019387972601387580299082991653707897903491457412886016831950543680437184907685366942596002872880796445829025858202528555410883870730 :=
  replay_one_prime 93841613 757 3 3 3 787 24 1422761738214662182791920219738634080096951300814222843954320415422870677932385645890696109290562754859792019387972601387580299082991653707897903491457412886016831950543680437184907685366942596002872880796445829025858202528555410883870730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93841613.2 (lucasChecks_of_half (93841613) (runP 93841613 757) 3 787 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93841613 757) (runQ 93841613 757 3) 3 787 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain198 : intervalExcluded (runQ 116063459 497 3) 1422761738214662182791920219738634080096951300814222843954320415422870677932385645890696109290562754859792019387972601387580299082991653707897903491457412886016831950543680437184907685366942596002872880796445829025858202528555410883870730 :=
  intervalExcluded_join _ 589883805143157644705118548324299359366121954452005904427005939866918243343416263745151064217274825081141564465514350560461243933072002404803911530311331831213118712462562295299337141513209542932966781929700010893687475866213657000017930 _ _ midreplayChain197 rw198 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3917 : IsPrimeNat 3917 :=
  primeNatOfCompact 3917 2 12 [2,2,11,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31337 : IsPrimeNat 31337 :=
  primeNatOfCompact 31337 3 15 [2,2,2,3917]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3917 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117137707 : IsPrimeNat 117137707 :=
  primeNatOfCompact 117137707 2 27 [2,3,7,89,31337]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime31337 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw199 : intervalExcluded (runQ 117137707 758 3) 3551922058752332014409436731807236421961570781355714696162094021250945602789993722707006642695238366030199068466707917848048381541690785205945004485304732211290188673355905119674309546886435323664010222607320233547201997717933148770140170 :=
  replay_one_prime 117137707 758 3 3 3 788 24 3551922058752332014409436731807236421961570781355714696162094021250945602789993722707006642695238366030199068466707917848048381541690785205945004485304732211290188673355905119674309546886435323664010222607320233547201997717933148770140170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117137707.2 (lucasChecks_of_half (117137707) (runP 117137707 758) 3 788 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117137707 758) (runQ 117137707 758 3) 3 788 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain199 : intervalExcluded (runQ 116063459 497 3) 3551922058752332014409436731807236421961570781355714696162094021250945602789993722707006642695238366030199068466707917848048381541690785205945004485304732211290188673355905119674309546886435323664010222607320233547201997717933148770140170 :=
  intervalExcluded_join _ 1422761738214662182791920219738634080096951300814222843954320415422870677932385645890696109290562754859792019387972601387580299082991653707897903491457412886016831950543680437184907685366942596002872880796445829025858202528555410883870730 _ _ midreplayChain198 rw199 (by decide +kernel)
private theorem smallPrime1747 : IsPrimeNat 1747 :=
  primeNatOfCompact 1747 2 11 [2,3,3,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime97 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17471 : IsPrimeNat 17471 :=
  primeNatOfCompact 17471 11 15 [2,5,1747]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1747 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73063723 : IsPrimeNat 73063723 :=
  primeNatOfCompact 73063723 3 27 [2,3,17,41,17471]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime17471 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw200 : intervalExcluded (runQ 73063723 762 1) 8861933738152142995417968834195779889381352640405279677445500983509441686794027085662639563229451619523440880512014189642847048032463482726007732452815130652160838963590548415914120734836171001558109310565540891668233669156924839386152955 :=
  replay_one_prime 73063723 762 1 3 2 790 6 8861933738152142995417968834195779889381352640405279677445500983509441686794027085662639563229451619523440880512014189642847048032463482726007732452815130652160838963590548415914120734836171001558109310565540891668233669156924839386152955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73063723.2 (lucasChecks_of_half (73063723) (runP 73063723 762) 3 790 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73063723 762) (runQ 73063723 762 1) 2 790 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain200 : intervalExcluded (runQ 116063459 497 3) 8861933738152142995417968834195779889381352640405279677445500983509441686794027085662639563229451619523440880512014189642847048032463482726007732452815130652160838963590548415914120734836171001558109310565540891668233669156924839386152955 :=
  intervalExcluded_join _ 3551922058752332014409436731807236421961570781355714696162094021250945602789993722707006642695238366030199068466707917848048381541690785205945004485304732211290188673355905119674309546886435323664010222607320233547201997717933148770140170 _ _ midreplayChain199 rw200 (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime561997 : IsPrimeNat 561997 :=
  primeNatOfCompact 561997 2 20 [2,2,3,3,67,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime233 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89919521 : IsPrimeNat 89919521 :=
  primeNatOfCompact 89919521 6 27 [2,2,2,2,2,5,561997]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime561997 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw201 : intervalExcluded (runQ 89919521 763 1) 21812763000548989907658796756464571285933628532926743808741691195840044872992605131928755317361572246194518509478597215142950425215619215481652626555952853642421705079665829612496108735456486659848840247894120481233086423659608897581219835 :=
  replay_one_prime 89919521 763 1 3 2 791 6 21812763000548989907658796756464571285933628532926743808741691195840044872992605131928755317361572246194518509478597215142950425215619215481652626555952853642421705079665829612496108735456486659848840247894120481233086423659608897581219835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89919521.2 (lucasChecks_of_half (89919521) (runP 89919521 763) 3 791 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89919521 763) (runQ 89919521 763 1) 2 791 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain201 : intervalExcluded (runQ 116063459 497 3) 21812763000548989907658796756464571285933628532926743808741691195840044872992605131928755317361572246194518509478597215142950425215619215481652626555952853642421705079665829612496108735456486659848840247894120481233086423659608897581219835 :=
  intervalExcluded_join _ 8861933738152142995417968834195779889381352640405279677445500983509441686794027085662639563229451619523440880512014189642847048032463482726007732452815130652160838963590548415914120734836171001558109310565540891668233669156924839386152955 _ _ midreplayChain200 rw201 (by decide +kernel)
private theorem smallPrime1069 : IsPrimeNat 1069 :=
  primeNatOfCompact 1069 6 11 [2,2,3,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10691 : IsPrimeNat 10691 :=
  primeNatOfCompact 10691 2 14 [2,5,1069]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1069 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime111742333 : IsPrimeNat 111742333 :=
  primeNatOfCompact 111742333 2 27 [2,2,3,13,67,10691]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime10691 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw202 : intervalExcluded (runQ 111742333 764 1) 54213123018247048114841459565608318294645580583655503931834831917948640071890115811215051044325235837006424223741607039641063235133010087488112468636035703615719863441884007840317591182933183982483332771400936612108238293892848830528880635 :=
  replay_one_prime 111742333 764 1 3 2 792 6 54213123018247048114841459565608318294645580583655503931834831917948640071890115811215051044325235837006424223741607039641063235133010087488112468636035703615719863441884007840317591182933183982483332771400936612108238293892848830528880635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime111742333.2 (lucasChecks_of_half (111742333) (runP 111742333 764) 3 792 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111742333 764) (runQ 111742333 764 1) 2 792 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain202 : intervalExcluded (runQ 116063459 497 3) 54213123018247048114841459565608318294645580583655503931834831917948640071890115811215051044325235837006424223741607039641063235133010087488112468636035703615719863441884007840317591182933183982483332771400936612108238293892848830528880635 :=
  intervalExcluded_join _ 21812763000548989907658796756464571285933628532926743808741691195840044872992605131928755317361572246194518509478597215142950425215619215481652626555952853642421705079665829612496108735456486659848840247894120481233086423659608897581219835 _ _ midreplayChain201 rw202 (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime709 : IsPrimeNat 709 :=
  primeNatOfCompact 709 2 10 [2,2,3,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime889087 : IsPrimeNat 889087 :=
  primeNatOfCompact 889087 5 20 [2,3,11,19,709]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime709 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69348787 : IsPrimeNat 69348787 :=
  primeNatOfCompact 69348787 5 27 [2,3,13,889087]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime889087 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw203 : intervalExcluded (runQ 69348787 766 1) 134581558120760254865804239765943808989331898355380184286879933958730634961243285614854122870945905122110712727785880383570249987415961083471005625754551608813883871978950034573719331358449851274648019937582768912247280120361137416794275835 :=
  replay_one_prime 69348787 766 1 3 2 794 6 134581558120760254865804239765943808989331898355380184286879933958730634961243285614854122870945905122110712727785880383570249987415961083471005625754551608813883871978950034573719331358449851274648019937582768912247280120361137416794275835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69348787.2 (lucasChecks_of_half (69348787) (runP 69348787 766) 3 794 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69348787 766) (runQ 69348787 766 1) 2 794 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain203 : intervalExcluded (runQ 116063459 497 3) 134581558120760254865804239765943808989331898355380184286879933958730634961243285614854122870945905122110712727785880383570249987415961083471005625754551608813883871978950034573719331358449851274648019937582768912247280120361137416794275835 :=
  intervalExcluded_join _ 54213123018247048114841459565608318294645580583655503931834831917948640071890115811215051044325235837006424223741607039641063235133010087488112468636035703615719863441884007840317591182933183982483332771400936612108238293892848830528880635 _ _ midreplayChain202 rw203 (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12641 : IsPrimeNat 12641 :=
  primeNatOfCompact 12641 3 14 [2,2,2,2,2,5,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime79 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime487 : IsPrimeNat 487 :=
  primeNatOfCompact 487 3 9 [2,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86186339 : IsPrimeNat 86186339 :=
  primeNatOfCompact 86186339 2 27 [2,7,487,12641]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime487 (PrimeFactors.cons smallPrime12641 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw204 : intervalExcluded (runQ 86186339 767 1) 334514626516655475562697404241689585039340525888948541719453787719885295598752597517693881777715795649491901933009112506952301724619285870157740106750213691559703367183924602569682863618441931693957281531665935614118393629045185515052072955 :=
  replay_one_prime 86186339 767 1 3 2 795 6 334514626516655475562697404241689585039340525888948541719453787719885295598752597517693881777715795649491901933009112506952301724619285870157740106750213691559703367183924602569682863618441931693957281531665935614118393629045185515052072955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86186339.2 (lucasChecks_of_half (86186339) (runP 86186339 767) 3 795 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86186339 767) (runQ 86186339 767 1) 2 795 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain204 : intervalExcluded (runQ 116063459 497 3) 334514626516655475562697404241689585039340525888948541719453787719885295598752597517693881777715795649491901933009112506952301724619285870157740106750213691559703367183924602569682863618441931693957281531665935614118393629045185515052072955 :=
  intervalExcluded_join _ 134581558120760254865804239765943808989331898355380184286879933958730634961243285614854122870945905122110712727785880383570249987415961083471005625754551608813883871978950034573719331358449851274648019937582768912247280120361137416794275835 _ _ midreplayChain203 rw204 (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1061 : IsPrimeNat 1061 :=
  primeNatOfCompact 1061 2 11 [2,2,5,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime53 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6367 : IsPrimeNat 6367 :=
  primeNatOfCompact 6367 3 13 [2,3,1061]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1061 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime382021 : IsPrimeNat 382021 :=
  primeNatOfCompact 382021 6 19 [2,2,3,5,6367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime6367 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime105437797 : IsPrimeNat 105437797 :=
  primeNatOfCompact 105437797 2 27 [2,2,3,23,382021]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime382021 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw205 : intervalExcluded (runQ 105437797 768 1) 818470437274147058301621320308365932665784153624443912979336537789135205305014054032236162508789175634542507001173872895522291019303144222488906492577376117978340326286631200544390222412857468055008902902991203538567417776623730917805916155 :=
  replay_one_prime 105437797 768 1 3 2 796 6 818470437274147058301621320308365932665784153624443912979336537789135205305014054032236162508789175634542507001173872895522291019303144222488906492577376117978340326286631200544390222412857468055008902902991203538567417776623730917805916155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime105437797.2 (lucasChecks_of_half (105437797) (runP 105437797 768) 3 796 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105437797 768) (runQ 105437797 768 1) 2 796 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain205 : intervalExcluded (runQ 116063459 497 3) 818470437274147058301621320308365932665784153624443912979336537789135205305014054032236162508789175634542507001173872895522291019303144222488906492577376117978340326286631200544390222412857468055008902902991203538567417776623730917805916155 :=
  intervalExcluded_join _ 334514626516655475562697404241689585039340525888948541719453787719885295598752597517693881777715795649491901933009112506952301724619285870157740106750213691559703367183924602569682863618441931693957281531665935614118393629045185515052072955 _ _ midreplayChain204 rw205 (by decide +kernel)
private theorem smallPrime8017 : IsPrimeNat 8017 :=
  primeNatOfCompact 8017 5 13 [2,2,2,2,3,167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime167 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131542937 : IsPrimeNat 131542937 :=
  primeNatOfCompact 131542937 3 27 [2,2,2,7,293,8017]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime293 (PrimeFactors.cons smallPrime8017 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw206 : intervalExcluded (runQ 131542937 767 3) 2042227896068723405116392944651152004884955761657625439671778204777824248280140555168788996872068874443128966783656788435018161649334522502604492200306437629999598510300471698122544968011243594369475467113700962447611664474421739081401630730 :=
  replay_one_prime 131542937 767 3 3 3 797 24 2042227896068723405116392944651152004884955761657625439671778204777824248280140555168788996872068874443128966783656788435018161649334522502604492200306437629999598510300471698122544968011243594369475467113700962447611664474421739081401630730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime131542937.2 (lucasChecks_of_half (131542937) (runP 131542937 767) 3 797 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 131542937 767) (runQ 131542937 767 3) 3 797 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain206 : intervalExcluded (runQ 116063459 497 3) 2042227896068723405116392944651152004884955761657625439671778204777824248280140555168788996872068874443128966783656788435018161649334522502604492200306437629999598510300471698122544968011243594369475467113700962447611664474421739081401630730 :=
  intervalExcluded_join _ 818470437274147058301621320308365932665784153624443912979336537789135205305014054032236162508789175634542507001173872895522291019303144222488906492577376117978340326286631200544390222412857468055008902902991203538567417776623730917805916155 _ _ midreplayChain205 rw206 (by decide +kernel)
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81778943 : IsPrimeNat 81778943 :=
  primeNatOfCompact 81778943 5 27 [2,7,7,17,191,257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime191 (PrimeFactors.cons smallPrime257 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw207 : intervalExcluded (runQ 81778943 769 3) 5078531543069136594685563603805766164148289278051334260425348067670650134993396490550815381421143083498547718035201291970253315705904115662940082269648723001427047553203018049502021137141808328730153110842879402245621892878638109115621048330 :=
  replay_one_prime 81778943 769 3 3 3 799 24 5078531543069136594685563603805766164148289278051334260425348067670650134993396490550815381421143083498547718035201291970253315705904115662940082269648723001427047553203018049502021137141808328730153110842879402245621892878638109115621048330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81778943.2 (lucasChecks_of_half (81778943) (runP 81778943 769) 3 799 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81778943 769) (runQ 81778943 769 3) 3 799 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain207 : intervalExcluded (runQ 116063459 497 3) 5078531543069136594685563603805766164148289278051334260425348067670650134993396490550815381421143083498547718035201291970253315705904115662940082269648723001427047553203018049502021137141808328730153110842879402245621892878638109115621048330 :=
  intervalExcluded_join _ 2042227896068723405116392944651152004884955761657625439671778204777824248280140555168788996872068874443128966783656788435018161649334522502604492200306437629999598510300471698122544968011243594369475467113700962447611664474421739081401630730 _ _ midreplayChain206 rw207 (by decide +kernel)
private theorem smallPrime593 : IsPrimeNat 593 :=
  primeNatOfCompact 593 3 10 [2,2,2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3559 : IsPrimeNat 3559 :=
  primeNatOfCompact 3559 3 12 [2,3,593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime593 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2,2,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4206739 : IsPrimeNat 4206739 :=
  primeNatOfCompact 4206739 2 23 [2,3,197,3559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime197 (PrimeFactors.cons smallPrime3559 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100961737 : IsPrimeNat 100961737 :=
  primeNatOfCompact 100961737 5 27 [2,2,2,3,4206739]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4206739 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw208 : intervalExcluded (runQ 100961737 770 3) 12539593865808472033924905834603657387653895479929073725008979383400012434697714134449363271290902701825075303069645925405539347303069463071425054561212351547657645801388668374451257923853385686084577110434177133647708969538900342370740469770 :=
  replay_one_prime 100961737 770 3 3 3 800 24 12539593865808472033924905834603657387653895479929073725008979383400012434697714134449363271290902701825075303069645925405539347303069463071425054561212351547657645801388668374451257923853385686084577110434177133647708969538900342370740469770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100961737.2 (lucasChecks_of_half (100961737) (runP 100961737 770) 3 800 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100961737 770) (runQ 100961737 770 3) 3 800 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain208 : intervalExcluded (runQ 116063459 497 3) 12539593865808472033924905834603657387653895479929073725008979383400012434697714134449363271290902701825075303069645925405539347303069463071425054561212351547657645801388668374451257923853385686084577110434177133647708969538900342370740469770 :=
  intervalExcluded_join _ 5078531543069136594685563603805766164148289278051334260425348067670650134993396490550815381421143083498547718035201291970253315705904115662940082269648723001427047553203018049502021137141808328730153110842879402245621892878638109115621048330 _ _ midreplayChain207 rw208 (by decide +kernel)
private theorem smallPrime17183 : IsPrimeNat 17183 :=
  primeNatOfCompact 17183 5 15 [2,11,11,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125710829 : IsPrimeNat 125710829 :=
  primeNatOfCompact 125710829 2 27 [2,2,31,59,17183]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime17183 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw209 : intervalExcluded (runQ 125710829 773 1) 31226933827299302004045671999778741061753831867239699316444938555903102217351074461934958891528010830573765372842415221505202758973684782132734697705532462423769029684600986065807288036267204655055131483466948620420373482906121351454355619835 :=
  replay_one_prime 125710829 773 1 3 2 801 6 31226933827299302004045671999778741061753831867239699316444938555903102217351074461934958891528010830573765372842415221505202758973684782132734697705532462423769029684600986065807288036267204655055131483466948620420373482906121351454355619835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125710829.2 (lucasChecks_of_half (125710829) (runP 125710829 773) 3 801 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125710829 773) (runQ 125710829 773 1) 2 801 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain209 : intervalExcluded (runQ 116063459 497 3) 31226933827299302004045671999778741061753831867239699316444938555903102217351074461934958891528010830573765372842415221505202758973684782132734697705532462423769029684600986065807288036267204655055131483466948620420373482906121351454355619835 :=
  intervalExcluded_join _ 12539593865808472033924905834603657387653895479929073725008979383400012434697714134449363271290902701825075303069645925405539347303069463071425054561212351547657645801388668374451257923853385686084577110434177133647708969538900342370740469770 _ _ midreplayChain208 rw209 (by decide +kernel)
private theorem smallPrime14221 : IsPrimeNat 14221 :=
  primeNatOfCompact 14221 2 14 [2,2,3,3,5,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime79 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78471479 : IsPrimeNat 78471479 :=
  primeNatOfCompact 78471479 7 27 [2,31,89,14221]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime14221 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw210 : intervalExcluded (runQ 78471479 773 3) 77970170161340891449379523712202247393463725246442559149036344372395813623461771149951303750368349883466023039460848877661155720850287827908555627886951212736178217828650001232345360515756146623704501830852312838105500328409243426502328975370 :=
  replay_one_prime 78471479 773 3 3 3 803 24 77970170161340891449379523712202247393463725246442559149036344372395813623461771149951303750368349883466023039460848877661155720850287827908555627886951212736178217828650001232345360515756146623704501830852312838105500328409243426502328975370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78471479.2 (lucasChecks_of_half (78471479) (runP 78471479 773) 3 803 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78471479 773) (runQ 78471479 773 3) 3 803 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain210 : intervalExcluded (runQ 116063459 497 3) 77970170161340891449379523712202247393463725246442559149036344372395813623461771149951303750368349883466023039460848877661155720850287827908555627886951212736178217828650001232345360515756146623704501830852312838105500328409243426502328975370 :=
  intervalExcluded_join _ 31226933827299302004045671999778741061753831867239699316444938555903102217351074461934958891528010830573765372842415221505202758973684782132734697705532462423769029684600986065807288036267204655055131483466948620420373482906121351454355619835 _ _ midreplayChain209 rw210 (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2417 : IsPrimeNat 2417 :=
  primeNatOfCompact 2417 3 12 [2,2,2,2,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime151 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14503 : IsPrimeNat 14503 :=
  primeNatOfCompact 14503 3 14 [2,3,2417]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2417 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97547179 : IsPrimeNat 97547179 :=
  primeNatOfCompact 97547179 2 27 [2,3,19,59,14503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime14503 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw211 : intervalExcluded (runQ 97547179 774 3) 193848013120506593694562424100326619578369089656677719315807363895861758649367727350247487197751242639815398148629554668165789469793402490872309707962706341065473135543483588440121371283189326788469188485665684547188801205592040740804592926730 :=
  replay_one_prime 97547179 774 3 3 3 804 24 193848013120506593694562424100326619578369089656677719315807363895861758649367727350247487197751242639815398148629554668165789469793402490872309707962706341065473135543483588440121371283189326788469188485665684547188801205592040740804592926730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97547179.2 (lucasChecks_of_half (97547179) (runP 97547179 774) 3 804 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97547179 774) (runQ 97547179 774 3) 3 804 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain211 : intervalExcluded (runQ 116063459 497 3) 193848013120506593694562424100326619578369089656677719315807363895861758649367727350247487197751242639815398148629554668165789469793402490872309707962706341065473135543483588440121371283189326788469188485665684547188801205592040740804592926730 :=
  intervalExcluded_join _ 77970170161340891449379523712202247393463725246442559149036344372395813623461771149951303750368349883466023039460848877661155720850287827908555627886951212736178217828650001232345360515756146623704501830852312838105500328409243426502328975370 _ _ midreplayChain210 rw211 (by decide +kernel)
private theorem smallPrime1483 : IsPrimeNat 1483 :=
  primeNatOfCompact 1483 2 11 [2,3,13,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12190261 : IsPrimeNat 12190261 :=
  primeNatOfCompact 12190261 6 24 [2,2,3,5,137,1483]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime137 (PrimeFactors.cons smallPrime1483 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121902611 : IsPrimeNat 121902611 :=
  primeNatOfCompact 121902611 6 27 [2,5,12190261]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime12190261 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw212 : intervalExcluded (runQ 121902611 777 1) 484495383235060265844967100490299998924764623912744981997317446400632056707857424828887777176927890580783060724339527764645009718715113108729432780445683490286022462486743024449742668956550744391011835810316626776150391328520480681916062760955 :=
  replay_one_prime 121902611 777 1 3 2 805 6 484495383235060265844967100490299998924764623912744981997317446400632056707857424828887777176927890580783060724339527764645009718715113108729432780445683490286022462486743024449742668956550744391011835810316626776150391328520480681916062760955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121902611.2 (lucasChecks_of_half (121902611) (runP 121902611 777) 3 805 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121902611 777) (runQ 121902611 777 1) 2 805 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain212 : intervalExcluded (runQ 116063459 497 3) 484495383235060265844967100490299998924764623912744981997317446400632056707857424828887777176927890580783060724339527764645009718715113108729432780445683490286022462486743024449742668956550744391011835810316626776150391328520480681916062760955 :=
  intervalExcluded_join _ 193848013120506593694562424100326619578369089656677719315807363895861758649367727350247487197751242639815398148629554668165789469793402490872309707962706341065473135543483588440121371283189326788469188485665684547188801205592040740804592926730 _ _ midreplayChain211 rw212 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime241817 : IsPrimeNat 241817 :=
  primeNatOfCompact 241817 3 18 [2,2,2,167,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime167 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime18861727 : IsPrimeNat 18861727 :=
  primeNatOfCompact 18861727 5 25 [2,3,13,241817]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime241817 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75446909 : IsPrimeNat 75446909 :=
  primeNatOfCompact 75446909 2 27 [2,2,18861727]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime18861727 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw213 : intervalExcluded (runQ 75446909 779 1) 1199438758202011521696480838747105077235033609797384720396456401502371899972529996622941462537827199130633772272875055526485662084859355002298240211045273238139646432977328588049504869692479645606636937228650493846015552361787355338755759144955 :=
  replay_one_prime 75446909 779 1 3 2 807 6 1199438758202011521696480838747105077235033609797384720396456401502371899972529996622941462537827199130633772272875055526485662084859355002298240211045273238139646432977328588049504869692479645606636937228650493846015552361787355338755759144955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75446909.2 (lucasChecks_of_half (75446909) (runP 75446909 779) 3 807 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75446909 779) (runQ 75446909 779 1) 2 807 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain213 : intervalExcluded (runQ 116063459 497 3) 1199438758202011521696480838747105077235033609797384720396456401502371899972529996622941462537827199130633772272875055526485662084859355002298240211045273238139646432977328588049504869692479645606636937228650493846015552361787355338755759144955 :=
  intervalExcluded_join _ 484495383235060265844967100490299998924764623912744981997317446400632056707857424828887777176927890580783060724339527764645009718715113108729432780445683490286022462486743024449742668956550744391011835810316626776150391328520480681916062760955 _ _ midreplayChain212 rw213 (by decide +kernel)
private theorem smallPrime19699 : IsPrimeNat 19699 :=
  primeNatOfCompact 19699 7 15 [2,3,7,7,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime67 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91836739 : IsPrimeNat 91836739 :=
  primeNatOfCompact 91836739 2 27 [2,3,3,7,37,19699]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime19699 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw214 : intervalExcluded (runQ 91836739 778 3) 2920001512148953415521172590556863661137095047305125872012525869539666258791631727935519704521353263489191867325126951297537486555729524639754503035268672850592608241051198491324300583266499717738978891024600059508273201018488349887086010040330 :=
  replay_one_prime 91836739 778 3 3 3 808 24 2920001512148953415521172590556863661137095047305125872012525869539666258791631727935519704521353263489191867325126951297537486555729524639754503035268672850592608241051198491324300583266499717738978891024600059508273201018488349887086010040330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91836739.2 (lucasChecks_of_half (91836739) (runP 91836739 778) 3 808 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91836739 778) (runQ 91836739 778 3) 3 808 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain214 : intervalExcluded (runQ 116063459 497 3) 2920001512148953415521172590556863661137095047305125872012525869539666258791631727935519704521353263489191867325126951297537486555729524639754503035268672850592608241051198491324300583266499717738978891024600059508273201018488349887086010040330 :=
  intervalExcluded_join _ 1199438758202011521696480838747105077235033609797384720396456401502371899972529996622941462537827199130633772272875055526485662084859355002298240211045273238139646432977328588049504869692479645606636937228650493846015552361787355338755759144955 _ _ midreplayChain213 rw214 (by decide +kernel)
private theorem smallPrime10499 : IsPrimeNat 10499 :=
  primeNatOfCompact 10499 2 14 [2,29,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1385869 : IsPrimeNat 1385869 :=
  primeNatOfCompact 1385869 2 21 [2,2,3,11,10499]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime10499 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113641259 : IsPrimeNat 113641259 :=
  primeNatOfCompact 113641259 2 27 [2,41,1385869]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime1385869 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw215 : intervalExcluded (runQ 113641259 781 1) 7226577331377388338498739471730883160887689027773929587133452192472936655316144189896331794645159977787767413984252839820103881778482505645877151100655988797695939456361438966446622099176220977249686414724707303337395015293413202705313001635835 :=
  replay_one_prime 113641259 781 1 3 2 809 6 7226577331377388338498739471730883160887689027773929587133452192472936655316144189896331794645159977787767413984252839820103881778482505645877151100655988797695939456361438966446622099176220977249686414724707303337395015293413202705313001635835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113641259.2 (lucasChecks_of_half (113641259) (runP 113641259 781) 3 809 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113641259 781) (runQ 113641259 781 1) 2 809 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain215 : intervalExcluded (runQ 116063459 497 3) 7226577331377388338498739471730883160887689027773929587133452192472936655316144189896331794645159977787767413984252839820103881778482505645877151100655988797695939456361438966446622099176220977249686414724707303337395015293413202705313001635835 :=
  intervalExcluded_join _ 2920001512148953415521172590556863661137095047305125872012525869539666258791631727935519704521353263489191867325126951297537486555729524639754503035268672850592608241051198491324300583266499717738978891024600059508273201018488349887086010040330 _ _ midreplayChain214 rw215 (by decide +kernel)
private theorem smallPrime154841 : IsPrimeNat 154841 :=
  primeNatOfCompact 154841 15 18 [2,2,2,5,7,7,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime79 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70917179 : IsPrimeNat 70917179 :=
  primeNatOfCompact 70917179 2 27 [2,229,154841]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime229 (PrimeFactors.cons smallPrime154841 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw216 : intervalExcluded (runQ 70917179 781 3) 18038817333645786706880031957094191677294178575722387449584279104881993658332007712258385075590971818726898325119342854967160643043543972044772243736415055908108083385452350748105319507332660423523500005113470400865071010636048008486634819420170 :=
  replay_one_prime 70917179 781 3 3 3 811 24 18038817333645786706880031957094191677294178575722387449584279104881993658332007712258385075590971818726898325119342854967160643043543972044772243736415055908108083385452350748105319507332660423523500005113470400865071010636048008486634819420170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70917179.2 (lucasChecks_of_half (70917179) (runP 70917179 781) 3 811 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70917179 781) (runQ 70917179 781 3) 3 811 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain216 : intervalExcluded (runQ 116063459 497 3) 18038817333645786706880031957094191677294178575722387449584279104881993658332007712258385075590971818726898325119342854967160643043543972044772243736415055908108083385452350748105319507332660423523500005113470400865071010636048008486634819420170 :=
  intervalExcluded_join _ 7226577331377388338498739471730883160887689027773929587133452192472936655316144189896331794645159977787767413984252839820103881778482505645877151100655988797695939456361438966446622099176220977249686414724707303337395015293413202705313001635835 _ _ midreplayChain215 rw216 (by decide +kernel)
private theorem smallPrime29137 : IsPrimeNat 29137 :=
  primeNatOfCompact 29137 5 15 [2,2,2,2,3,607]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime607 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime251 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87935467 : IsPrimeNat 87935467 :=
  primeNatOfCompact 87935467 3 27 [2,3,503,29137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime503 (PrimeFactors.cons smallPrime29137 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw217 : intervalExcluded (runQ 87935467 784 1) 44735333489839946020748730660084539125008818792342064332088915689839836754828150714371836936376795469080605975059646540217019653589276034704989947826308286941605316787197456607303588205659094778571402520795572189659355268726717081081078989455355 :=
  replay_one_prime 87935467 784 1 3 2 812 6 44735333489839946020748730660084539125008818792342064332088915689839836754828150714371836936376795469080605975059646540217019653589276034704989947826308286941605316787197456607303588205659094778571402520795572189659355268726717081081078989455355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87935467.2 (lucasChecks_of_half (87935467) (runP 87935467 784) 3 812 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87935467 784) (runQ 87935467 784 1) 2 812 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain217 : intervalExcluded (runQ 116063459 497 3) 44735333489839946020748730660084539125008818792342064332088915689839836754828150714371836936376795469080605975059646540217019653589276034704989947826308286941605316787197456607303588205659094778571402520795572189659355268726717081081078989455355 :=
  intervalExcluded_join _ 18038817333645786706880031957094191677294178575722387449584279104881993658332007712258385075590971818726898325119342854967160643043543972044772243736415055908108083385452350748105319507332660423523500005113470400865071010636048008486634819420170 _ _ midreplayChain216 rw217 (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime36097 : IsPrimeNat 36097 :=
  primeNatOfCompact 36097 5 16 [2,2,2,2,2,2,2,2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108651971 : IsPrimeNat 108651971 :=
  primeNatOfCompact 108651971 2 27 [2,5,7,43,36097]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime36097 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw218 : intervalExcluded (runQ 108651971 785 1) 110548845030035915080497758247336451913283716436504624371648796428269902466778787708071377161798445361744138961918686100976980155418110547676094365121539890834695392542997269271806058729800434260901609770692578603790772352102081205046105981583355 :=
  replay_one_prime 108651971 785 1 3 2 813 6 110548845030035915080497758247336451913283716436504624371648796428269902466778787708071377161798445361744138961918686100976980155418110547676094365121539890834695392542997269271806058729800434260901609770692578603790772352102081205046105981583355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108651971.2 (lucasChecks_of_half (108651971) (runP 108651971 785) 3 813 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108651971 785) (runQ 108651971 785 1) 2 813 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain218 : intervalExcluded (runQ 116063459 497 3) 110548845030035915080497758247336451913283716436504624371648796428269902466778787708071377161798445361744138961918686100976980155418110547676094365121539890834695392542997269271806058729800434260901609770692578603790772352102081205046105981583355 :=
  intervalExcluded_join _ 44735333489839946020748730660084539125008818792342064332088915689839836754828150714371836936376795469080605975059646540217019653589276034704989947826308286941605316787197456607303588205659094778571402520795572189659355268726717081081078989455355 _ _ midreplayChain217 rw218 (by decide +kernel)
private theorem smallPrime2917 : IsPrimeNat 2917 :=
  primeNatOfCompact 2917 5 12 [2,2,3,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime66799301 : IsPrimeNat 66799301 :=
  primeNatOfCompact 66799301 2 26 [2,2,5,5,229,2917]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime229 (PrimeFactors.cons smallPrime2917 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw219 : intervalExcluded (runQ 66799301 787 1) 271862001449148976129392405886095157891888215176169046810709170435563515883904167390633348106147105349840386181417136018036071944716075047565967413519176555071383243283928278936253212772941482235041246051837735612574558573651458385133852835184635 :=
  replay_one_prime 66799301 787 1 3 2 814 6 271862001449148976129392405886095157891888215176169046810709170435563515883904167390633348106147105349840386181417136018036071944716075047565967413519176555071383243283928278936253212772941482235041246051837735612574558573651458385133852835184635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime66799301.2 (lucasChecks_of_half (66799301) (runP 66799301 787) 3 814 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 66799301 787) (runQ 66799301 787 1) 2 814 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain219 : intervalExcluded (runQ 116063459 497 3) 271862001449148976129392405886095157891888215176169046810709170435563515883904167390633348106147105349840386181417136018036071944716075047565967413519176555071383243283928278936253212772941482235041246051837735612574558573651458385133852835184635 :=
  intervalExcluded_join _ 110548845030035915080497758247336451913283716436504624371648796428269902466778787708071377161798445361744138961918686100976980155418110547676094365121539890834695392542997269271806058729800434260901609770692578603790772352102081205046105981583355 _ _ midreplayChain218 rw219 (by decide +kernel)
private theorem smallPrime31489 : IsPrimeNat 31489 :=
  primeNatOfCompact 31489 7 15 [2,2,2,2,2,2,2,2,3,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6927581 : IsPrimeNat 6927581 :=
  primeNatOfCompact 6927581 2 23 [2,2,5,11,31489]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime31489 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83130973 : IsPrimeNat 83130973 :=
  primeNatOfCompact 83130973 2 27 [2,2,3,6927581]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6927581 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw220 : intervalExcluded (runQ 83130973 788 1) 676658359110529147830159617991272622632422340312462229922340060364740310043960144850564269057597358656963691819378799668957141029432314791592808816132447289586822876188140743873536477640406850672320462737227726367677832116031809926429796665917435 :=
  replay_one_prime 83130973 788 1 3 2 816 6 676658359110529147830159617991272622632422340312462229922340060364740310043960144850564269057597358656963691819378799668957141029432314791592808816132447289586822876188140743873536477640406850672320462737227726367677832116031809926429796665917435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83130973.2 (lucasChecks_of_half (83130973) (runP 83130973 788) 3 816 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83130973 788) (runQ 83130973 788 1) 2 816 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain220 : intervalExcluded (runQ 116063459 497 3) 676658359110529147830159617991272622632422340312462229922340060364740310043960144850564269057597358656963691819378799668957141029432314791592808816132447289586822876188140743873536477640406850672320462737227726367677832116031809926429796665917435 :=
  intervalExcluded_join _ 271862001449148976129392405886095157891888215176169046810709170435563515883904167390633348106147105349840386181417136018036071944716075047565967413519176555071383243283928278936253212772941482235041246051837735612574558573651458385133852835184635 _ _ midreplayChain219 rw220 (by decide +kernel)
private theorem smallPrime1759 : IsPrimeNat 1759 :=
  primeNatOfCompact 1759 6 11 [2,3,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime293 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime733 : IsPrimeNat 733 :=
  primeNatOfCompact 733 6 10 [2,2,3,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12893471 : IsPrimeNat 12893471 :=
  primeNatOfCompact 12893471 13 24 [2,5,733,1759]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime733 (PrimeFactors.cons smallPrime1759 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103147769 : IsPrimeNat 103147769 :=
  primeNatOfCompact 103147769 3 27 [2,2,2,12893471]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime12893471 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw221 : intervalExcluded (runQ 103147769 789 1) 1679176788113665071817507910311407818968106423318039160043379270586626942172390568946006267589503614874293390627641857427817370880629692792324184292359795823175983071363063246921353989414423211410409109114906503494634715595719788506343782628720635 :=
  replay_one_prime 103147769 789 1 3 2 817 6 1679176788113665071817507910311407818968106423318039160043379270586626942172390568946006267589503614874293390627641857427817370880629692792324184292359795823175983071363063246921353989414423211410409109114906503494634715595719788506343782628720635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103147769.2 (lucasChecks_of_half (103147769) (runP 103147769 789) 3 817 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103147769 789) (runQ 103147769 789 1) 2 817 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain221 : intervalExcluded (runQ 116063459 497 3) 1679176788113665071817507910311407818968106423318039160043379270586626942172390568946006267589503614874293390627641857427817370880629692792324184292359795823175983071363063246921353989414423211410409109114906503494634715595719788506343782628720635 :=
  intervalExcluded_join _ 676658359110529147830159617991272622632422340312462229922340060364740310043960144850564269057597358656963691819378799668957141029432314791592808816132447289586822876188140743873536477640406850672320462737227726367677832116031809926429796665917435 _ _ midreplayChain220 rw221 (by decide +kernel)
private theorem smallPrime340481 : IsPrimeNat 340481 :=
  primeNatOfCompact 340481 6 19 [2,2,2,2,2,2,2,2,2,5,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126658933 : IsPrimeNat 126658933 :=
  primeNatOfCompact 126658933 2 27 [2,2,3,31,340481]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime340481 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw222 : intervalExcluded (runQ 126658933 790 1) 4123845670396301072023650315482879946309987967028335041610267927885487325753166634597091255831214533774762108249754155476605077412887665213458407860777905745325944704531776086530271560493453596028351187197749902421858572667961975584739350764584955 :=
  replay_one_prime 126658933 790 1 3 2 818 6 4123845670396301072023650315482879946309987967028335041610267927885487325753166634597091255831214533774762108249754155476605077412887665213458407860777905745325944704531776086530271560493453596028351187197749902421858572667961975584739350764584955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126658933.2 (lucasChecks_of_half (126658933) (runP 126658933 790) 3 818 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126658933 790) (runQ 126658933 790 1) 2 818 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain222 : intervalExcluded (runQ 116063459 497 3) 4123845670396301072023650315482879946309987967028335041610267927885487325753166634597091255831214533774762108249754155476605077412887665213458407860777905745325944704531776086530271560493453596028351187197749902421858572667961975584739350764584955 :=
  intervalExcluded_join _ 1679176788113665071817507910311407818968106423318039160043379270586626942172390568946006267589503614874293390627641857427817370880629692792324184292359795823175983071363063246921353989414423211410409109114906503494634715595719788506343782628720635 _ _ midreplayChain221 rw222 (by decide +kernel)
private theorem smallPrime721057 : IsPrimeNat 721057 :=
  primeNatOfCompact 721057 11 20 [2,2,2,2,2,3,7,29,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12979027 : IsPrimeNat 12979027 :=
  primeNatOfCompact 12979027 2 24 [2,3,3,721057]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime721057 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77874163 : IsPrimeNat 77874163 :=
  primeNatOfCompact 77874163 2 27 [2,3,12979027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime12979027 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw223 : intervalExcluded (runQ 77874163 792 1) 10141914899071061155389473698563849946481871956789757218275943855924530339763282113509524789142971892591099901467352478439479242575928926908686017352465773221384996383940621689650913826540179863035731493903587175629654459536374454204126684501770235 :=
  replay_one_prime 77874163 792 1 3 2 820 6 10141914899071061155389473698563849946481871956789757218275943855924530339763282113509524789142971892591099901467352478439479242575928926908686017352465773221384996383940621689650913826540179863035731493903587175629654459536374454204126684501770235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77874163.2 (lucasChecks_of_half (77874163) (runP 77874163 792) 3 820 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77874163 792) (runQ 77874163 792 1) 2 820 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain223 : intervalExcluded (runQ 116063459 497 3) 10141914899071061155389473698563849946481871956789757218275943855924530339763282113509524789142971892591099901467352478439479242575928926908686017352465773221384996383940621689650913826540179863035731493903587175629654459536374454204126684501770235 :=
  intervalExcluded_join _ 4123845670396301072023650315482879946309987967028335041610267927885487325753166634597091255831214533774762108249754155476605077412887665213458407860777905745325944704531776086530271560493453596028351187197749902421858572667961975584739350764584955 _ _ midreplayChain222 rw223 (by decide +kernel)
private theorem smallPrime1889 : IsPrimeNat 1889 :=
  primeNatOfCompact 1889 3 11 [2,2,2,2,2,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime421 : IsPrimeNat 421 :=
  primeNatOfCompact 421 2 9 [2,2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97022819 : IsPrimeNat 97022819 :=
  primeNatOfCompact 97022819 2 27 [2,61,421,1889]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime421 (PrimeFactors.cons smallPrime1889 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw224 : intervalExcluded (runQ 97022819 793 1) 25271467086355068358610384837420877918152914199406250713544886326098369360704690292336678556481736492165025947077845932670505800664629834476055247988197212956330161352096341502700318856127038362614839719448601765179477451594323590648949186483978235 :=
  replay_one_prime 97022819 793 1 3 2 821 6 25271467086355068358610384837420877918152914199406250713544886326098369360704690292336678556481736492165025947077845932670505800664629834476055247988197212956330161352096341502700318856127038362614839719448601765179477451594323590648949186483978235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97022819.2 (lucasChecks_of_half (97022819) (runP 97022819 793) 3 821 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97022819 793) (runQ 97022819 793 1) 2 821 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain224 : intervalExcluded (runQ 116063459 497 3) 25271467086355068358610384837420877918152914199406250713544886326098369360704690292336678556481736492165025947077845932670505800664629834476055247988197212956330161352096341502700318856127038362614839719448601765179477451594323590648949186483978235 :=
  intervalExcluded_join _ 10141914899071061155389473698563849946481871956789757218275943855924530339763282113509524789142971892591099901467352478439479242575928926908686017352465773221384996383940621689650913826540179863035731493903587175629654459536374454204126684501770235 _ _ midreplayChain223 rw224 (by decide +kernel)
private theorem smallPrime1171 : IsPrimeNat 1171 :=
  primeNatOfCompact 1171 2 11 [2,3,3,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7027 : IsPrimeNat 7027 :=
  primeNatOfCompact 7027 2 13 [2,3,1171]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1171 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121047103 : IsPrimeNat 121047103 :=
  primeNatOfCompact 121047103 3 27 [2,3,3,3,11,29,7027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime7027 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw225 : intervalExcluded (runQ 121047103 794 1) 63058111707991742729651097651263323192229270824334447939845807824621564626714562857621732056751228281379014328858133170302911539091621653060730190429075263645716819322551844547014043669674281341266529327468541211437322194674957896092736473016565755 :=
  replay_one_prime 121047103 794 1 3 2 822 6 63058111707991742729651097651263323192229270824334447939845807824621564626714562857621732056751228281379014328858133170302911539091621653060730190429075263645716819322551844547014043669674281341266529327468541211437322194674957896092736473016565755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121047103.2 (lucasChecks_of_half (121047103) (runP 121047103 794) 3 822 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121047103 794) (runQ 121047103 794 1) 2 822 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain225 : intervalExcluded (runQ 116063459 497 3) 63058111707991742729651097651263323192229270824334447939845807824621564626714562857621732056751228281379014328858133170302911539091621653060730190429075263645716819322551844547014043669674281341266529327468541211437322194674957896092736473016565755 :=
  intervalExcluded_join _ 25271467086355068358610384837420877918152914199406250713544886326098369360704690292336678556481736492165025947077845932670505800664629834476055247988197212956330161352096341502700318856127038362614839719448601765179477451594323590648949186483978235 _ _ midreplayChain224 rw225 (by decide +kernel)
private theorem smallPrime271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1627 : IsPrimeNat 1627 :=
  primeNatOfCompact 1627 3 11 [2,3,271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime271 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72590233 : IsPrimeNat 72590233 :=
  primeNatOfCompact 72590233 10 27 [2,2,2,3,11,13,13,1627]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime1627 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw226 : intervalExcluded (runQ 72590233 796 1) 151260225415659838362969469404351044233688981670500272803051789651256751285580726118754196235927790324118445410202027248097528751301034412811137418906454733165452571521449482363820929584868499221169791365672740031071622854370221580356583343721021435 :=
  replay_one_prime 72590233 796 1 3 2 824 6 151260225415659838362969469404351044233688981670500272803051789651256751285580726118754196235927790324118445410202027248097528751301034412811137418906454733165452571521449482363820929584868499221169791365672740031071622854370221580356583343721021435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72590233.2 (lucasChecks_of_half (72590233) (runP 72590233 796) 3 824 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72590233 796) (runQ 72590233 796 1) 2 824 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain226 : intervalExcluded (runQ 116063459 497 3) 151260225415659838362969469404351044233688981670500272803051789651256751285580726118754196235927790324118445410202027248097528751301034412811137418906454733165452571521449482363820929584868499221169791365672740031071622854370221580356583343721021435 :=
  intervalExcluded_join _ 63058111707991742729651097651263323192229270824334447939845807824621564626714562857621732056751228281379014328858133170302911539091621653060730190429075263645716819322551844547014043669674281341266529327468541211437322194674957896092736473016565755 _ _ midreplayChain225 rw226 (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9203 : IsPrimeNat 9203 :=
  primeNatOfCompact 9203 2 14 [2,43,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime55219 : IsPrimeNat 55219 :=
  primeNatOfCompact 55219 2 16 [2,3,9203]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime9203 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime821 : IsPrimeNat 821 :=
  primeNatOfCompact 821 2 10 [2,2,5,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90669599 : IsPrimeNat 90669599 :=
  primeNatOfCompact 90669599 11 27 [2,821,55219]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime821 (PrimeFactors.cons smallPrime55219 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw227 : intervalExcluded (runQ 90669599 797 1) 377866371722143001380785159902580228276711613772685090139972735558289211858745209408992235974194548780244291924132777465312074277855962206231967667224412109760374658485216446810005852805769704365469588561293354819470315916605017323255531878104432635 :=
  replay_one_prime 90669599 797 1 3 2 825 6 377866371722143001380785159902580228276711613772685090139972735558289211858745209408992235974194548780244291924132777465312074277855962206231967667224412109760374658485216446810005852805769704365469588561293354819470315916605017323255531878104432635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90669599.2 (lucasChecks_of_half (90669599) (runP 90669599 797) 3 825 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90669599 797) (runQ 90669599 797 1) 2 825 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain227 : intervalExcluded (runQ 116063459 497 3) 377866371722143001380785159902580228276711613772685090139972735558289211858745209408992235974194548780244291924132777465312074277855962206231967667224412109760374658485216446810005852805769704365469588561293354819470315916605017323255531878104432635 :=
  intervalExcluded_join _ 151260225415659838362969469404351044233688981670500272803051789651256751285580726118754196235927790324118445410202027248097528751301034412811137418906454733165452571521449482363820929584868499221169791365672740031071622854370221580356583343721021435 _ _ midreplayChain226 rw227 (by decide +kernel)
private theorem smallPrime9109 : IsPrimeNat 9109 :=
  primeNatOfCompact 9109 10 14 [2,2,3,3,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109581271 : IsPrimeNat 109581271 :=
  primeNatOfCompact 109581271 3 27 [2,3,5,401,9109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime401 (PrimeFactors.cons smallPrime9109 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw228 : intervalExcluded (runQ 109581271 796 3) 913361870751648277060565643398576795162228484934006099669367243320977440764231735759601805389790283656392242333430973427136377012406628014024042122549943586170119943135536597036109906428397468431781771228382453196280988623609282826085048440187781130 :=
  replay_one_prime 109581271 796 3 3 3 826 24 913361870751648277060565643398576795162228484934006099669367243320977440764231735759601805389790283656392242333430973427136377012406628014024042122549943586170119943135536597036109906428397468431781771228382453196280988623609282826085048440187781130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109581271.2 (lucasChecks_of_half (109581271) (runP 109581271 796) 3 826 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109581271 796) (runQ 109581271 796 3) 3 826 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain228 : intervalExcluded (runQ 116063459 497 3) 913361870751648277060565643398576795162228484934006099669367243320977440764231735759601805389790283656392242333430973427136377012406628014024042122549943586170119943135536597036109906428397468431781771228382453196280988623609282826085048440187781130 :=
  intervalExcluded_join _ 377866371722143001380785159902580228276711613772685090139972735558289211858745209408992235974194548780244291924132777465312074277855962206231967667224412109760374658485216446810005852805769704365469588561293354819470315916605017323255531878104432635 _ _ midreplayChain227 rw228 (by decide +kernel)
private theorem smallPrime1013 : IsPrimeNat 1013 :=
  primeNatOfCompact 1013 3 10 [2,2,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2027 : IsPrimeNat 2027 :=
  primeNatOfCompact 2027 2 11 [2,1013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1013 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2825639 : IsPrimeNat 2825639 :=
  primeNatOfCompact 2825639 11 22 [2,17,41,2027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime2027 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67815337 : IsPrimeNat 67815337 :=
  primeNatOfCompact 67815337 5 27 [2,2,2,3,2825639]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2825639 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw229 : intervalExcluded (runQ 67815337 800 1) 2260968229433055990538077570489077852886247117057039661791611385218303748815759317361170137123780739702638861271367725939199896743501310905754365365699024375328343226614235967525399280082460101841605481152327938535866129539717774260138667332400578555 :=
  replay_one_prime 67815337 800 1 3 2 828 6 2260968229433055990538077570489077852886247117057039661791611385218303748815759317361170137123780739702638861271367725939199896743501310905754365365699024375328343226614235967525399280082460101841605481152327938535866129539717774260138667332400578555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67815337.2 (lucasChecks_of_half (67815337) (runP 67815337 800) 3 828 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67815337 800) (runQ 67815337 800 1) 2 828 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain229 : intervalExcluded (runQ 116063459 497 3) 2260968229433055990538077570489077852886247117057039661791611385218303748815759317361170137123780739702638861271367725939199896743501310905754365365699024375328343226614235967525399280082460101841605481152327938535866129539717774260138667332400578555 :=
  intervalExcluded_join _ 913361870751648277060565643398576795162228484934006099669367243320977440764231735759601805389790283656392242333430973427136377012406628014024042122549943586170119943135536597036109906428397468431781771228382453196280988623609282826085048440187781130 _ _ midreplayChain228 rw229 (by decide +kernel)
private theorem smallPrime1429 : IsPrimeNat 1429 :=
  primeNatOfCompact 1429 6 11 [2,2,3,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83567921 : IsPrimeNat 83567921 :=
  primeNatOfCompact 83567921 6 27 [2,2,2,2,5,17,43,1429]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime1429 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw230 : intervalExcluded (runQ 83567921 801 1) 5572321033537634644678174021387026046124271890433883501912498015091299345310020893599693959692901801160161980770090921563560401514161164256059635898760546711565064870873783870144924076138938873852421948802074968193643758784267379565395409026112552955 :=
  replay_one_prime 83567921 801 1 3 2 829 6 5572321033537634644678174021387026046124271890433883501912498015091299345310020893599693959692901801160161980770090921563560401514161164256059635898760546711565064870873783870144924076138938873852421948802074968193643758784267379565395409026112552955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83567921.2 (lucasChecks_of_half (83567921) (runP 83567921 801) 3 829 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83567921 801) (runQ 83567921 801 1) 2 829 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain230 : intervalExcluded (runQ 116063459 497 3) 5572321033537634644678174021387026046124271890433883501912498015091299345310020893599693959692901801160161980770090921563560401514161164256059635898760546711565064870873783870144924076138938873852421948802074968193643758784267379565395409026112552955 :=
  intervalExcluded_join _ 2260968229433055990538077570489077852886247117057039661791611385218303748815759317361170137123780739702638861271367725939199896743501310905754365365699024375328343226614235967525399280082460101841605481152327938535866129539717774260138667332400578555 _ _ midreplayChain229 rw230 (by decide +kernel)
private theorem smallPrime1187 : IsPrimeNat 1187 :=
  primeNatOfCompact 1187 2 11 [2,593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime593 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23741 : IsPrimeNat 23741 :=
  primeNatOfCompact 23741 2 15 [2,2,5,1187]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1187 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2896403 : IsPrimeNat 2896403 :=
  primeNatOfCompact 2896403 2 22 [2,61,23741]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime23741 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5792807 : IsPrimeNat 5792807 :=
  primeNatOfCompact 5792807 5 23 [2,2896403]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2896403 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104270527 : IsPrimeNat 104270527 :=
  primeNatOfCompact 104270527 3 27 [2,3,3,5792807]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5792807 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw231 : intervalExcluded (runQ 104270527 802 1) 13905547579199770656830171726007985212222860911110312087362366617210059248697376519792828547592936504097530466032803334412210806637469958356697689741303504545075527459279414037932349658285630477689604287941047992017402772977837727378495158747177943035 :=
  replay_one_prime 104270527 802 1 3 2 830 6 13905547579199770656830171726007985212222860911110312087362366617210059248697376519792828547592936504097530466032803334412210806637469958356697689741303504545075527459279414037932349658285630477689604287941047992017402772977837727378495158747177943035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104270527.2 (lucasChecks_of_half (104270527) (runP 104270527 802) 3 830 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104270527 802) (runQ 104270527 802 1) 2 830 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain231 : intervalExcluded (runQ 116063459 497 3) 13905547579199770656830171726007985212222860911110312087362366617210059248697376519792828547592936504097530466032803334412210806637469958356697689741303504545075527459279414037932349658285630477689604287941047992017402772977837727378495158747177943035 :=
  intervalExcluded_join _ 5572321033537634644678174021387026046124271890433883501912498015091299345310020893599693959692901801160161980770090921563560401514161164256059635898760546711565064870873783870144924076138938873852421948802074968193643758784267379565395409026112552955 _ _ midreplayChain230 rw231 (by decide +kernel)
private theorem smallPrime433 : IsPrimeNat 433 :=
  primeNatOfCompact 433 5 9 [2,2,2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14723 : IsPrimeNat 14723 :=
  primeNatOfCompact 14723 2 14 [2,17,433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime433 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime130151321 : IsPrimeNat 130151321 :=
  primeNatOfCompact 130151321 3 27 [2,2,2,5,13,17,14723]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime14723 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw232 : intervalExcluded (runQ 130151321 803 1) 34714035475455154722359550801863489803197612955006369055610113506306351471806238848019235230214805690536415970965889206773722262175624818275622478008168106381031026027076461311888054745513531392992058552514878270164730746822228757738013770718736547835 :=
  replay_one_prime 130151321 803 1 3 2 831 6 34714035475455154722359550801863489803197612955006369055610113506306351471806238848019235230214805690536415970965889206773722262175624818275622478008168106381031026027076461311888054745513531392992058552514878270164730746822228757738013770718736547835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime130151321.2 (lucasChecks_of_half (130151321) (runP 130151321 803) 3 831 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 130151321 803) (runQ 130151321 803 1) 2 831 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain232 : intervalExcluded (runQ 116063459 497 3) 34714035475455154722359550801863489803197612955006369055610113506306351471806238848019235230214805690536415970965889206773722262175624818275622478008168106381031026027076461311888054745513531392992058552514878270164730746822228757738013770718736547835 :=
  intervalExcluded_join _ 13905547579199770656830171726007985212222860911110312087362366617210059248697376519792828547592936504097530466032803334412210806637469958356697689741303504545075527459279414037932349658285630477689604287941047992017402772977837727378495158747177943035 _ _ midreplayChain231 rw232 (by decide +kernel)
private theorem smallPrime373 : IsPrimeNat 373 :=
  primeNatOfCompact 373 2 9 [2,2,3,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1837399 : IsPrimeNat 1837399 :=
  primeNatOfCompact 1837399 3 21 [2,3,373,821]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime373 (PrimeFactors.cons smallPrime821 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime40422779 : IsPrimeNat 40422779 :=
  primeNatOfCompact 40422779 2 26 [2,11,1837399]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1837399 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80845559 : IsPrimeNat 80845559 :=
  primeNatOfCompact 80845559 7 27 [2,40422779]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime40422779 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw233 : intervalExcluded (runQ 80845559 805 1) 86252696679398367780243972585281775966924254478005083171183539888028858654109184780556506681609775013433711027159381128484686307450784755623528870906675073281689405073423592850093719181648388725320480035351963567651247406434869993988160868331227709435 :=
  replay_one_prime 80845559 805 1 3 2 833 6 86252696679398367780243972585281775966924254478005083171183539888028858654109184780556506681609775013433711027159381128484686307450784755623528870906675073281689405073423592850093719181648388725320480035351963567651247406434869993988160868331227709435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80845559.2 (lucasChecks_of_half (80845559) (runP 80845559 805) 3 833 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80845559 805) (runQ 80845559 805 1) 2 833 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain233 : intervalExcluded (runQ 116063459 497 3) 86252696679398367780243972585281775966924254478005083171183539888028858654109184780556506681609775013433711027159381128484686307450784755623528870906675073281689405073423592850093719181648388725320480035351963567651247406434869993988160868331227709435 :=
  intervalExcluded_join _ 34714035475455154722359550801863489803197612955006369055610113506306351471806238848019235230214805690536415970965889206773722262175624818275622478008168106381031026027076461311888054745513531392992058552514878270164730746822228757738013770718736547835 _ _ midreplayChain232 rw233 (by decide +kernel)
private theorem smallPrime17783 : IsPrimeNat 17783 :=
  primeNatOfCompact 17783 5 15 [2,17,523]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime523 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime213397 : IsPrimeNat 213397 :=
  primeNatOfCompact 213397 2 18 [2,2,3,17783]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17783 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99869797 : IsPrimeNat 99869797 :=
  primeNatOfCompact 99869797 2 27 [2,2,3,3,13,213397]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime213397 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw234 : intervalExcluded (runQ 99869797 806 1) 213098639297529974957419891241413919931364541844400101711813666310572355469212044161131172816097712029112124593982184722042593313846452865390328657659200439534407689647704317634800723330918664496459109178109670193578000871449895226056606184727684055035 :=
  replay_one_prime 99869797 806 1 3 2 834 6 213098639297529974957419891241413919931364541844400101711813666310572355469212044161131172816097712029112124593982184722042593313846452865390328657659200439534407689647704317634800723330918664496459109178109670193578000871449895226056606184727684055035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99869797.2 (lucasChecks_of_half (99869797) (runP 99869797 806) 3 834 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99869797 806) (runQ 99869797 806 1) 2 834 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain234 : intervalExcluded (runQ 116063459 497 3) 213098639297529974957419891241413919931364541844400101711813666310572355469212044161131172816097712029112124593982184722042593313846452865390328657659200439534407689647704317634800723330918664496459109178109670193578000871449895226056606184727684055035 :=
  intervalExcluded_join _ 86252696679398367780243972585281775966924254478005083171183539888028858654109184780556506681609775013433711027159381128484686307450784755623528870906675073281689405073423592850093719181648388725320480035351963567651247406434869993988160868331227709435 _ _ midreplayChain233 rw234 (by decide +kernel)
private theorem smallPrime1559 : IsPrimeNat 1559 :=
  primeNatOfCompact 1559 19 11 [2,19,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime41 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3119 : IsPrimeNat 3119 :=
  primeNatOfCompact 3119 7 12 [2,1559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1559 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4703453 : IsPrimeNat 4703453 :=
  primeNatOfCompact 4703453 2 23 [2,2,13,29,3119]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime3119 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122289779 : IsPrimeNat 122289779 :=
  primeNatOfCompact 122289779 2 27 [2,13,4703453]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime4703453 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw235 : intervalExcluded (runQ 122289779 807 1) 521875207274040136146835522457636394633509968796430833356259148945694536934712747730987608069162228224930972530534854288244225928228538620990689312856223770383063445356124011364628750876066912366851626702072964176257231119262515308159030538940249538555 :=
  replay_one_prime 122289779 807 1 3 2 835 6 521875207274040136146835522457636394633509968796430833356259148945694536934712747730987608069162228224930972530534854288244225928228538620990689312856223770383063445356124011364628750876066912366851626702072964176257231119262515308159030538940249538555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122289779.2 (lucasChecks_of_half (122289779) (runP 122289779 807) 3 835 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122289779 807) (runQ 122289779 807 1) 2 835 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain235 : intervalExcluded (runQ 116063459 497 3) 521875207274040136146835522457636394633509968796430833356259148945694536934712747730987608069162228224930972530534854288244225928228538620990689312856223770383063445356124011364628750876066912366851626702072964176257231119262515308159030538940249538555 :=
  intervalExcluded_join _ 213098639297529974957419891241413919931364541844400101711813666310572355469212044161131172816097712029112124593982184722042593313846452865390328657659200439534407689647704317634800723330918664496459109178109670193578000871449895226056606184727684055035 _ _ midreplayChain234 rw235 (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7633291 : IsPrimeNat 7633291 :=
  primeNatOfCompact 7633291 3 23 [2,3,5,7,163,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime163 (PrimeFactors.cons smallPrime223 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76332911 : IsPrimeNat 76332911 :=
  primeNatOfCompact 76332911 7 27 [2,5,7633291]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7633291 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw236 : intervalExcluded (runQ 76332911 807 3) 1303011717764437478390545750103849976928017641302654800618755257032803859136049006454249264081055938833787373426090231622137933344154998471823062797321934316709651356282927863152298116056419977723360987388964341491611708158638375383893394785682231132170 :=
  replay_one_prime 76332911 807 3 3 3 837 24 1303011717764437478390545750103849976928017641302654800618755257032803859136049006454249264081055938833787373426090231622137933344154998471823062797321934316709651356282927863152298116056419977723360987388964341491611708158638375383893394785682231132170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76332911.2 (lucasChecks_of_half (76332911) (runP 76332911 807) 3 837 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76332911 807) (runQ 76332911 807 3) 3 837 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain236 : intervalExcluded (runQ 116063459 497 3) 1303011717764437478390545750103849976928017641302654800618755257032803859136049006454249264081055938833787373426090231622137933344154998471823062797321934316709651356282927863152298116056419977723360987388964341491611708158638375383893394785682231132170 :=
  intervalExcluded_join _ 521875207274040136146835522457636394633509968796430833356259148945694536934712747730987608069162228224930972530534854288244225928228538620990689312856223770383063445356124011364628750876066912366851626702072964176257231119262515308159030538940249538555 _ _ midreplayChain235 rw236 (by decide +kernel)
private theorem smallPrime34673 : IsPrimeNat 34673 :=
  primeNatOfCompact 34673 3 16 [2,2,2,2,11,197]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime197 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime416077 : IsPrimeNat 416077 :=
  primeNatOfCompact 416077 5 19 [2,2,3,34673]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime34673 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94865557 : IsPrimeNat 94865557 :=
  primeNatOfCompact 94865557 2 27 [2,2,3,19,416077]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime416077 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw237 : intervalExcluded (runQ 94865557 810 1) 3238732304687034827721808909333604109653660200329646886895802050706414311087672990136035856247889322224988107675679973873736547988380441153715300015583668943847182329770848155620910005901462990521984206280933735351451630665327930238849026076436164771835 :=
  replay_one_prime 94865557 810 1 3 2 838 6 3238732304687034827721808909333604109653660200329646886895802050706414311087672990136035856247889322224988107675679973873736547988380441153715300015583668943847182329770848155620910005901462990521984206280933735351451630665327930238849026076436164771835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94865557.2 (lucasChecks_of_half (94865557) (runP 94865557 810) 3 838 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94865557 810) (runQ 94865557 810 1) 2 838 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain237 : intervalExcluded (runQ 116063459 497 3) 3238732304687034827721808909333604109653660200329646886895802050706414311087672990136035856247889322224988107675679973873736547988380441153715300015583668943847182329770848155620910005901462990521984206280933735351451630665327930238849026076436164771835 :=
  intervalExcluded_join _ 1303011717764437478390545750103849976928017641302654800618755257032803859136049006454249264081055938833787373426090231622137933344154998471823062797321934316709651356282927863152298116056419977723360987388964341491611708158638375383893394785682231132170 _ _ midreplayChain236 rw237 (by decide +kernel)
private theorem smallPrime2551 : IsPrimeNat 2551 :=
  primeNatOfCompact 2551 6 12 [2,3,5,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime118187831 : IsPrimeNat 118187831 :=
  primeNatOfCompact 118187831 13 27 [2,5,41,113,2551]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime113 (PrimeFactors.cons smallPrime2551 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw238 : intervalExcluded (runQ 118187831 811 1) 8069920388083354216955670568415348578676500266329252682469722227601385932194786386832946604385948786909698710712952806723594960227221298933199726015546401767194794945801947287215860901837979206226910598471479692801805631726764540657235129678022773309435 :=
  replay_one_prime 118187831 811 1 3 2 839 6 8069920388083354216955670568415348578676500266329252682469722227601385932194786386832946604385948786909698710712952806723594960227221298933199726015546401767194794945801947287215860901837979206226910598471479692801805631726764540657235129678022773309435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime118187831.2 (lucasChecks_of_half (118187831) (runP 118187831 811) 3 839 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 118187831 811) (runQ 118187831 811 1) 2 839 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain238 : intervalExcluded (runQ 116063459 497 3) 8069920388083354216955670568415348578676500266329252682469722227601385932194786386832946604385948786909698710712952806723594960227221298933199726015546401767194794945801947287215860901837979206226910598471479692801805631726764540657235129678022773309435 :=
  intervalExcluded_join _ 3238732304687034827721808909333604109653660200329646886895802050706414311087672990136035856247889322224988107675679973873736547988380441153715300015583668943847182329770848155620910005901462990521984206280933735351451630665327930238849026076436164771835 _ _ midreplayChain237 rw238 (by decide +kernel)
private theorem smallPrime7879 : IsPrimeNat 7879 :=
  primeNatOfCompact 7879 3 13 [2,3,13,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31517 : IsPrimeNat 31517 :=
  primeNatOfCompact 31517 2 15 [2,2,7879]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7879 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72110897 : IsPrimeNat 72110897 :=
  primeNatOfCompact 72110897 3 27 [2,2,2,2,11,13,31517]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime31517 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw239 : intervalExcluded (runQ 72110897 811 3) 19695063120441859478863133174004374598465640917828208837254923315182054504875285343984788714681629150808943503811472313473831790572897532355194007177787600706702260650602676792599818919048125326147004383034501396856082326224216770154152156019972762501130 :=
  replay_one_prime 72110897 811 3 3 3 841 24 19695063120441859478863133174004374598465640917828208837254923315182054504875285343984788714681629150808943503811472313473831790572897532355194007177787600706702260650602676792599818919048125326147004383034501396856082326224216770154152156019972762501130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72110897.2 (lucasChecks_of_half (72110897) (runP 72110897 811) 3 841 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72110897 811) (runQ 72110897 811 3) 3 841 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain239 : intervalExcluded (runQ 116063459 497 3) 19695063120441859478863133174004374598465640917828208837254923315182054504875285343984788714681629150808943503811472313473831790572897532355194007177787600706702260650602676792599818919048125326147004383034501396856082326224216770154152156019972762501130 :=
  intervalExcluded_join _ 8069920388083354216955670568415348578676500266329252682469722227601385932194786386832946604385948786909698710712952806723594960227221298933199726015546401767194794945801947287215860901837979206226910598471479692801805631726764540657235129678022773309435 _ _ midreplayChain238 rw239 (by decide +kernel)
#print axioms midreplayChain239
end Erdos287
