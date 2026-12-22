module

public import CompactPrime
public import WideReplay246

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1033 : IsPrimeNat 1033 :=
  primeNatOfCompact 1033 5 11 [2,2,2,3,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4133 : IsPrimeNat 4133 :=
  primeNatOfCompact 4133 2 13 [2,2,1033]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1033 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83527931 : IsPrimeNat 83527931 :=
  primeNatOfCompact 83527931 2 27 [2,5,43,47,4133]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime4133 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw246 : intervalExcluded (runQ 83527931 375 3) 128561252141953535485319453680899565000052652784430787779865818868655927936516280259479634537252173694770187778008452956170 :=
  replay_one_prime 83527931 375 3 3 3 405 24 128561252141953535485319453680899565000052652784430787779865818868655927936516280259479634537252173694770187778008452956170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83527931.2 (lucasChecks_of_half (83527931) (runP 83527931 375) 3 405 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83527931 375) (runQ 83527931 375 3) 3 405 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain246 : intervalExcluded (runQ 95357623 52 1) 128561252141953535485319453680899565000052652784430787779865818868655927936516280259479634537252173694770187778008452956170 :=
  intervalExcluded_join _ 51456106883615087286762635700742655456581422117051929072005285282337846770689302318452939761986968052515364876234113679355 _ _ widereplayChain245 rw246 (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11467 : IsPrimeNat 11467 :=
  primeNatOfCompact 11467 5 14 [2,3,3,7,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime45869 : IsPrimeNat 45869 :=
  primeNatOfCompact 45869 2 16 [2,2,11467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11467 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104030893 : IsPrimeNat 104030893 :=
  primeNatOfCompact 104030893 2 27 [2,2,3,3,3,3,7,45869]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime45869 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw247 : intervalExcluded (runQ 104030893 376 3) 320236397703316488494009773968808560342935407227631948633635581302319720884249747415195477455894014558029746105501047848970 :=
  replay_one_prime 104030893 376 3 3 3 406 24 320236397703316488494009773968808560342935407227631948633635581302319720884249747415195477455894014558029746105501047848970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104030893.2 (lucasChecks_of_half (104030893) (runP 104030893 376) 3 406 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104030893 376) (runQ 104030893 376 3) 3 406 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain247 : intervalExcluded (runQ 95357623 52 1) 320236397703316488494009773968808560342935407227631948633635581302319720884249747415195477455894014558029746105501047848970 :=
  intervalExcluded_join _ 128561252141953535485319453680899565000052652784430787779865818868655927936516280259479634537252173694770187778008452956170 _ _ widereplayChain246 rw247 (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37991 : IsPrimeNat 37991 :=
  primeNatOfCompact 37991 7 16 [2,5,29,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime131 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16184167 : IsPrimeNat 16184167 :=
  primeNatOfCompact 16184167 3 24 [2,3,71,37991]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime37991 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime64736669 : IsPrimeNat 64736669 :=
  primeNatOfCompact 64736669 2 26 [2,2,16184167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime16184167 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129473339 : IsPrimeNat 129473339 :=
  primeNatOfCompact 129473339 2 27 [2,64736669]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime64736669 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw248 : intervalExcluded (runQ 129473339 377 3) 797110828991544216371852675231326259198463906968216478785264035374901620971990451100943213164839857616962309255606734684170 :=
  replay_one_prime 129473339 377 3 3 3 407 24 797110828991544216371852675231326259198463906968216478785264035374901620971990451100943213164839857616962309255606734684170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129473339.2 (lucasChecks_of_half (129473339) (runP 129473339 377) 3 407 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129473339 377) (runQ 129473339 377 3) 3 407 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain248 : intervalExcluded (runQ 95357623 52 1) 797110828991544216371852675231326259198463906968216478785264035374901620971990451100943213164839857616962309255606734684170 :=
  intervalExcluded_join _ 320236397703316488494009773968808560342935407227631948633635581302319720884249747415195477455894014558029746105501047848970 _ _ widereplayChain247 rw248 (by decide +kernel)
private theorem smallPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1879 : IsPrimeNat 1879 :=
  primeNatOfCompact 1879 6 11 [2,3,313]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime313 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime402107 : IsPrimeNat 402107 :=
  primeNatOfCompact 402107 2 19 [2,107,1879]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime1879 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80421401 : IsPrimeNat 80421401 :=
  primeNatOfCompact 80421401 6 27 [2,2,2,5,5,402107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime402107 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw249 : intervalExcluded (runQ 80421401 379 3) 1980477837827953229323035504867956077129658468028468214454489719455312683200004715601251177253042506000301120666430351605770 :=
  replay_one_prime 80421401 379 3 3 3 409 24 1980477837827953229323035504867956077129658468028468214454489719455312683200004715601251177253042506000301120666430351605770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80421401.2 (lucasChecks_of_half (80421401) (runP 80421401 379) 3 409 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80421401 379) (runQ 80421401 379 3) 3 409 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain249 : intervalExcluded (runQ 95357623 52 1) 1980477837827953229323035504867956077129658468028468214454489719455312683200004715601251177253042506000301120666430351605770 :=
  intervalExcluded_join _ 797110828991544216371852675231326259198463906968216478785264035374901620971990451100943213164839857616962309255606734684170 _ _ widereplayChain248 rw249 (by decide +kernel)
private theorem smallPrime33931 : IsPrimeNat 33931 :=
  primeNatOfCompact 33931 2 16 [2,3,3,5,13,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100164313 : IsPrimeNat 100164313 :=
  primeNatOfCompact 100164313 5 27 [2,2,2,3,3,41,33931]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime33931 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw250 : intervalExcluded (runQ 100164313 382 1) 4933343601854495109113389019912920347653909992806615819666474910448380005538951352885774922274538086530438323119566104821755 :=
  replay_one_prime 100164313 382 1 3 2 410 6 4933343601854495109113389019912920347653909992806615819666474910448380005538951352885774922274538086530438323119566104821755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100164313.2 (lucasChecks_of_half (100164313) (runP 100164313 382) 3 410 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100164313 382) (runQ 100164313 382 1) 2 410 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain250 : intervalExcluded (runQ 95357623 52 1) 4933343601854495109113389019912920347653909992806615819666474910448380005538951352885774922274538086530438323119566104821755 :=
  intervalExcluded_join _ 1980477837827953229323035504867956077129658468028468214454489719455312683200004715601251177253042506000301120666430351605770 _ _ widereplayChain249 rw250 (by decide +kernel)
private theorem smallPrime521 : IsPrimeNat 521 :=
  primeNatOfCompact 521 3 10 [2,2,2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124822223 : IsPrimeNat 124822223 :=
  primeNatOfCompact 124822223 5 27 [2,7,109,157,521]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime157 (PrimeFactors.cons smallPrime521 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw251 : intervalExcluded (runQ 124822223 381 3) 12295615010234333700509896704015171236008854369999738244453122079435471574394449667039794719621549448632382047210298062929930 :=
  replay_one_prime 124822223 381 3 3 3 411 24 12295615010234333700509896704015171236008854369999738244453122079435471574394449667039794719621549448632382047210298062929930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124822223.2 (lucasChecks_of_half (124822223) (runP 124822223 381) 3 411 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124822223 381) (runQ 124822223 381 3) 3 411 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain251 : intervalExcluded (runQ 95357623 52 1) 12295615010234333700509896704015171236008854369999738244453122079435471574394449667039794719621549448632382047210298062929930 :=
  intervalExcluded_join _ 4933343601854495109113389019912920347653909992806615819666474910448380005538951352885774922274538086530438323119566104821755 _ _ widereplayChain250 rw251 (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1021 : IsPrimeNat 1021 :=
  primeNatOfCompact 1021 10 10 [2,2,3,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10211 : IsPrimeNat 10211 :=
  primeNatOfCompact 10211 6 14 [2,5,1021]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1021 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78012041 : IsPrimeNat 78012041 :=
  primeNatOfCompact 78012041 3 27 [2,2,2,5,191,10211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime191 (PrimeFactors.cons smallPrime10211 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw252 : intervalExcluded (runQ 78012041 383 3) 30738309228753801644819601797330477060500466282368605145432956509320468209126330256032848070609984892521479358515629323714570 :=
  replay_one_prime 78012041 383 3 3 3 413 24 30738309228753801644819601797330477060500466282368605145432956509320468209126330256032848070609984892521479358515629323714570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78012041.2 (lucasChecks_of_half (78012041) (runP 78012041 383) 3 413 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78012041 383) (runQ 78012041 383 3) 3 413 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain252 : intervalExcluded (runQ 95357623 52 1) 30738309228753801644819601797330477060500466282368605145432956509320468209126330256032848070609984892521479358515629323714570 :=
  intervalExcluded_join _ 12295615010234333700509896704015171236008854369999738244453122079435471574394449667039794719621549448632382047210298062929930 _ _ widereplayChain251 rw252 (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime997 : IsPrimeNat 997 :=
  primeNatOfCompact 997 7 10 [2,2,3,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime463 : IsPrimeNat 463 :=
  primeNatOfCompact 463 3 9 [2,3,7,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96938311 : IsPrimeNat 96938311 :=
  primeNatOfCompact 96938311 3 27 [2,3,5,7,463,997]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime463 (PrimeFactors.cons smallPrime997 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw253 : intervalExcluded (runQ 96938311 384 3) 76391278613800302091258812160183855594014262903985851677029707958800409950097350757635525841056784431945543899713342296555530 :=
  replay_one_prime 96938311 384 3 3 3 414 24 76391278613800302091258812160183855594014262903985851677029707958800409950097350757635525841056784431945543899713342296555530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96938311.2 (lucasChecks_of_half (96938311) (runP 96938311 384) 3 414 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96938311 384) (runQ 96938311 384 3) 3 414 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain253 : intervalExcluded (runQ 95357623 52 1) 76391278613800302091258812160183855594014262903985851677029707958800409950097350757635525841056784431945543899713342296555530 :=
  intervalExcluded_join _ 30738309228753801644819601797330477060500466282368605145432956509320468209126330256032848070609984892521479358515629323714570 _ _ widereplayChain252 rw253 (by decide +kernel)
private theorem smallPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime26203 : IsPrimeNat 26203 :=
  primeNatOfCompact 26203 3 15 [2,3,11,397]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime397 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121162673 : IsPrimeNat 121162673 :=
  primeNatOfCompact 121162673 3 27 [2,2,2,2,17,17,26203]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime26203 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw254 : intervalExcluded (runQ 121162673 385 3) 190962095692708722552106516816303517300126487526106538897102346185867247945955889988916672391022227456785556936887676667166730 :=
  replay_one_prime 121162673 385 3 3 3 415 24 190962095692708722552106516816303517300126487526106538897102346185867247945955889988916672391022227456785556936887676667166730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121162673.2 (lucasChecks_of_half (121162673) (runP 121162673 385) 3 415 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121162673 385) (runQ 121162673 385 3) 3 415 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain254 : intervalExcluded (runQ 95357623 52 1) 190962095692708722552106516816303517300126487526106538897102346185867247945955889988916672391022227456785556936887676667166730 :=
  intervalExcluded_join _ 76391278613800302091258812160183855594014262903985851677029707958800409950097350757635525841056784431945543899713342296555530 _ _ widereplayChain253 rw254 (by decide +kernel)
private theorem smallPrime761 : IsPrimeNat 761 :=
  primeNatOfCompact 761 6 10 [2,2,2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1523 : IsPrimeNat 1523 :=
  primeNatOfCompact 1523 2 11 [2,761]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime761 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime953 : IsPrimeNat 953 :=
  primeNatOfCompact 953 3 10 [2,2,2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75473789 : IsPrimeNat 75473789 :=
  primeNatOfCompact 75473789 2 27 [2,2,13,953,1523]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime953 (PrimeFactors.cons smallPrime1523 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw255 : intervalExcluded (runQ 75473789 389 1) 475810992294939117573189517062524476483532059179859688577197209488341329461549870043910611665760694777126276918705708167331835 :=
  replay_one_prime 75473789 389 1 3 2 417 6 475810992294939117573189517062524476483532059179859688577197209488341329461549870043910611665760694777126276918705708167331835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75473789.2 (lucasChecks_of_half (75473789) (runP 75473789 389) 3 417 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75473789 389) (runQ 75473789 389 1) 2 417 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain255 : intervalExcluded (runQ 95357623 52 1) 475810992294939117573189517062524476483532059179859688577197209488341329461549870043910611665760694777126276918705708167331835 :=
  intervalExcluded_join _ 190962095692708722552106516816303517300126487526106538897102346185867247945955889988916672391022227456785556936887676667166730 _ _ widereplayChain254 rw255 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94293313 : IsPrimeNat 94293313 :=
  primeNatOfCompact 94293313 31 27 [2,2,2,2,2,2,3,61,83,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime97 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw256 : intervalExcluded (runQ 94293313 388 3) 1188910624993460511947334710880765798871521550396284805870609759290360759011424306818882169803904361439095982580659701478850570 :=
  replay_one_prime 94293313 388 3 3 3 418 24 1188910624993460511947334710880765798871521550396284805870609759290360759011424306818882169803904361439095982580659701478850570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94293313.2 (lucasChecks_of_half (94293313) (runP 94293313 388) 3 418 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94293313 388) (runQ 94293313 388 3) 3 418 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain256 : intervalExcluded (runQ 95357623 52 1) 1188910624993460511947334710880765798871521550396284805870609759290360759011424306818882169803904361439095982580659701478850570 :=
  intervalExcluded_join _ 475810992294939117573189517062524476483532059179859688577197209488341329461549870043910611665760694777126276918705708167331835 _ _ widereplayChain255 rw256 (by decide +kernel)
private theorem smallPrime20759 : IsPrimeNat 20759 :=
  primeNatOfCompact 20759 7 15 [2,97,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime709 : IsPrimeNat 709 :=
  primeNatOfCompact 709 2 10 [2,2,3,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117745049 : IsPrimeNat 117745049 :=
  primeNatOfCompact 117745049 3 27 [2,2,2,709,20759]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime709 (PrimeFactors.cons smallPrime20759 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw257 : intervalExcluded (runQ 117745049 389 3) 2969210336187373810034737266089199817290361823557234093263653463263545163536195754754747353267501364152091399835806447970549770 :=
  replay_one_prime 117745049 389 3 3 3 419 24 2969210336187373810034737266089199817290361823557234093263653463263545163536195754754747353267501364152091399835806447970549770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117745049.2 (lucasChecks_of_half (117745049) (runP 117745049 389) 3 419 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117745049 389) (runQ 117745049 389 3) 3 419 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain257 : intervalExcluded (runQ 95357623 52 1) 2969210336187373810034737266089199817290361823557234093263653463263545163536195754754747353267501364152091399835806447970549770 :=
  intervalExcluded_join _ 1188910624993460511947334710880765798871521550396284805870609759290360759011424306818882169803904361439095982580659701478850570 _ _ widereplayChain256 rw257 (by decide +kernel)
private theorem smallPrime4789 : IsPrimeNat 4789 :=
  primeNatOfCompact 4789 2 13 [2,2,3,3,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73463261 : IsPrimeNat 73463261 :=
  primeNatOfCompact 73463261 3 27 [2,2,5,13,59,4789]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime4789 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw258 : intervalExcluded (runQ 73463261 391 3) 7410175654731122906446667590928170082421186590305670912125608480923345834580177776430837301775623891669912480209446640350658570 :=
  replay_one_prime 73463261 391 3 3 3 421 24 7410175654731122906446667590928170082421186590305670912125608480923345834580177776430837301775623891669912480209446640350658570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73463261.2 (lucasChecks_of_half (73463261) (runP 73463261 391) 3 421 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73463261 391) (runQ 73463261 391 3) 3 421 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain258 : intervalExcluded (runQ 95357623 52 1) 7410175654731122906446667590928170082421186590305670912125608480923345834580177776430837301775623891669912480209446640350658570 :=
  intervalExcluded_join _ 2969210336187373810034737266089199817290361823557234093263653463263545163536195754754747353267501364152091399835806447970549770 _ _ widereplayChain257 rw258 (by decide +kernel)
private theorem smallPrime859 : IsPrimeNat 859 :=
  primeNatOfCompact 859 2 10 [2,3,11,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91782433 : IsPrimeNat 91782433 :=
  primeNatOfCompact 91782433 5 27 [2,2,2,2,2,3,3,7,53,859]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime859 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw259 : intervalExcluded (runQ 91782433 392 3) 18516029408185144984938976129514211965146143893754694336594111932618367355028910298260576910249654745666490365318451143492239370 :=
  replay_one_prime 91782433 392 3 3 3 422 24 18516029408185144984938976129514211965146143893754694336594111932618367355028910298260576910249654745666490365318451143492239370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91782433.2 (lucasChecks_of_half (91782433) (runP 91782433 392) 3 422 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91782433 392) (runQ 91782433 392 3) 3 422 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain259 : intervalExcluded (runQ 95357623 52 1) 18516029408185144984938976129514211965146143893754694336594111932618367355028910298260576910249654745666490365318451143492239370 :=
  intervalExcluded_join _ 7410175654731122906446667590928170082421186590305670912125608480923345834580177776430837301775623891669912480209446640350658570 _ _ widereplayChain258 rw259 (by decide +kernel)
private theorem smallPrime4463 : IsPrimeNat 4463 :=
  primeNatOfCompact 4463 5 13 [2,23,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime97 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime443 : IsPrimeNat 443 :=
  primeNatOfCompact 443 2 9 [2,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114672323 : IsPrimeNat 114672323 :=
  primeNatOfCompact 114672323 2 27 [2,29,443,4463]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime443 (PrimeFactors.cons smallPrime4463 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw260 : intervalExcluded (runQ 114672323 393 3) 46267592513545719353827815961534677285308036120356844141017502193156454178296425767230712082310792951708975364559913712164536330 :=
  replay_one_prime 114672323 393 3 3 3 423 24 46267592513545719353827815961534677285308036120356844141017502193156454178296425767230712082310792951708975364559913712164536330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114672323.2 (lucasChecks_of_half (114672323) (runP 114672323 393) 3 423 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114672323 393) (runQ 114672323 393 3) 3 423 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain260 : intervalExcluded (runQ 95357623 52 1) 46267592513545719353827815961534677285308036120356844141017502193156454178296425767230712082310792951708975364559913712164536330 :=
  intervalExcluded_join _ 18516029408185144984938976129514211965146143893754694336594111932618367355028910298260576910249654745666490365318451143492239370 _ _ widereplayChain259 rw260 (by decide +kernel)
private theorem smallPrime353 : IsPrimeNat 353 :=
  primeNatOfCompact 353 3 9 [2,2,2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53657 : IsPrimeNat 53657 :=
  primeNatOfCompact 53657 3 16 [2,2,2,19,353]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime353 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71578439 : IsPrimeNat 71578439 :=
  primeNatOfCompact 71578439 7 27 [2,23,29,53657]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime53657 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw261 : intervalExcluded (runQ 71578439 397 1) 115520884613375764489538900901342558289365319987483257894071917551202498020642202764053248444622372299391923503098635073135575035 :=
  replay_one_prime 71578439 397 1 3 2 425 6 115520884613375764489538900901342558289365319987483257894071917551202498020642202764053248444622372299391923503098635073135575035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71578439.2 (lucasChecks_of_half (71578439) (runP 71578439 397) 3 425 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71578439 397) (runQ 71578439 397 1) 2 425 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain261 : intervalExcluded (runQ 95357623 52 1) 115520884613375764489538900901342558289365319987483257894071917551202498020642202764053248444622372299391923503098635073135575035 :=
  intervalExcluded_join _ 46267592513545719353827815961534677285308036120356844141017502193156454178296425767230712082310792951708975364559913712164536330 _ _ widereplayChain260 rw261 (by decide +kernel)
private theorem smallPrime601 : IsPrimeNat 601 :=
  primeNatOfCompact 601 7 10 [2,2,2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89356681 : IsPrimeNat 89356681 :=
  primeNatOfCompact 89356681 11 27 [2,2,2,3,3,5,7,59,601]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime601 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw262 : intervalExcluded (runQ 89356681 396 3) 288426598273125976402554836518071578867114511692116266142135793927584891367459319070225166220231974799562214606071173073936056330 :=
  replay_one_prime 89356681 396 3 3 3 426 24 288426598273125976402554836518071578867114511692116266142135793927584891367459319070225166220231974799562214606071173073936056330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89356681.2 (lucasChecks_of_half (89356681) (runP 89356681 396) 3 426 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89356681 396) (runQ 89356681 396 3) 3 426 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain262 : intervalExcluded (runQ 95357623 52 1) 288426598273125976402554836518071578867114511692116266142135793927584891367459319070225166220231974799562214606071173073936056330 :=
  intervalExcluded_join _ 115520884613375764489538900901342558289365319987483257894071917551202498020642202764053248444622372299391923503098635073135575035 _ _ widereplayChain261 rw262 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1613 : IsPrimeNat 1613 :=
  primeNatOfCompact 1613 3 11 [2,2,13,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime111077633 : IsPrimeNat 111077633 :=
  primeNatOfCompact 111077633 3 27 [2,2,2,2,2,2,2,2,269,1613]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime269 (PrimeFactors.cons smallPrime1613 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw263 : intervalExcluded (runQ 111077633 397 3) 717075510681080936065869465163536069678592952634646302582936927884595515351773515090883293679516240574132788899811830177223147530 :=
  replay_one_prime 111077633 397 3 3 3 427 24 717075510681080936065869465163536069678592952634646302582936927884595515351773515090883293679516240574132788899811830177223147530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime111077633.2 (lucasChecks_of_half (111077633) (runP 111077633 397) 3 427 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111077633 397) (runQ 111077633 397 3) 3 427 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain263 : intervalExcluded (runQ 95357623 52 1) 717075510681080936065869465163536069678592952634646302582936927884595515351773515090883293679516240574132788899811830177223147530 :=
  intervalExcluded_join _ 288426598273125976402554836518071578867114511692116266142135793927584891367459319070225166220231974799562214606071173073936056330 _ _ widereplayChain262 rw263 (by decide +kernel)
private theorem smallPrime13721 : IsPrimeNat 13721 :=
  primeNatOfCompact 13721 3 14 [2,2,2,5,7,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68605001 : IsPrimeNat 68605001 :=
  primeNatOfCompact 68605001 3 27 [2,2,2,5,5,5,5,13721]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13721 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw264 : intervalExcluded (runQ 68605001 399 3) 1771552554684022418802529244511858016414013402467546719269708979861304866491130121744080140914292092057979685490935137558079733770 :=
  replay_one_prime 68605001 399 3 3 3 429 24 1771552554684022418802529244511858016414013402467546719269708979861304866491130121744080140914292092057979685490935137558079733770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68605001.2 (lucasChecks_of_half (68605001) (runP 68605001 399) 3 429 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68605001 399) (runQ 68605001 399 3) 3 429 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain264 : intervalExcluded (runQ 95357623 52 1) 1771552554684022418802529244511858016414013402467546719269708979861304866491130121744080140914292092057979685490935137558079733770 :=
  intervalExcluded_join _ 717075510681080936065869465163536069678592952634646302582936927884595515351773515090883293679516240574132788899811830177223147530 _ _ widereplayChain263 rw264 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9613 : IsPrimeNat 9613 :=
  primeNatOfCompact 9613 2 14 [2,2,3,3,3,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85594153 : IsPrimeNat 85594153 :=
  primeNatOfCompact 85594153 5 27 [2,2,2,3,7,53,9613]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime9613 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw265 : intervalExcluded (runQ 85594153 400 3) 4420509822984044022400459259281182296643872201528217204568498401092434865559913475796652854087983388100258115900413215567836610570 :=
  replay_one_prime 85594153 400 3 3 3 430 24 4420509822984044022400459259281182296643872201528217204568498401092434865559913475796652854087983388100258115900413215567836610570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85594153.2 (lucasChecks_of_half (85594153) (runP 85594153 400) 3 430 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85594153 400) (runQ 85594153 400 3) 3 430 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain265 : intervalExcluded (runQ 95357623 52 1) 4420509822984044022400459259281182296643872201528217204568498401092434865559913475796652854087983388100258115900413215567836610570 :=
  intervalExcluded_join _ 1771552554684022418802529244511858016414013402467546719269708979861304866491130121744080140914292092057979685490935137558079733770 _ _ widereplayChain264 rw265 (by decide +kernel)
private theorem smallPrime487 : IsPrimeNat 487 :=
  primeNatOfCompact 487 3 9 [2,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1949 : IsPrimeNat 1949 :=
  primeNatOfCompact 1949 2 11 [2,2,487]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime487 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime233881 : IsPrimeNat 233881 :=
  primeNatOfCompact 233881 17 18 [2,2,2,3,5,1949]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1949 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1403287 : IsPrimeNat 1403287 :=
  primeNatOfCompact 1403287 3 21 [2,3,233881]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime233881 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106649813 : IsPrimeNat 106649813 :=
  primeNatOfCompact 106649813 3 27 [2,2,19,1403287]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime1403287 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw266 : intervalExcluded (runQ 106649813 401 3) 11015858664689663953395900561489442073361704926010137143143716841670415831479631850317931247345825453474583791080014450590765547530 :=
  replay_one_prime 106649813 401 3 3 3 431 24 11015858664689663953395900561489442073361704926010137143143716841670415831479631850317931247345825453474583791080014450590765547530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106649813.2 (lucasChecks_of_half (106649813) (runP 106649813 401) 3 431 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106649813 401) (runQ 106649813 401 3) 3 431 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain266 : intervalExcluded (runQ 95357623 52 1) 11015858664689663953395900561489442073361704926010137143143716841670415831479631850317931247345825453474583791080014450590765547530 :=
  intervalExcluded_join _ 4420509822984044022400459259281182296643872201528217204568498401092434865559913475796652854087983388100258115900413215567836610570 _ _ widereplayChain265 rw266 (by decide +kernel)
private theorem smallPrime311 : IsPrimeNat 311 :=
  primeNatOfCompact 311 17 9 [2,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11197 : IsPrimeNat 11197 :=
  primeNatOfCompact 11197 2 14 [2,2,3,3,311]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime311 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime133289089 : IsPrimeNat 133289089 :=
  primeNatOfCompact 133289089 7 27 [2,2,2,2,2,2,2,3,31,11197]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime11197 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw267 : intervalExcluded (runQ 133289089 402 3) 27534858705645208699320983191513260638847117661138394768206271752210329040691288439188569722543418667722167654756627697529645957130 :=
  replay_one_prime 133289089 402 3 3 3 432 24 27534858705645208699320983191513260638847117661138394768206271752210329040691288439188569722543418667722167654756627697529645957130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime133289089.2 (lucasChecks_of_half (133289089) (runP 133289089 402) 3 432 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 133289089 402) (runQ 133289089 402 3) 3 432 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain267 : intervalExcluded (runQ 95357623 52 1) 27534858705645208699320983191513260638847117661138394768206271752210329040691288439188569722543418667722167654756627697529645957130 :=
  intervalExcluded_join _ 11015858664689663953395900561489442073361704926010137143143716841670415831479631850317931247345825453474583791080014450590765547530 _ _ widereplayChain266 rw267 (by decide +kernel)
private theorem smallPrime599 : IsPrimeNat 599 :=
  primeNatOfCompact 599 7 10 [2,13,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13854871 : IsPrimeNat 13854871 :=
  primeNatOfCompact 13854871 7 24 [2,3,3,5,257,599]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime257 (PrimeFactors.cons smallPrime599 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83129227 : IsPrimeNat 83129227 :=
  primeNatOfCompact 83129227 2 27 [2,3,13854871]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13854871 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw268 : intervalExcluded (runQ 83129227 406 1) 68691339611586863960882162157788934011151867422500957962187934147053257887247420637222070240742327161831337834541620540971040112635 :=
  replay_one_prime 83129227 406 1 3 2 434 6 68691339611586863960882162157788934011151867422500957962187934147053257887247420637222070240742327161831337834541620540971040112635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83129227.2 (lucasChecks_of_half (83129227) (runP 83129227 406) 3 434 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83129227 406) (runQ 83129227 406 1) 2 434 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain268 : intervalExcluded (runQ 95357623 52 1) 68691339611586863960882162157788934011151867422500957962187934147053257887247420637222070240742327161831337834541620540971040112635 :=
  intervalExcluded_join _ 27534858705645208699320983191513260638847117661138394768206271752210329040691288439188569722543418667722167654756627697529645957130 _ _ widereplayChain267 rw268 (by decide +kernel)
private theorem smallPrime17341 : IsPrimeNat 17341 :=
  primeNatOfCompact 17341 6 15 [2,2,3,5,17,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime624277 : IsPrimeNat 624277 :=
  primeNatOfCompact 624277 2 20 [2,2,3,3,17341]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17341 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103629983 : IsPrimeNat 103629983 :=
  primeNatOfCompact 103629983 5 27 [2,83,624277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime624277 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw269 : intervalExcluded (runQ 103629983 405 3) 171263047019454982187902002972189565750774750531772130904218567038142881202301234376428697124127793733990087232756415489182395269130 :=
  replay_one_prime 103629983 405 3 3 3 435 24 171263047019454982187902002972189565750774750531772130904218567038142881202301234376428697124127793733990087232756415489182395269130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103629983.2 (lucasChecks_of_half (103629983) (runP 103629983 405) 3 435 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103629983 405) (runQ 103629983 405 3) 3 435 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain269 : intervalExcluded (runQ 95357623 52 1) 171263047019454982187902002972189565750774750531772130904218567038142881202301234376428697124127793733990087232756415489182395269130 :=
  intervalExcluded_join _ 68691339611586863960882162157788934011151867422500957962187934147053257887247420637222070240742327161831337834541620540971040112635 _ _ widereplayChain268 rw269 (by decide +kernel)
#print axioms widereplayChain269
end Erdos287
