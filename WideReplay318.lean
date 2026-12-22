module

public import CompactPrime
public import WideReplay294

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime791191 : IsPrimeNat 791191 :=
  primeNatOfCompact 791191 3 20 [2,3,3,5,59,149]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime149 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99690067 : IsPrimeNat 99690067 :=
  primeNatOfCompact 99690067 5 27 [2,3,3,7,791191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime791191 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw294 : intervalExcluded (runQ 99690067 438 3) 1415207053187960521963354633067388682148795096501755927339292906565649916696424659649391576180771243611548991211281697227109101233884847144970 :=
  replay_one_prime 99690067 438 3 3 3 468 24 1415207053187960521963354633067388682148795096501755927339292906565649916696424659649391576180771243611548991211281697227109101233884847144970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99690067.2 (lucasChecks_of_half (99690067) (runP 99690067 438) 3 468 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99690067 438) (runQ 99690067 438 3) 3 468 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain294 : intervalExcluded (runQ 95357623 52 1) 1415207053187960521963354633067388682148795096501755927339292906565649916696424659649391576180771243611548991211281697227109101233884847144970 :=
  intervalExcluded_join _ 567851121938520466449900998865330690484739373028805616899534060658163838113208198850067242542479265352585916674944023657290544605317310709770 _ _ widereplayChain293 rw294 (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2549 : IsPrimeNat 2549 :=
  primeNatOfCompact 2549 2 12 [2,2,7,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime349 : IsPrimeNat 349 :=
  primeNatOfCompact 349 2 9 [2,2,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124544141 : IsPrimeNat 124544141 :=
  primeNatOfCompact 124544141 2 27 [2,2,5,7,349,2549]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime349 (PrimeFactors.cons smallPrime2549 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw295 : intervalExcluded (runQ 124544141 441 1) 3536074396989538681919787179072677692780439589409109273888453713159047811286509959056419031759106255853998107751810990159578986469258334044155 :=
  replay_one_prime 124544141 441 1 3 2 469 6 3536074396989538681919787179072677692780439589409109273888453713159047811286509959056419031759106255853998107751810990159578986469258334044155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124544141.2 (lucasChecks_of_half (124544141) (runP 124544141 441) 3 469 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124544141 441) (runQ 124544141 441 1) 2 469 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain295 : intervalExcluded (runQ 95357623 52 1) 3536074396989538681919787179072677692780439589409109273888453713159047811286509959056419031759106255853998107751810990159578986469258334044155 :=
  intervalExcluded_join _ 1415207053187960521963354633067388682148795096501755927339292906565649916696424659649391576180771243611548991211281697227109101233884847144970 _ _ widereplayChain294 rw295 (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime24473 : IsPrimeNat 24473 :=
  primeNatOfCompact 24473 3 15 [2,2,2,7,19,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime881029 : IsPrimeNat 881029 :=
  primeNatOfCompact 881029 13 20 [2,2,3,3,24473]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime24473 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77530553 : IsPrimeNat 77530553 :=
  primeNatOfCompact 77530553 5 27 [2,2,2,11,881029]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime881029 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw296 : intervalExcluded (runQ 77530553 441 3) 8805032536945771514828054469003555252335205040275035828204886063524236078274698078832998678982677179559011469032541412559896079515811703685130 :=
  replay_one_prime 77530553 441 3 3 3 471 24 8805032536945771514828054469003555252335205040275035828204886063524236078274698078832998678982677179559011469032541412559896079515811703685130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77530553.2 (lucasChecks_of_half (77530553) (runP 77530553 441) 3 471 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77530553 441) (runQ 77530553 441 3) 3 471 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain296 : intervalExcluded (runQ 95357623 52 1) 8805032536945771514828054469003555252335205040275035828204886063524236078274698078832998678982677179559011469032541412559896079515811703685130 :=
  intervalExcluded_join _ 3536074396989538681919787179072677692780439589409109273888453713159047811286509959056419031759106255853998107751810990159578986469258334044155 _ _ widereplayChain295 rw296 (by decide +kernel)
private theorem smallPrime5743 : IsPrimeNat 5743 :=
  primeNatOfCompact 5743 10 13 [2,3,3,11,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime22973 : IsPrimeNat 22973 :=
  primeNatOfCompact 22973 2 15 [2,2,5743]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5743 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96762277 : IsPrimeNat 96762277 :=
  primeNatOfCompact 96762277 2 27 [2,2,3,3,3,3,13,22973]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime22973 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw297 : intervalExcluded (runQ 96762277 444 1) 21978303117068169945763235144235587415744706656713493917518828945594434947972317896285518688776949326030676077151254014042488347460207021916155 :=
  replay_one_prime 96762277 444 1 3 2 472 6 21978303117068169945763235144235587415744706656713493917518828945594434947972317896285518688776949326030676077151254014042488347460207021916155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96762277.2 (lucasChecks_of_half (96762277) (runP 96762277 444) 3 472 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96762277 444) (runQ 96762277 444 1) 2 472 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain297 : intervalExcluded (runQ 95357623 52 1) 21978303117068169945763235144235587415744706656713493917518828945594434947972317896285518688776949326030676077151254014042488347460207021916155 :=
  intervalExcluded_join _ 8805032536945771514828054469003555252335205040275035828204886063524236078274698078832998678982677179559011469032541412559896079515811703685130 _ _ widereplayChain296 rw297 (by decide +kernel)
private theorem smallPrime5153 : IsPrimeNat 5153 :=
  primeNatOfCompact 5153 5 13 [2,2,2,2,2,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61837 : IsPrimeNat 61837 :=
  primeNatOfCompact 61837 6 16 [2,2,3,5153]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5153 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime487 : IsPrimeNat 487 :=
  primeNatOfCompact 487 3 9 [2,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime120458477 : IsPrimeNat 120458477 :=
  primeNatOfCompact 120458477 2 27 [2,2,487,61837]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime487 (PrimeFactors.cons smallPrime61837 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw298 : intervalExcluded (runQ 120458477 443 3) 54721178595794814891423274548768507985833636070376254222564062927329035332815073211772342612506076278461940194606510906552865836865400676024330 :=
  replay_one_prime 120458477 443 3 3 3 473 24 54721178595794814891423274548768507985833636070376254222564062927329035332815073211772342612506076278461940194606510906552865836865400676024330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120458477.2 (lucasChecks_of_half (120458477) (runP 120458477 443) 3 473 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120458477 443) (runQ 120458477 443 3) 3 473 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain298 : intervalExcluded (runQ 95357623 52 1) 54721178595794814891423274548768507985833636070376254222564062927329035332815073211772342612506076278461940194606510906552865836865400676024330 :=
  intervalExcluded_join _ 21978303117068169945763235144235587415744706656713493917518828945594434947972317896285518688776949326030676077151254014042488347460207021916155 _ _ widereplayChain297 rw298 (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime25321 : IsPrimeNat 25321 :=
  primeNatOfCompact 25321 19 15 [2,2,2,3,5,211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime211 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75152729 : IsPrimeNat 75152729 :=
  primeNatOfCompact 75152729 3 27 [2,2,2,7,53,25321]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime25321 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw299 : intervalExcluded (runQ 75152729 445 3) 136559784184233651339964983168638167802625998357313169802851241637946516165847788502240036591291824531654297049080916930261764820795589719490570 :=
  replay_one_prime 75152729 445 3 3 3 475 24 136559784184233651339964983168638167802625998357313169802851241637946516165847788502240036591291824531654297049080916930261764820795589719490570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75152729.2 (lucasChecks_of_half (75152729) (runP 75152729 445) 3 475 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75152729 445) (runQ 75152729 445 3) 3 475 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain299 : intervalExcluded (runQ 95357623 52 1) 136559784184233651339964983168638167802625998357313169802851241637946516165847788502240036591291824531654297049080916930261764820795589719490570 :=
  intervalExcluded_join _ 54721178595794814891423274548768507985833636070376254222564062927329035332815073211772342612506076278461940194606510906552865836865400676024330 _ _ widereplayChain298 rw299 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime222953 : IsPrimeNat 222953 :=
  primeNatOfCompact 222953 3 18 [2,2,2,29,31,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92302543 : IsPrimeNat 92302543 :=
  primeNatOfCompact 92302543 5 27 [2,3,3,23,222953]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime222953 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw300 : intervalExcluded (runQ 92302543 448 1) 335445313016801998630126271992531388581859794507098424069044206069747613292881503469632262423611711010028008816754064790778643544065371579351035 :=
  replay_one_prime 92302543 448 1 3 2 476 6 335445313016801998630126271992531388581859794507098424069044206069747613292881503469632262423611711010028008816754064790778643544065371579351035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92302543.2 (lucasChecks_of_half (92302543) (runP 92302543 448) 3 476 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92302543 448) (runQ 92302543 448 1) 2 476 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain300 : intervalExcluded (runQ 95357623 52 1) 335445313016801998630126271992531388581859794507098424069044206069747613292881503469632262423611711010028008816754064790778643544065371579351035 :=
  intervalExcluded_join _ 136559784184233651339964983168638167802625998357313169802851241637946516165847788502240036591291824531654297049080916930261764820795589719490570 _ _ widereplayChain299 rw300 (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2287 : IsPrimeNat 2287 :=
  primeNatOfCompact 2287 19 12 [2,3,3,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime127 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13723 : IsPrimeNat 13723 :=
  primeNatOfCompact 13723 2 14 [2,3,2287]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2287 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime164677 : IsPrimeNat 164677 :=
  primeNatOfCompact 164677 2 18 [2,2,3,13723]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13723 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115273901 : IsPrimeNat 115273901 :=
  primeNatOfCompact 115273901 2 27 [2,2,5,5,7,164677]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime164677 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw301 : intervalExcluded (runQ 115273901 447 3) 837855351474180834361005882474248537806327532013751940364005333528192944146943089871089378870643605938583484001510883747586522482113646228930570 :=
  replay_one_prime 115273901 447 3 3 3 477 24 837855351474180834361005882474248537806327532013751940364005333528192944146943089871089378870643605938583484001510883747586522482113646228930570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115273901.2 (lucasChecks_of_half (115273901) (runP 115273901 447) 3 477 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115273901 447) (runQ 115273901 447 3) 3 477 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain301 : intervalExcluded (runQ 95357623 52 1) 837855351474180834361005882474248537806327532013751940364005333528192944146943089871089378870643605938583484001510883747586522482113646228930570 :=
  intervalExcluded_join _ 335445313016801998630126271992531388581859794507098424069044206069747613292881503469632262423611711010028008816754064790778643544065371579351035 _ _ widereplayChain300 rw301 (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2143 : IsPrimeNat 2143 :=
  primeNatOfCompact 2143 3 12 [2,3,3,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71961941 : IsPrimeNat 71961941 :=
  primeNatOfCompact 71961941 2 27 [2,2,5,23,73,2143]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime2143 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw302 : intervalExcluded (runQ 71961941 451 1) 2092189015771029184676155898125276676355568509317620068088441644220616511739933706716875365847674463713328979793654077069940756954274871472291835 :=
  replay_one_prime 71961941 451 1 3 2 479 6 2092189015771029184676155898125276676355568509317620068088441644220616511739933706716875365847674463713328979793654077069940756954274871472291835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71961941.2 (lucasChecks_of_half (71961941) (runP 71961941 451) 3 479 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71961941 451) (runQ 71961941 451 1) 2 479 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain302 : intervalExcluded (runQ 95357623 52 1) 2092189015771029184676155898125276676355568509317620068088441644220616511739933706716875365847674463713328979793654077069940756954274871472291835 :=
  intervalExcluded_join _ 837855351474180834361005882474248537806327532013751940364005333528192944146943089871089378870643605938583484001510883747586522482113646228930570 _ _ widereplayChain301 rw302 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29671 : IsPrimeNat 29671 :=
  primeNatOfCompact 29671 6 15 [2,3,5,23,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2136313 : IsPrimeNat 2136313 :=
  primeNatOfCompact 2136313 5 22 [2,2,2,3,3,29671]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29671 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89725147 : IsPrimeNat 89725147 :=
  primeNatOfCompact 89725147 2 27 [2,3,7,2136313]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime2136313 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw303 : intervalExcluded (runQ 89725147 452 1) 5217256910617263976700079153068077310523761685835970719560925560043371174395998507194977678030151267454684374657032714897163868857111153276354555 :=
  replay_one_prime 89725147 452 1 3 2 480 6 5217256910617263976700079153068077310523761685835970719560925560043371174395998507194977678030151267454684374657032714897163868857111153276354555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89725147.2 (lucasChecks_of_half (89725147) (runP 89725147 452) 3 480 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89725147 452) (runQ 89725147 452 1) 2 480 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain303 : intervalExcluded (runQ 95357623 52 1) 5217256910617263976700079153068077310523761685835970719560925560043371174395998507194977678030151267454684374657032714897163868857111153276354555 :=
  intervalExcluded_join _ 2092189015771029184676155898125276676355568509317620068088441644220616511739933706716875365847674463713328979793654077069940756954274871472291835 _ _ widereplayChain302 rw303 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime367 : IsPrimeNat 367 :=
  primeNatOfCompact 367 6 9 [2,3,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3671 : IsPrimeNat 3671 :=
  primeNatOfCompact 3671 13 12 [2,5,367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime367 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime111965501 : IsPrimeNat 111965501 :=
  primeNatOfCompact 111965501 2 27 [2,2,5,5,5,61,3671]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime3671 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw304 : intervalExcluded (runQ 111965501 451 3) 13020937905913359615905152857825308732668346579788363354522440188456010783023990927612250786381271234169139467787026776269335419549320943197224970 :=
  replay_one_prime 111965501 451 3 3 3 481 24 13020937905913359615905152857825308732668346579788363354522440188456010783023990927612250786381271234169139467787026776269335419549320943197224970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime111965501.2 (lucasChecks_of_half (111965501) (runP 111965501 451) 3 481 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111965501 451) (runQ 111965501 451 3) 3 481 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain304 : intervalExcluded (runQ 95357623 52 1) 13020937905913359615905152857825308732668346579788363354522440188456010783023990927612250786381271234169139467787026776269335419549320943197224970 :=
  intervalExcluded_join _ 5217256910617263976700079153068077310523761685835970719560925560043371174395998507194977678030151267454684374657032714897163868857111153276354555 _ _ widereplayChain303 rw304 (by decide +kernel)
private theorem smallPrime450913 : IsPrimeNat 450913 :=
  primeNatOfCompact 450913 13 19 [2,2,2,2,2,3,7,11,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69440603 : IsPrimeNat 69440603 :=
  primeNatOfCompact 69440603 5 27 [2,7,11,450913]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime450913 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw305 : intervalExcluded (runQ 69440603 453 3) 32302156351256123347648029735679482452640685652395430757591698668603966778934453871819822243051086330860404889689377263494359461411701611057643530 :=
  replay_one_prime 69440603 453 3 3 3 483 24 32302156351256123347648029735679482452640685652395430757591698668603966778934453871819822243051086330860404889689377263494359461411701611057643530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69440603.2 (lucasChecks_of_half (69440603) (runP 69440603 453) 3 483 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69440603 453) (runQ 69440603 453 3) 3 483 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain305 : intervalExcluded (runQ 95357623 52 1) 32302156351256123347648029735679482452640685652395430757591698668603966778934453871819822243051086330860404889689377263494359461411701611057643530 :=
  intervalExcluded_join _ 13020937905913359615905152857825308732668346579788363354522440188456010783023990927612250786381271234169139467787026776269335419549320943197224970 _ _ widereplayChain304 rw305 (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15451 : IsPrimeNat 15451 :=
  primeNatOfCompact 15451 3 14 [2,3,5,5,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86772817 : IsPrimeNat 86772817 :=
  primeNatOfCompact 86772817 5 27 [2,2,2,2,3,3,3,13,15451]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime15451 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw306 : intervalExcluded (runQ 86772817 456 1) 80729399823124672790496645447179486661937580895426104659968918452217808499806916158673417408797600327259582294782823822228526272368232331015618555 :=
  replay_one_prime 86772817 456 1 3 2 484 6 80729399823124672790496645447179486661937580895426104659968918452217808499806916158673417408797600327259582294782823822228526272368232331015618555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86772817.2 (lucasChecks_of_half (86772817) (runP 86772817 456) 3 484 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86772817 456) (runQ 86772817 456 1) 2 484 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain306 : intervalExcluded (runQ 95357623 52 1) 80729399823124672790496645447179486661937580895426104659968918452217808499806916158673417408797600327259582294782823822228526272368232331015618555 :=
  intervalExcluded_join _ 32302156351256123347648029735679482452640685652395430757591698668603966778934453871819822243051086330860404889689377263494359461411701611057643530 _ _ widereplayChain305 rw306 (by decide +kernel)
private theorem smallPrime619 : IsPrimeNat 619 :=
  primeNatOfCompact 619 2 10 [2,3,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2477 : IsPrimeNat 2477 :=
  primeNatOfCompact 2477 2 12 [2,2,619]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime619 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107561249 : IsPrimeNat 107561249 :=
  primeNatOfCompact 107561249 3 27 [2,2,2,2,2,23,59,2477]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime2477 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw307 : intervalExcluded (runQ 107561249 457 1) 200139983377413433242858406097586738771817145481183818301784006157128546426746711723446640198130561542167045673880259391967285083881539940007280635 :=
  replay_one_prime 107561249 457 1 3 2 485 6 200139983377413433242858406097586738771817145481183818301784006157128546426746711723446640198130561542167045673880259391967285083881539940007280635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime107561249.2 (lucasChecks_of_half (107561249) (runP 107561249 457) 3 485 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107561249 457) (runQ 107561249 457 1) 2 485 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain307 : intervalExcluded (runQ 95357623 52 1) 200139983377413433242858406097586738771817145481183818301784006157128546426746711723446640198130561542167045673880259391967285083881539940007280635 :=
  intervalExcluded_join _ 80729399823124672790496645447179486661937580895426104659968918452217808499806916158673417408797600327259582294782823822228526272368232331015618555 _ _ widereplayChain306 rw307 (by decide +kernel)
private theorem smallPrime373 : IsPrimeNat 373 :=
  primeNatOfCompact 373 2 9 [2,2,3,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1493 : IsPrimeNat 1493 :=
  primeNatOfCompact 1493 2 11 [2,2,373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime373 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4201303 : IsPrimeNat 4201303 :=
  primeNatOfCompact 4201303 6 23 [2,3,7,67,1493]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime1493 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67220849 : IsPrimeNat 67220849 :=
  primeNatOfCompact 67220849 3 27 [2,2,2,2,4201303]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4201303 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw308 : intervalExcluded (runQ 67220849 459 1) 500313253204250850846470376879560311962638730310827453902386689782801175651719338811632295579455926909558966167081535494935157681687141070468546555 :=
  replay_one_prime 67220849 459 1 3 2 487 6 500313253204250850846470376879560311962638730310827453902386689782801175651719338811632295579455926909558966167081535494935157681687141070468546555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67220849.2 (lucasChecks_of_half (67220849) (runP 67220849 459) 3 487 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67220849 459) (runQ 67220849 459 1) 2 487 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain308 : intervalExcluded (runQ 95357623 52 1) 500313253204250850846470376879560311962638730310827453902386689782801175651719338811632295579455926909558966167081535494935157681687141070468546555 :=
  intervalExcluded_join _ 200139983377413433242858406097586738771817145481183818301784006157128546426746711723446640198130561542167045673880259391967285083881539940007280635 _ _ widereplayChain307 rw308 (by decide +kernel)
private theorem smallPrime1427 : IsPrimeNat 1427 :=
  primeNatOfCompact 1427 2 11 [2,23,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19979 : IsPrimeNat 19979 :=
  primeNatOfCompact 19979 2 15 [2,7,1427]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1427 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime159833 : IsPrimeNat 159833 :=
  primeNatOfCompact 159833 3 18 [2,2,2,19979]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19979 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82473829 : IsPrimeNat 82473829 :=
  primeNatOfCompact 82473829 14 27 [2,2,3,43,159833]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime159833 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw309 : intervalExcluded (runQ 82473829 458 3) 1227677136038584896356078546890427128166540146865217375688034602033151687855024392957120346888135971890966882643230762749417596934174446506758635530 :=
  replay_one_prime 82473829 458 3 3 3 488 24 1227677136038584896356078546890427128166540146865217375688034602033151687855024392957120346888135971890966882643230762749417596934174446506758635530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82473829.2 (lucasChecks_of_half (82473829) (runP 82473829 458) 3 488 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82473829 458) (runQ 82473829 458 3) 3 488 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain309 : intervalExcluded (runQ 95357623 52 1) 1227677136038584896356078546890427128166540146865217375688034602033151687855024392957120346888135971890966882643230762749417596934174446506758635530 :=
  intervalExcluded_join _ 500313253204250850846470376879560311962638730310827453902386689782801175651719338811632295579455926909558966167081535494935157681687141070468546555 _ _ widereplayChain308 rw309 (by decide +kernel)
private theorem smallPrime11257 : IsPrimeNat 11257 :=
  primeNatOfCompact 11257 10 14 [2,2,2,3,7,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime67 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103046579 : IsPrimeNat 103046579 :=
  primeNatOfCompact 103046579 2 27 [2,23,199,11257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime199 (PrimeFactors.cons smallPrime11257 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw310 : intervalExcluded (runQ 103046579 461 1) 3067832075197910007805347805843950895170794226144592478081980090269429009329398581840621112380163835735195422021194325993718991911181058460132311035 :=
  replay_one_prime 103046579 461 1 3 2 489 6 3067832075197910007805347805843950895170794226144592478081980090269429009329398581840621112380163835735195422021194325993718991911181058460132311035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103046579.2 (lucasChecks_of_half (103046579) (runP 103046579 461) 3 489 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103046579 461) (runQ 103046579 461 1) 2 489 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain310 : intervalExcluded (runQ 95357623 52 1) 3067832075197910007805347805843950895170794226144592478081980090269429009329398581840621112380163835735195422021194325993718991911181058460132311035 :=
  intervalExcluded_join _ 1227677136038584896356078546890427128166540146865217375688034602033151687855024392957120346888135971890966882643230762749417596934174446506758635530 _ _ widereplayChain309 rw310 (by decide +kernel)
private theorem smallPrime1031 : IsPrimeNat 1031 :=
  primeNatOfCompact 1031 14 11 [2,5,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime51551 : IsPrimeNat 51551 :=
  primeNatOfCompact 51551 11 16 [2,5,5,1031]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1031 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime21445217 : IsPrimeNat 21445217 :=
  primeNatOfCompact 21445217 3 25 [2,2,2,2,2,13,51551]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime51551 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128671303 : IsPrimeNat 128671303 :=
  primeNatOfCompact 128671303 3 27 [2,3,21445217]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime21445217 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw311 : intervalExcluded (runQ 128671303 462 1) 7661427566671748774523689380239050465705271023561129196900506886987971753946588983449607907105098794158427285802510096755732036578489947948381634555 :=
  replay_one_prime 128671303 462 1 3 2 490 6 7661427566671748774523689380239050465705271023561129196900506886987971753946588983449607907105098794158427285802510096755732036578489947948381634555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128671303.2 (lucasChecks_of_half (128671303) (runP 128671303 462) 3 490 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128671303 462) (runQ 128671303 462 1) 2 490 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain311 : intervalExcluded (runQ 95357623 52 1) 7661427566671748774523689380239050465705271023561129196900506886987971753946588983449607907105098794158427285802510096755732036578489947948381634555 :=
  intervalExcluded_join _ 3067832075197910007805347805843950895170794226144592478081980090269429009329398581840621112380163835735195422021194325993718991911181058460132311035 _ _ widereplayChain310 rw311 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime301079 : IsPrimeNat 301079 :=
  primeNatOfCompact 301079 7 19 [2,29,29,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime179 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79484857 : IsPrimeNat 79484857 :=
  primeNatOfCompact 79484857 5 27 [2,2,2,3,11,301079]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime301079 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw312 : intervalExcluded (runQ 79484857 462 3) 18930949181505122934301541766487576552554748635878817049802056738004871080927308585264499923570932102072675152964313893104370750259987428233770434570 :=
  replay_one_prime 79484857 462 3 3 3 492 24 18930949181505122934301541766487576552554748635878817049802056738004871080927308585264499923570932102072675152964313893104370750259987428233770434570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79484857.2 (lucasChecks_of_half (79484857) (runP 79484857 462) 3 492 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79484857 462) (runQ 79484857 462 3) 3 492 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain312 : intervalExcluded (runQ 95357623 52 1) 18930949181505122934301541766487576552554748635878817049802056738004871080927308585264499923570932102072675152964313893104370750259987428233770434570 :=
  intervalExcluded_join _ 7661427566671748774523689380239050465705271023561129196900506886987971753946588983449607907105098794158427285802510096755732036578489947948381634555 _ _ widereplayChain311 rw312 (by decide +kernel)
private theorem smallPrime8513 : IsPrimeNat 8513 :=
  primeNatOfCompact 8513 5 14 [2,2,2,2,2,2,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17027 : IsPrimeNat 17027 :=
  primeNatOfCompact 17027 2 15 [2,8513]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime8513 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2917 : IsPrimeNat 2917 :=
  primeNatOfCompact 2917 5 12 [2,2,3,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99335519 : IsPrimeNat 99335519 :=
  primeNatOfCompact 99335519 17 27 [2,2917,17027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2917 (PrimeFactors.cons smallPrime17027 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw313 : intervalExcluded (runQ 99335519 465 1) 47317583073903915756875465068125371953559826663827659971713508985419974860167520955353919858807291398238287376880215285546357330566631984179749847035 :=
  replay_one_prime 99335519 465 1 3 2 493 6 47317583073903915756875465068125371953559826663827659971713508985419974860167520955353919858807291398238287376880215285546357330566631984179749847035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99335519.2 (lucasChecks_of_half (99335519) (runP 99335519 465) 3 493 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99335519 465) (runQ 99335519 465 1) 2 493 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain313 : intervalExcluded (runQ 95357623 52 1) 47317583073903915756875465068125371953559826663827659971713508985419974860167520955353919858807291398238287376880215285546357330566631984179749847035 :=
  intervalExcluded_join _ 18930949181505122934301541766487576552554748635878817049802056738004871080927308585264499923570932102072675152964313893104370750259987428233770434570 _ _ widereplayChain312 rw313 (by decide +kernel)
private theorem smallPrime463 : IsPrimeNat 463 :=
  primeNatOfCompact 463 3 9 [2,3,7,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime331 : IsPrimeNat 331 :=
  primeNatOfCompact 331 3 9 [2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124134931 : IsPrimeNat 124134931 :=
  primeNatOfCompact 124134931 2 27 [2,3,3,3,3,5,331,463]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime331 (PrimeFactors.cons smallPrime463 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw314 : intervalExcluded (runQ 124134931 464 3) 118261120877937537792691225216725416148567850886976425149198010223774812819745369473207522522786091448663057271331043626730180259716226020997511249930 :=
  replay_one_prime 124134931 464 3 3 3 494 24 118261120877937537792691225216725416148567850886976425149198010223774812819745369473207522522786091448663057271331043626730180259716226020997511249930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124134931.2 (lucasChecks_of_half (124134931) (runP 124134931 464) 3 494 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124134931 464) (runQ 124134931 464 3) 3 494 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain314 : intervalExcluded (runQ 95357623 52 1) 118261120877937537792691225216725416148567850886976425149198010223774812819745369473207522522786091448663057271331043626730180259716226020997511249930 :=
  intervalExcluded_join _ 47317583073903915756875465068125371953559826663827659971713508985419974860167520955353919858807291398238287376880215285546357330566631984179749847035 _ _ widereplayChain313 rw314 (by decide +kernel)
private theorem smallPrime46399 : IsPrimeNat 46399 :=
  primeNatOfCompact 46399 3 16 [2,3,11,19,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime556789 : IsPrimeNat 556789 :=
  primeNatOfCompact 556789 6 20 [2,2,3,46399]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime46399 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76836883 : IsPrimeNat 76836883 :=
  primeNatOfCompact 76836883 2 27 [2,3,23,556789]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime556789 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw315 : intervalExcluded (runQ 76836883 468 1) 292804477680724497206514544309987345745052811159626094381030752911829116366212022754646491656830412792293696541533910496634103198066796266296432394235 :=
  replay_one_prime 76836883 468 1 3 2 496 6 292804477680724497206514544309987345745052811159626094381030752911829116366212022754646491656830412792293696541533910496634103198066796266296432394235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76836883.2 (lucasChecks_of_half (76836883) (runP 76836883 468) 3 496 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76836883 468) (runQ 76836883 468 1) 2 496 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain315 : intervalExcluded (runQ 95357623 52 1) 292804477680724497206514544309987345745052811159626094381030752911829116366212022754646491656830412792293696541533910496634103198066796266296432394235 :=
  intervalExcluded_join _ 118261120877937537792691225216725416148567850886976425149198010223774812819745369473207522522786091448663057271331043626730180259716226020997511249930 _ _ widereplayChain314 rw315 (by decide +kernel)
private theorem smallPrime1181 : IsPrimeNat 1181 :=
  primeNatOfCompact 1181 7 11 [2,2,5,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6847439 : IsPrimeNat 6847439 :=
  primeNatOfCompact 6847439 11 23 [2,13,223,1181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime223 (PrimeFactors.cons smallPrime1181 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95864147 : IsPrimeNat 95864147 :=
  primeNatOfCompact 95864147 2 27 [2,7,6847439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime6847439 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw316 : intervalExcluded (runQ 95864147 467 3) 730624418761057557910213500809777525219068743633695718156058103207030520751620160919822221555360704727991722215774900742243140555106731049756204728330 :=
  replay_one_prime 95864147 467 3 3 3 497 24 730624418761057557910213500809777525219068743633695718156058103207030520751620160919822221555360704727991722215774900742243140555106731049756204728330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95864147.2 (lucasChecks_of_half (95864147) (runP 95864147 467) 3 497 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95864147 467) (runQ 95864147 467 3) 3 497 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain316 : intervalExcluded (runQ 95357623 52 1) 730624418761057557910213500809777525219068743633695718156058103207030520751620160919822221555360704727991722215774900742243140555106731049756204728330 :=
  intervalExcluded_join _ 292804477680724497206514544309987345745052811159626094381030752911829116366212022754646491656830412792293696541533910496634103198066796266296432394235 _ _ widereplayChain315 rw316 (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2153 : IsPrimeNat 2153 :=
  primeNatOfCompact 2153 3 12 [2,2,2,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime269 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12919 : IsPrimeNat 12919 :=
  primeNatOfCompact 12919 6 14 [2,3,2153]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2153 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119759131 : IsPrimeNat 119759131 :=
  primeNatOfCompact 119759131 3 27 [2,3,3,5,103,12919]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime103 (PrimeFactors.cons smallPrime12919 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw317 : intervalExcluded (runQ 119759131 468 3) 1825477996027114282387749090000180207592443447430522310385559281627620141567451642037519406039454278767470387604963440701189225698538572982233302302730 :=
  replay_one_prime 119759131 468 3 3 3 498 24 1825477996027114282387749090000180207592443447430522310385559281627620141567451642037519406039454278767470387604963440701189225698538572982233302302730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119759131.2 (lucasChecks_of_half (119759131) (runP 119759131 468) 3 498 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119759131 468) (runQ 119759131 468 3) 3 498 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain317 : intervalExcluded (runQ 95357623 52 1) 1825477996027114282387749090000180207592443447430522310385559281627620141567451642037519406039454278767470387604963440701189225698538572982233302302730 :=
  intervalExcluded_join _ 730624418761057557910213500809777525219068743633695718156058103207030520751620160919822221555360704727991722215774900742243140555106731049756204728330 _ _ widereplayChain316 rw317 (by decide +kernel)
#print axioms widereplayChain317
end Erdos287
