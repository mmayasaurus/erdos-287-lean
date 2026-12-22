module

public import CompactPrime
public import WideReplay222

@[expose] public section

namespace Erdos287
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1013 : IsPrimeNat 1013 :=
  primeNatOfCompact 1013 3 10 [2,2,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime467 : IsPrimeNat 467 :=
  primeNatOfCompact 467 2 9 [2,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime233 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106914047 : IsPrimeNat 106914047 :=
  primeNatOfCompact 106914047 5 27 [2,113,467,1013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 (PrimeFactors.cons smallPrime467 (PrimeFactors.cons smallPrime1013 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw222 : intervalExcluded (runQ 106914047 343 3) 38313627941312102675893804829517094122876588545389390464452092006388894306171787645122491074701245910657552875530 :=
  replay_one_prime 106914047 343 3 3 3 373 24 38313627941312102675893804829517094122876588545389390464452092006388894306171787645122491074701245910657552875530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106914047.2 (lucasChecks_of_half (106914047) (runP 106914047 343) 3 373 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106914047 343) (runQ 106914047 343 3) 3 373 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain222 : intervalExcluded (runQ 95357623 52 1) 38313627941312102675893804829517094122876588545389390464452092006388894306171787645122491074701245910657552875530 :=
  intervalExcluded_join _ 15371986872653849493690850759396817307796241370873555857606145972903753849775939375808514249921780984320349962235 _ _ widereplayChain221 rw222 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29527 : IsPrimeNat 29527 :=
  primeNatOfCompact 29527 3 15 [2,3,7,19,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11102153 : IsPrimeNat 11102153 :=
  primeNatOfCompact 11102153 3 24 [2,2,2,47,29527]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime29527 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime22204307 : IsPrimeNat 22204307 :=
  primeNatOfCompact 22204307 2 25 [2,11102153]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11102153 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime133225843 : IsPrimeNat 133225843 :=
  primeNatOfCompact 133225843 2 27 [2,3,22204307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime22204307 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw223 : intervalExcluded (runQ 133225843 346 1) 95485402042065798988948719280823522608410456933196912990914869973348251044647790983694195238667739508497983733755 :=
  replay_one_prime 133225843 346 1 3 2 374 6 95485402042065798988948719280823522608410456933196912990914869973348251044647790983694195238667739508497983733755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime133225843.2 (lucasChecks_of_half (133225843) (runP 133225843 346) 3 374 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 133225843 346) (runQ 133225843 346 1) 2 374 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain223 : intervalExcluded (runQ 95357623 52 1) 95485402042065798988948719280823522608410456933196912990914869973348251044647790983694195238667739508497983733755 :=
  intervalExcluded_join _ 38313627941312102675893804829517094122876588545389390464452092006388894306171787645122491074701245910657552875530 _ _ widereplayChain222 rw223 (by decide +kernel)
private theorem smallPrime241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime26029 : IsPrimeNat 26029 :=
  primeNatOfCompact 26029 6 15 [2,2,3,3,3,241]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime241 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83240743 : IsPrimeNat 83240743 :=
  primeNatOfCompact 83240743 10 27 [2,3,13,41,26029]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime26029 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw224 : intervalExcluded (runQ 83240743 348 1) 238640661080606541562022322706088658003128851932693340965989790023843905861628011459950925480839778715240014807035 :=
  replay_one_prime 83240743 348 1 3 2 376 6 238640661080606541562022322706088658003128851932693340965989790023843905861628011459950925480839778715240014807035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83240743.2 (lucasChecks_of_half (83240743) (runP 83240743 348) 3 376 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83240743 348) (runQ 83240743 348 1) 2 376 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain224 : intervalExcluded (runQ 95357623 52 1) 238640661080606541562022322706088658003128851932693340965989790023843905861628011459950925480839778715240014807035 :=
  intervalExcluded_join _ 95485402042065798988948719280823522608410456933196912990914869973348251044647790983694195238667739508497983733755 _ _ widereplayChain223 rw224 (by decide +kernel)
private theorem smallPrime10391137 : IsPrimeNat 10391137 :=
  primeNatOfCompact 10391137 10 24 [2,2,2,2,2,3,7,7,47,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103911371 : IsPrimeNat 103911371 :=
  primeNatOfCompact 103911371 2 27 [2,5,10391137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime10391137 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw225 : intervalExcluded (runQ 103911371 349 1) 595801463935327132898807044165718282948417250287690603202483751337484888814043934298068729622773685180518115573755 :=
  replay_one_prime 103911371 349 1 3 2 377 6 595801463935327132898807044165718282948417250287690603202483751337484888814043934298068729622773685180518115573755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103911371.2 (lucasChecks_of_half (103911371) (runP 103911371 349) 3 377 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103911371 349) (runQ 103911371 349 1) 2 377 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain225 : intervalExcluded (runQ 95357623 52 1) 595801463935327132898807044165718282948417250287690603202483751337484888814043934298068729622773685180518115573755 :=
  intervalExcluded_join _ 238640661080606541562022322706088658003128851932693340965989790023843905861628011459950925480839778715240014807035 _ _ widereplayChain224 rw225 (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7669 : IsPrimeNat 7669 :=
  primeNatOfCompact 7669 2 13 [2,2,3,3,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1409 : IsPrimeNat 1409 :=
  primeNatOfCompact 1409 3 11 [2,2,2,2,2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129667453 : IsPrimeNat 129667453 :=
  primeNatOfCompact 129667453 2 27 [2,2,3,1409,7669]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1409 (PrimeFactors.cons smallPrime7669 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw226 : intervalExcluded (runQ 129667453 350 1) 1486960619972288230992175363665006395988261866472118008515154925822641854249142138458165757222676131427072197263355 :=
  replay_one_prime 129667453 350 1 3 2 378 6 1486960619972288230992175363665006395988261866472118008515154925822641854249142138458165757222676131427072197263355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129667453.2 (lucasChecks_of_half (129667453) (runP 129667453 350) 3 378 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129667453 350) (runQ 129667453 350 1) 2 378 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain226 : intervalExcluded (runQ 95357623 52 1) 1486960619972288230992175363665006395988261866472118008515154925822641854249142138458165757222676131427072197263355 :=
  intervalExcluded_join _ 595801463935327132898807044165718282948417250287690603202483751337484888814043934298068729622773685180518115573755 _ _ widereplayChain225 rw226 (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80822503 : IsPrimeNat 80822503 :=
  primeNatOfCompact 80822503 3 27 [2,3,3,3,67,89,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime251 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw227 : intervalExcluded (runQ 80822503 352 1) 3707325975427068054347602132860312153575823924534967372562492903682321846268603833313869974375975852638763158077435 :=
  replay_one_prime 80822503 352 1 3 2 380 6 3707325975427068054347602132860312153575823924534967372562492903682321846268603833313869974375975852638763158077435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80822503.2 (lucasChecks_of_half (80822503) (runP 80822503 352) 3 380 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80822503 352) (runQ 80822503 352 1) 2 380 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain227 : intervalExcluded (runQ 95357623 52 1) 3707325975427068054347602132860312153575823924534967372562492903682321846268603833313869974375975852638763158077435 :=
  intervalExcluded_join _ 1486960619972288230992175363665006395988261866472118008515154925822641854249142138458165757222676131427072197263355 _ _ widereplayChain226 rw227 (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4297 : IsPrimeNat 4297 :=
  primeNatOfCompact 4297 5 13 [2,2,2,3,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime179 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime419 : IsPrimeNat 419 :=
  primeNatOfCompact 419 2 9 [2,11,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3600887 : IsPrimeNat 3600887 :=
  primeNatOfCompact 3600887 5 22 [2,419,4297]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime419 (PrimeFactors.cons smallPrime4297 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime50412419 : IsPrimeNat 50412419 :=
  primeNatOfCompact 50412419 7 26 [2,7,3600887]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime3600887 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100824839 : IsPrimeNat 100824839 :=
  primeNatOfCompact 100824839 11 27 [2,50412419]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime50412419 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw228 : intervalExcluded (runQ 100824839 353 1) 9249665148156871430265905897066750886792647871437147528303258919175334307481537221104220853773654864665377180221435 :=
  replay_one_prime 100824839 353 1 3 2 381 6 9249665148156871430265905897066750886792647871437147528303258919175334307481537221104220853773654864665377180221435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100824839.2 (lucasChecks_of_half (100824839) (runP 100824839 353) 3 381 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100824839 353) (runQ 100824839 353 1) 2 381 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain228 : intervalExcluded (runQ 95357623 52 1) 9249665148156871430265905897066750886792647871437147528303258919175334307481537221104220853773654864665377180221435 :=
  intervalExcluded_join _ 3707325975427068054347602132860312153575823924534967372562492903682321846268603833313869974375975852638763158077435 _ _ widereplayChain227 rw228 (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117979 : IsPrimeNat 117979 :=
  primeNatOfCompact 117979 10 17 [2,3,7,53,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126001573 : IsPrimeNat 126001573 :=
  primeNatOfCompact 126001573 2 27 [2,2,3,89,117979]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime117979 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw229 : intervalExcluded (runQ 126001573 352 3) 23118754663045757027636095730346501177850004930554510663771506639199731041346653840274034546484790298687005953884170 :=
  replay_one_prime 126001573 352 3 3 3 382 24 23118754663045757027636095730346501177850004930554510663771506639199731041346653840274034546484790298687005953884170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126001573.2 (lucasChecks_of_half (126001573) (runP 126001573 352) 3 382 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126001573 352) (runQ 126001573 352 3) 3 382 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain229 : intervalExcluded (runQ 95357623 52 1) 23118754663045757027636095730346501177850004930554510663771506639199731041346653840274034546484790298687005953884170 :=
  intervalExcluded_join _ 9249665148156871430265905897066750886792647871437147528303258919175334307481537221104220853773654864665377180221435 _ _ widereplayChain228 rw229 (by decide +kernel)
private theorem smallPrime8741 : IsPrimeNat 8741 :=
  primeNatOfCompact 8741 2 14 [2,2,5,19,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17483 : IsPrimeNat 17483 :=
  primeNatOfCompact 17483 2 15 [2,8741]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime8741 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78358807 : IsPrimeNat 78358807 :=
  primeNatOfCompact 78358807 3 27 [2,3,3,3,83,17483]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime17483 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw230 : intervalExcluded (runQ 78358807 354 3) 57509060929642600798243383566893899933151507919742217950942989603479644150816798719357000412664188293912408631541770 :=
  replay_one_prime 78358807 354 3 3 3 384 24 57509060929642600798243383566893899933151507919742217950942989603479644150816798719357000412664188293912408631541770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78358807.2 (lucasChecks_of_half (78358807) (runP 78358807 354) 3 384 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78358807 354) (runQ 78358807 354 3) 3 384 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain230 : intervalExcluded (runQ 95357623 52 1) 57509060929642600798243383566893899933151507919742217950942989603479644150816798719357000412664188293912408631541770 :=
  intervalExcluded_join _ 23118754663045757027636095730346501177850004930554510663771506639199731041346653840274034546484790298687005953884170 _ _ widereplayChain229 rw230 (by decide +kernel)
private theorem smallPrime617 : IsPrimeNat 617 :=
  primeNatOfCompact 617 3 10 [2,2,2,7,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97800671 : IsPrimeNat 97800671 :=
  primeNatOfCompact 97800671 11 27 [2,5,11,11,131,617]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime131 (PrimeFactors.cons smallPrime617 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw231 : intervalExcluded (runQ 97800671 357 1) 143555650292096206831054447629673504326554451478890000523628938505057462980290348545634578865036434585201859425730555 :=
  replay_one_prime 97800671 357 1 3 2 385 6 143555650292096206831054447629673504326554451478890000523628938505057462980290348545634578865036434585201859425730555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97800671.2 (lucasChecks_of_half (97800671) (runP 97800671 357) 3 385 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97800671 357) (runQ 97800671 357 1) 2 385 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain231 : intervalExcluded (runQ 95357623 52 1) 143555650292096206831054447629673504326554451478890000523628938505057462980290348545634578865036434585201859425730555 :=
  intervalExcluded_join _ 57509060929642600798243383566893899933151507919742217950942989603479644150816798719357000412664188293912408631541770 _ _ widereplayChain230 rw231 (by decide +kernel)
private theorem smallPrime3121 : IsPrimeNat 3121 :=
  primeNatOfCompact 3121 7 12 [2,2,2,2,3,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6791297 : IsPrimeNat 6791297 :=
  primeNatOfCompact 6791297 3 23 [2,2,2,2,2,2,2,17,3121]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime3121 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122243347 : IsPrimeNat 122243347 :=
  primeNatOfCompact 122243347 2 27 [2,3,3,6791297]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6791297 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw232 : intervalExcluded (runQ 122243347 358 1) 358867132362872397246279817803857515171792576485055271427333132078723686917020993404328548203877150099340974190755835 :=
  replay_one_prime 122243347 358 1 3 2 386 6 358867132362872397246279817803857515171792576485055271427333132078723686917020993404328548203877150099340974190755835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122243347.2 (lucasChecks_of_half (122243347) (runP 122243347 358) 3 386 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122243347 358) (runQ 122243347 358 1) 2 386 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain232 : intervalExcluded (runQ 95357623 52 1) 358867132362872397246279817803857515171792576485055271427333132078723686917020993404328548203877150099340974190755835 :=
  intervalExcluded_join _ 143555650292096206831054447629673504326554451478890000523628938505057462980290348545634578865036434585201859425730555 _ _ widereplayChain231 rw232 (by decide +kernel)
private theorem smallPrime3137 : IsPrimeNat 3137 :=
  primeNatOfCompact 3137 3 12 [2,2,2,2,2,2,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76342033 : IsPrimeNat 76342033 :=
  primeNatOfCompact 76342033 10 27 [2,2,2,2,3,3,13,13,3137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime3137 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw233 : intervalExcluded (runQ 76342033 360 1) 896462576780126039100176240364756306960181302731415347720458703446569809790986332864921716183784795121155899958231035 :=
  replay_one_prime 76342033 360 1 3 2 388 6 896462576780126039100176240364756306960181302731415347720458703446569809790986332864921716183784795121155899958231035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76342033.2 (lucasChecks_of_half (76342033) (runP 76342033 360) 3 388 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76342033 360) (runQ 76342033 360 1) 2 388 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain233 : intervalExcluded (runQ 95357623 52 1) 896462576780126039100176240364756306960181302731415347720458703446569809790986332864921716183784795121155899958231035 :=
  intervalExcluded_join _ 358867132362872397246279817803857515171792576485055271427333132078723686917020993404328548203877150099340974190755835 _ _ widereplayChain232 rw233 (by decide +kernel)
private theorem smallPrime2053 : IsPrimeNat 2053 :=
  primeNatOfCompact 2053 2 12 [2,2,3,3,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1354981 : IsPrimeNat 1354981 :=
  primeNatOfCompact 1354981 2 21 [2,2,3,5,11,2053]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime2053 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94848671 : IsPrimeNat 94848671 :=
  primeNatOfCompact 94848671 7 27 [2,5,7,1354981]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1354981 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw234 : intervalExcluded (runQ 94848671 359 3) 2227561427630055752409573694857554840176741074818466405794783786601288597263262335479104867408264581249727030320168970 :=
  replay_one_prime 94848671 359 3 3 3 389 24 2227561427630055752409573694857554840176741074818466405794783786601288597263262335479104867408264581249727030320168970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94848671.2 (lucasChecks_of_half (94848671) (runP 94848671 359) 3 389 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94848671 359) (runQ 94848671 359 3) 3 389 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain234 : intervalExcluded (runQ 95357623 52 1) 2227561427630055752409573694857554840176741074818466405794783786601288597263262335479104867408264581249727030320168970 :=
  intervalExcluded_join _ 896462576780126039100176240364756306960181302731415347720458703446569809790986332864921716183784795121155899958231035 _ _ widereplayChain233 rw234 (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7507 : IsPrimeNat 7507 :=
  primeNatOfCompact 7507 2 13 [2,3,3,3,139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime139 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3948683 : IsPrimeNat 3948683 :=
  primeNatOfCompact 3948683 2 22 [2,263,7507]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime263 (PrimeFactors.cons smallPrime7507 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime118460491 : IsPrimeNat 118460491 :=
  primeNatOfCompact 118460491 2 27 [2,3,5,3948683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3948683 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw235 : intervalExcluded (runQ 118460491 360 3) 5564190149795928522558055304612757756548075924076221717380844115351450068594156949709110480497358149651924118740664330 :=
  replay_one_prime 118460491 360 3 3 3 390 24 5564190149795928522558055304612757756548075924076221717380844115351450068594156949709110480497358149651924118740664330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime118460491.2 (lucasChecks_of_half (118460491) (runP 118460491 360) 3 390 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 118460491 360) (runQ 118460491 360 3) 3 390 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain235 : intervalExcluded (runQ 95357623 52 1) 5564190149795928522558055304612757756548075924076221717380844115351450068594156949709110480497358149651924118740664330 :=
  intervalExcluded_join _ 2227561427630055752409573694857554840176741074818466405794783786601288597263262335479104867408264581249727030320168970 _ _ widereplayChain234 rw235 (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime719 : IsPrimeNat 719 :=
  primeNatOfCompact 719 11 10 [2,359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime359 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73829797 : IsPrimeNat 73829797 :=
  primeNatOfCompact 73829797 2 27 [2,2,3,43,199,719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime199 (PrimeFactors.cons smallPrime719 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw236 : intervalExcluded (runQ 73829797 364 1) 13871393770563824330154807271711648359658406825787506213230843107852461702862355449232869913588064098944083503622389755 :=
  replay_one_prime 73829797 364 1 3 2 392 6 13871393770563824330154807271711648359658406825787506213230843107852461702862355449232869913588064098944083503622389755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73829797.2 (lucasChecks_of_half (73829797) (runP 73829797 364) 3 392 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73829797 364) (runQ 73829797 364 1) 2 392 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain236 : intervalExcluded (runQ 95357623 52 1) 13871393770563824330154807271711648359658406825787506213230843107852461702862355449232869913588064098944083503622389755 :=
  intervalExcluded_join _ 5564190149795928522558055304612757756548075924076221717380844115351450068594156949709110480497358149651924118740664330 _ _ widereplayChain235 rw236 (by decide +kernel)
private theorem smallPrime79379 : IsPrimeNat 79379 :=
  primeNatOfCompact 79379 2 17 [2,13,43,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime577 : IsPrimeNat 577 :=
  primeNatOfCompact 577 5 10 [2,2,2,2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91603367 : IsPrimeNat 91603367 :=
  primeNatOfCompact 91603367 5 27 [2,577,79379]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime577 (PrimeFactors.cons smallPrime79379 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw237 : intervalExcluded (runQ 91603367 363 3) 34421505299993491707384756247531625824861391264503083915166803910568239303725711089264635284251579954231736372266270730 :=
  replay_one_prime 91603367 363 3 3 3 393 24 34421505299993491707384756247531625824861391264503083915166803910568239303725711089264635284251579954231736372266270730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91603367.2 (lucasChecks_of_half (91603367) (runP 91603367 363) 3 393 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91603367 363) (runQ 91603367 363 3) 3 393 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain237 : intervalExcluded (runQ 95357623 52 1) 34421505299993491707384756247531625824861391264503083915166803910568239303725711089264635284251579954231736372266270730 :=
  intervalExcluded_join _ 13871393770563824330154807271711648359658406825787506213230843107852461702862355449232869913588064098944083503622389755 _ _ widereplayChain236 rw237 (by decide +kernel)
private theorem smallPrime2237 : IsPrimeNat 2237 :=
  primeNatOfCompact 2237 2 12 [2,2,13,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime43 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime595043 : IsPrimeNat 595043 :=
  primeNatOfCompact 595043 2 20 [2,7,19,2237]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime2237 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114248257 : IsPrimeNat 114248257 :=
  primeNatOfCompact 114248257 10 27 [2,2,2,2,2,2,3,595043]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime595043 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw238 : intervalExcluded (runQ 114248257 366 1) 85861406903100374878418222981920496500234564927389695368567472220605280153284236769027409068193804694255739630507786235 :=
  replay_one_prime 114248257 366 1 3 2 394 6 85861406903100374878418222981920496500234564927389695368567472220605280153284236769027409068193804694255739630507786235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114248257.2 (lucasChecks_of_half (114248257) (runP 114248257 366) 3 394 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114248257 366) (runQ 114248257 366 1) 2 394 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain238 : intervalExcluded (runQ 95357623 52 1) 85861406903100374878418222981920496500234564927389695368567472220605280153284236769027409068193804694255739630507786235 :=
  intervalExcluded_join _ 34421505299993491707384756247531625824861391264503083915166803910568239303725711089264635284251579954231736372266270730 _ _ widereplayChain237 rw238 (by decide +kernel)
private theorem smallPrime421 : IsPrimeNat 421 :=
  primeNatOfCompact 421 2 9 [2,2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71240779 : IsPrimeNat 71240779 :=
  primeNatOfCompact 71240779 2 27 [2,3,3,7,17,79,421]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime421 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw239 : intervalExcluded (runQ 71240779 366 3) 214159363982694220762791838234441303966448576564395913178069362933275385011193945334184159829056850097682828246510469130 :=
  replay_one_prime 71240779 366 3 3 3 396 24 214159363982694220762791838234441303966448576564395913178069362933275385011193945334184159829056850097682828246510469130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71240779.2 (lucasChecks_of_half (71240779) (runP 71240779 366) 3 396 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71240779 366) (runQ 71240779 366 3) 3 396 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain239 : intervalExcluded (runQ 95357623 52 1) 214159363982694220762791838234441303966448576564395913178069362933275385011193945334184159829056850097682828246510469130 :=
  intervalExcluded_join _ 85861406903100374878418222981920496500234564927389695368567472220605280153284236769027409068193804694255739630507786235 _ _ widereplayChain238 rw239 (by decide +kernel)
private theorem smallPrime659 : IsPrimeNat 659 :=
  primeNatOfCompact 659 2 10 [2,7,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1319 : IsPrimeNat 1319 :=
  primeNatOfCompact 1319 13 11 [2,659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime659 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime443 : IsPrimeNat 443 :=
  primeNatOfCompact 443 2 9 [2,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime44408093 : IsPrimeNat 44408093 :=
  primeNatOfCompact 44408093 2 26 [2,2,19,443,1319]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime443 (PrimeFactors.cons smallPrime1319 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88816187 : IsPrimeNat 88816187 :=
  primeNatOfCompact 88816187 2 27 [2,44408093]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime44408093 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw240 : intervalExcluded (runQ 88816187 367 3) 533986808855305601728117053484322193995322215722183637740939717609001864442026905462914093957771046605393417728656670730 :=
  replay_one_prime 88816187 367 3 3 3 397 24 533986808855305601728117053484322193995322215722183637740939717609001864442026905462914093957771046605393417728656670730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88816187.2 (lucasChecks_of_half (88816187) (runP 88816187 367) 3 397 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88816187 367) (runQ 88816187 367 3) 3 397 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain240 : intervalExcluded (runQ 95357623 52 1) 533986808855305601728117053484322193995322215722183637740939717609001864442026905462914093957771046605393417728656670730 :=
  intervalExcluded_join _ 214159363982694220762791838234441303966448576564395913178069362933275385011193945334184159829056850097682828246510469130 _ _ widereplayChain239 rw240 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1087 : IsPrimeNat 1087 :=
  primeNatOfCompact 1087 3 11 [2,3,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4349 : IsPrimeNat 4349 :=
  primeNatOfCompact 4349 2 13 [2,2,1087]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1087 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110586373 : IsPrimeNat 110586373 :=
  primeNatOfCompact 110586373 2 27 [2,2,3,13,163,4349]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime163 (PrimeFactors.cons smallPrime4349 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw241 : intervalExcluded (runQ 110586373 370 1) 1329750047052853739413402132750378121892241620393810964609783056370653433678287140238469270502934678078544855898532085755 :=
  replay_one_prime 110586373 370 1 3 2 398 6 1329750047052853739413402132750378121892241620393810964609783056370653433678287140238469270502934678078544855898532085755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110586373.2 (lucasChecks_of_half (110586373) (runP 110586373 370) 3 398 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110586373 370) (runQ 110586373 370 1) 2 398 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain241 : intervalExcluded (runQ 95357623 52 1) 1329750047052853739413402132750378121892241620393810964609783056370653433678287140238469270502934678078544855898532085755 :=
  intervalExcluded_join _ 533986808855305601728117053484322193995322215722183637740939717609001864442026905462914093957771046605393417728656670730 _ _ widereplayChain240 rw241 (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2869693 : IsPrimeNat 2869693 :=
  primeNatOfCompact 2869693 6 22 [2,2,3,7,127,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime127 (PrimeFactors.cons smallPrime269 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68872633 : IsPrimeNat 68872633 :=
  primeNatOfCompact 68872633 17 27 [2,2,2,3,2869693]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2869693 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw242 : intervalExcluded (runQ 68872633 372 1) 3312646377231448840348417263683440381947009788220769589285492766854170211655807186234912561934781801959515031181553827835 :=
  replay_one_prime 68872633 372 1 3 2 400 6 3312646377231448840348417263683440381947009788220769589285492766854170211655807186234912561934781801959515031181553827835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68872633.2 (lucasChecks_of_half (68872633) (runP 68872633 372) 3 400 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68872633 372) (runQ 68872633 372 1) 2 400 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain242 : intervalExcluded (runQ 95357623 52 1) 3312646377231448840348417263683440381947009788220769589285492766854170211655807186234912561934781801959515031181553827835 :=
  intervalExcluded_join _ 1329750047052853739413402132750378121892241620393810964609783056370653433678287140238469270502934678078544855898532085755 _ _ widereplayChain241 rw242 (by decide +kernel)
private theorem smallPrime13633 : IsPrimeNat 13633 :=
  primeNatOfCompact 13633 5 14 [2,2,2,2,2,2,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime631 : IsPrimeNat 631 :=
  primeNatOfCompact 631 3 10 [2,3,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86024231 : IsPrimeNat 86024231 :=
  primeNatOfCompact 86024231 13 27 [2,5,631,13633]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime631 (PrimeFactors.cons smallPrime13633 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw243 : intervalExcluded (runQ 86024231 373 1) 8275213093022631950394995561604046306501387852593484037308994843414576050861829251689336125502257962647124981858445557755 :=
  replay_one_prime 86024231 373 1 3 2 401 6 8275213093022631950394995561604046306501387852593484037308994843414576050861829251689336125502257962647124981858445557755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86024231.2 (lucasChecks_of_half (86024231) (runP 86024231 373) 3 401 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86024231 373) (runQ 86024231 373 1) 2 401 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain243 : intervalExcluded (runQ 95357623 52 1) 8275213093022631950394995561604046306501387852593484037308994843414576050861829251689336125502257962647124981858445557755 :=
  intervalExcluded_join _ 3312646377231448840348417263683440381947009788220769589285492766854170211655807186234912561934781801959515031181553827835 _ _ widereplayChain242 rw243 (by decide +kernel)
private theorem smallPrime107308651 : IsPrimeNat 107308651 :=
  primeNatOfCompact 107308651 3 27 [2,3,5,5,43,127,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime127 (PrimeFactors.cons smallPrime131 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw244 : intervalExcluded (runQ 107308651 372 3) 20645391267718421035728547015240801287539471526100445429931524916805693729593241801629639228352160437811327155755202641930 :=
  replay_one_prime 107308651 372 3 3 3 402 24 20645391267718421035728547015240801287539471526100445429931524916805693729593241801629639228352160437811327155755202641930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime107308651.2 (lucasChecks_of_half (107308651) (runP 107308651 372) 3 402 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107308651 372) (runQ 107308651 372 3) 3 402 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain244 : intervalExcluded (runQ 95357623 52 1) 20645391267718421035728547015240801287539471526100445429931524916805693729593241801629639228352160437811327155755202641930 :=
  intervalExcluded_join _ 8275213093022631950394995561604046306501387852593484037308994843414576050861829251689336125502257962647124981858445557755 _ _ widereplayChain243 rw244 (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19471 : IsPrimeNat 19471 :=
  primeNatOfCompact 19471 11 15 [2,3,5,11,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime133726829 : IsPrimeNat 133726829 :=
  primeNatOfCompact 133726829 2 27 [2,2,17,101,19471]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime19471 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw245 : intervalExcluded (runQ 133726829 375 1) 51456106883615087286762635700742655456581422117051929072005285282337846770689302318452939761986968052515364876234113679355 :=
  replay_one_prime 133726829 375 1 3 2 403 6 51456106883615087286762635700742655456581422117051929072005285282337846770689302318452939761986968052515364876234113679355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime133726829.2 (lucasChecks_of_half (133726829) (runP 133726829 375) 3 403 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 133726829 375) (runQ 133726829 375 1) 2 403 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain245 : intervalExcluded (runQ 95357623 52 1) 51456106883615087286762635700742655456581422117051929072005285282337846770689302318452939761986968052515364876234113679355 :=
  intervalExcluded_join _ 20645391267718421035728547015240801287539471526100445429931524916805693729593241801629639228352160437811327155755202641930 _ _ widereplayChain244 rw245 (by decide +kernel)
#print axioms widereplayChain245
end Erdos287
