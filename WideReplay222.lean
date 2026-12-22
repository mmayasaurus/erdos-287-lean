module

public import CompactPrime
public import WideReplay198

@[expose] public section

namespace Erdos287
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1429 : IsPrimeNat 1429 :=
  primeNatOfCompact 1429 6 11 [2,2,3,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82883 : IsPrimeNat 82883 :=
  primeNatOfCompact 82883 2 17 [2,29,1429]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime1429 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68129827 : IsPrimeNat 68129827 :=
  primeNatOfCompact 68129827 2 27 [2,3,137,82883]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime137 (PrimeFactors.cons smallPrime82883 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw198 : intervalExcluded (runQ 68129827 314 1) 11369095877463624187197544883013782674638002565646592618403339367400755990111131298613222891449053347835 :=
  replay_one_prime 68129827 314 1 3 2 342 6 11369095877463624187197544883013782674638002565646592618403339367400755990111131298613222891449053347835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68129827.2 (lucasChecks_of_half (68129827) (runP 68129827 314) 3 342 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68129827 314) (runQ 68129827 314 1) 2 342 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain198 : intervalExcluded (runQ 95357623 52 1) 11369095877463624187197544883013782674638002565646592618403339367400755990111131298613222891449053347835 :=
  intervalExcluded_join _ 4554269914892336016334398737803332811461193662788576677302355820096456663293791298072311423156711587835 _ _ widereplayChain197 rw198 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3299 : IsPrimeNat 3299 :=
  primeNatOfCompact 3299 2 12 [2,17,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime97 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime379 : IsPrimeNat 379 :=
  primeNatOfCompact 379 2 9 [2,3,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85021829 : IsPrimeNat 85021829 :=
  primeNatOfCompact 85021829 2 27 [2,2,17,379,3299]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime379 (PrimeFactors.cons smallPrime3299 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw199 : intervalExcluded (runQ 85021829 315 1) 28375863205356949148400850930193110139740554193333438877939642286897785613398205055393473223281984143355 :=
  replay_one_prime 85021829 315 1 3 2 343 6 28375863205356949148400850930193110139740554193333438877939642286897785613398205055393473223281984143355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85021829.2 (lucasChecks_of_half (85021829) (runP 85021829 315) 3 343 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85021829 315) (runQ 85021829 315 1) 2 343 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain199 : intervalExcluded (runQ 95357623 52 1) 28375863205356949148400850930193110139740554193333438877939642286897785613398205055393473223281984143355 :=
  intervalExcluded_join _ 11369095877463624187197544883013782674638002565646592618403339367400755990111131298613222891449053347835 _ _ widereplayChain198 rw199 (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime105738499 : IsPrimeNat 105738499 :=
  primeNatOfCompact 105738499 3 27 [2,3,3,23,53,61,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime79 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw200 : intervalExcluded (runQ 105738499 314 3) 70580019706792535883254975088371087531364361729532627049497652844271303953823917193113258314556579512330 :=
  replay_one_prime 105738499 314 3 3 3 344 24 70580019706792535883254975088371087531364361729532627049497652844271303953823917193113258314556579512330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime105738499.2 (lucasChecks_of_half (105738499) (runP 105738499 314) 3 344 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105738499 314) (runQ 105738499 314 3) 3 344 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain200 : intervalExcluded (runQ 95357623 52 1) 70580019706792535883254975088371087531364361729532627049497652844271303953823917193113258314556579512330 :=
  intervalExcluded_join _ 28375863205356949148400850930193110139740554193333438877939642286897785613398205055393473223281984143355 _ _ widereplayChain199 rw200 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime369181 : IsPrimeNat 369181 :=
  primeNatOfCompact 369181 2 19 [2,2,3,3,5,7,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime293 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime132166799 : IsPrimeNat 132166799 :=
  primeNatOfCompact 132166799 7 27 [2,179,369181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime369181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw201 : intervalExcluded (runQ 132166799 317 1) 176441605776977939223110170274967658906700383414189208098989930516047588894428148541333922205479353712635 :=
  replay_one_prime 132166799 317 1 3 2 345 6 176441605776977939223110170274967658906700383414189208098989930516047588894428148541333922205479353712635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime132166799.2 (lucasChecks_of_half (132166799) (runP 132166799 317) 3 345 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 132166799 317) (runQ 132166799 317 1) 2 345 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain201 : intervalExcluded (runQ 95357623 52 1) 176441605776977939223110170274967658906700383414189208098989930516047588894428148541333922205479353712635 :=
  intervalExcluded_join _ 70580019706792535883254975088371087531364361729532627049497652844271303953823917193113258314556579512330 _ _ widereplayChain200 rw201 (by decide +kernel)
private theorem smallPrime26573 : IsPrimeNat 26573 :=
  primeNatOfCompact 26573 2 15 [2,2,7,13,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82482593 : IsPrimeNat 82482593 :=
  primeNatOfCompact 82482593 3 27 [2,2,2,2,2,97,26573]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime26573 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw202 : intervalExcluded (runQ 82482593 317 3) 440454373342852016289462601540371890152660584542007978164661161230164414995340454417100306178050537553930 :=
  replay_one_prime 82482593 317 3 3 3 347 24 440454373342852016289462601540371890152660584542007978164661161230164414995340454417100306178050537553930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82482593.2 (lucasChecks_of_half (82482593) (runP 82482593 317) 3 347 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82482593 317) (runQ 82482593 317 3) 3 347 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain202 : intervalExcluded (runQ 95357623 52 1) 440454373342852016289462601540371890152660584542007978164661161230164414995340454417100306178050537553930 :=
  intervalExcluded_join _ 176441605776977939223110170274967658906700383414189208098989930516047588894428148541333922205479353712635 _ _ widereplayChain201 rw202 (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime821 : IsPrimeNat 821 :=
  primeNatOfCompact 821 2 10 [2,2,5,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime673 : IsPrimeNat 673 :=
  primeNatOfCompact 673 5 10 [2,2,2,2,2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102771139 : IsPrimeNat 102771139 :=
  primeNatOfCompact 102771139 2 27 [2,3,31,673,821]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime673 (PrimeFactors.cons smallPrime821 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw203 : intervalExcluded (runQ 102771139 318 3) 1097589102854129215421601143363840989687892381215220846974812178581404153633720467377231449141444681400330 :=
  replay_one_prime 102771139 318 3 3 3 348 24 1097589102854129215421601143363840989687892381215220846974812178581404153633720467377231449141444681400330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102771139.2 (lucasChecks_of_half (102771139) (runP 102771139 318) 3 348 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102771139 318) (runQ 102771139 318 3) 3 348 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain203 : intervalExcluded (runQ 95357623 52 1) 1097589102854129215421601143363840989687892381215220846974812178581404153633720467377231449141444681400330 :=
  intervalExcluded_join _ 440454373342852016289462601540371890152660584542007978164661161230164414995340454417100306178050537553930 _ _ widereplayChain202 rw203 (by decide +kernel)
private theorem smallPrime12889 : IsPrimeNat 12889 :=
  primeNatOfCompact 12889 13 14 [2,2,2,3,3,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime179 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128116661 : IsPrimeNat 128116661 :=
  primeNatOfCompact 128116661 2 27 [2,2,5,7,71,12889]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime12889 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw204 : intervalExcluded (runQ 128116661 319 3) 2736555269814740598376850640169661167883878449739342040220161176222542728753512857101453759079058358927370 :=
  replay_one_prime 128116661 319 3 3 3 349 24 2736555269814740598376850640169661167883878449739342040220161176222542728753512857101453759079058358927370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128116661.2 (lucasChecks_of_half (128116661) (runP 128116661 319) 3 349 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128116661 319) (runQ 128116661 319 3) 3 349 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain204 : intervalExcluded (runQ 95357623 52 1) 2736555269814740598376850640169661167883878449739342040220161176222542728753512857101453759079058358927370 :=
  intervalExcluded_join _ 1097589102854129215421601143363840989687892381215220846974812178581404153633720467377231449141444681400330 _ _ widereplayChain203 rw204 (by decide +kernel)
private theorem smallPrime2341 : IsPrimeNat 2341 :=
  primeNatOfCompact 2341 7 12 [2,2,3,3,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime421381 : IsPrimeNat 421381 :=
  primeNatOfCompact 421381 6 19 [2,2,3,3,5,2341]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2341 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80062391 : IsPrimeNat 80062391 :=
  primeNatOfCompact 80062391 17 27 [2,5,19,421381]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime421381 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw205 : intervalExcluded (runQ 80062391 323 1) 6840489169633237923702097771713351747767941565055463020749323779949248566934496957855737983299685596528635 :=
  replay_one_prime 80062391 323 1 3 2 351 6 6840489169633237923702097771713351747767941565055463020749323779949248566934496957855737983299685596528635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80062391.2 (lucasChecks_of_half (80062391) (runP 80062391 323) 3 351 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80062391 323) (runQ 80062391 323 1) 2 351 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain205 : intervalExcluded (runQ 95357623 52 1) 6840489169633237923702097771713351747767941565055463020749323779949248566934496957855737983299685596528635 :=
  intervalExcluded_join _ 2736555269814740598376850640169661167883878449739342040220161176222542728753512857101453759079058358927370 _ _ widereplayChain204 rw205 (by decide +kernel)
private theorem smallPrime3067 : IsPrimeNat 3067 :=
  primeNatOfCompact 3067 2 12 [2,3,7,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime769 : IsPrimeNat 769 :=
  primeNatOfCompact 769 11 10 [2,2,2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99057967 : IsPrimeNat 99057967 :=
  primeNatOfCompact 99057967 3 27 [2,3,7,769,3067]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime769 (PrimeFactors.cons smallPrime3067 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw206 : intervalExcluded (runQ 99057967 324 1) 16926922665334506044148267290722175181847593814908485785269811146822430677050219267442914212001158120079355 :=
  replay_one_prime 99057967 324 1 3 2 352 6 16926922665334506044148267290722175181847593814908485785269811146822430677050219267442914212001158120079355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99057967.2 (lucasChecks_of_half (99057967) (runP 99057967 324) 3 352 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99057967 324) (runQ 99057967 324 1) 2 352 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain206 : intervalExcluded (runQ 95357623 52 1) 16926922665334506044148267290722175181847593814908485785269811146822430677050219267442914212001158120079355 :=
  intervalExcluded_join _ 6840489169633237923702097771713351747767941565055463020749323779949248566934496957855737983299685596528635 _ _ widereplayChain205 rw206 (by decide +kernel)
private theorem smallPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2383 : IsPrimeNat 2383 :=
  primeNatOfCompact 2383 5 12 [2,3,397]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime397 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109619 : IsPrimeNat 109619 :=
  primeNatOfCompact 109619 2 17 [2,23,2383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime2383 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime30912559 : IsPrimeNat 30912559 :=
  primeNatOfCompact 30912559 3 25 [2,3,47,109619]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime109619 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123650237 : IsPrimeNat 123650237 :=
  primeNatOfCompact 123650237 2 27 [2,2,30912559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime30912559 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw207 : intervalExcluded (runQ 123650237 323 3) 42258448515287687191013433854081516984716092004859506164905307560972563673416194243543938798675556218961930 :=
  replay_one_prime 123650237 323 3 3 3 353 24 42258448515287687191013433854081516984716092004859506164905307560972563673416194243543938798675556218961930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123650237.2 (lucasChecks_of_half (123650237) (runP 123650237 323) 3 353 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123650237 323) (runQ 123650237 323 3) 3 353 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain207 : intervalExcluded (runQ 95357623 52 1) 42258448515287687191013433854081516984716092004859506164905307560972563673416194243543938798675556218961930 :=
  intervalExcluded_join _ 16926922665334506044148267290722175181847593814908485785269811146822430677050219267442914212001158120079355 _ _ widereplayChain206 rw207 (by decide +kernel)
private theorem smallPrime677 : IsPrimeNat 677 :=
  primeNatOfCompact 677 2 10 [2,2,13,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9479 : IsPrimeNat 9479 :=
  primeNatOfCompact 9479 7 14 [2,7,677]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime677 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime18959 : IsPrimeNat 18959 :=
  primeNatOfCompact 18959 13 15 [2,9479]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime9479 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77163131 : IsPrimeNat 77163131 :=
  primeNatOfCompact 77163131 6 27 [2,5,11,37,18959]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime18959 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw208 : intervalExcluded (runQ 77163131 327 1) 105484446378922809809323426343042981139465921288255248901719318173975401863165212176213680974285057650851835 :=
  replay_one_prime 77163131 327 1 3 2 355 6 105484446378922809809323426343042981139465921288255248901719318173975401863165212176213680974285057650851835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77163131.2 (lucasChecks_of_half (77163131) (runP 77163131 327) 3 355 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77163131 327) (runQ 77163131 327 1) 2 355 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain208 : intervalExcluded (runQ 95357623 52 1) 105484446378922809809323426343042981139465921288255248901719318173975401863165212176213680974285057650851835 :=
  intervalExcluded_join _ 42258448515287687191013433854081516984716092004859506164905307560972563673416194243543938798675556218961930 _ _ widereplayChain207 rw208 (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3407 : IsPrimeNat 3407 :=
  primeNatOfCompact 3407 5 12 [2,13,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime131 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime20443 : IsPrimeNat 20443 :=
  primeNatOfCompact 20443 2 15 [2,3,3407]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3407 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5356067 : IsPrimeNat 5356067 :=
  primeNatOfCompact 5356067 2 23 [2,131,20443]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 (PrimeFactors.cons smallPrime20443 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96409207 : IsPrimeNat 96409207 :=
  primeNatOfCompact 96409207 5 27 [2,3,3,5356067]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5356067 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw209 : intervalExcluded (runQ 96409207 328 1) 263588884858131783375371140402679714449945424711319890847933073159865856950104334566089736438554049862696955 :=
  replay_one_prime 96409207 328 1 3 2 356 6 263588884858131783375371140402679714449945424711319890847933073159865856950104334566089736438554049862696955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96409207.2 (lucasChecks_of_half (96409207) (runP 96409207 328) 3 356 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96409207 328) (runQ 96409207 328 1) 2 356 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain209 : intervalExcluded (runQ 95357623 52 1) 263588884858131783375371140402679714449945424711319890847933073159865856950104334566089736438554049862696955 :=
  intervalExcluded_join _ 105484446378922809809323426343042981139465921288255248901719318173975401863165212176213680974285057650851835 _ _ widereplayChain208 rw209 (by decide +kernel)
private theorem smallPrime782209 : IsPrimeNat 782209 :=
  primeNatOfCompact 782209 17 20 [2,2,2,2,2,2,2,3,3,7,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime97 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime120460187 : IsPrimeNat 120460187 :=
  primeNatOfCompact 120460187 2 27 [2,7,11,782209]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime782209 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw210 : intervalExcluded (runQ 120460187 327 3) 658691578308117877082853689841262851664095276720199867806434847168115842361919184987005100252902917375262730 :=
  replay_one_prime 120460187 327 3 3 3 357 24 658691578308117877082853689841262851664095276720199867806434847168115842361919184987005100252902917375262730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120460187.2 (lucasChecks_of_half (120460187) (runP 120460187 327) 3 357 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120460187 327) (runQ 120460187 327 3) 3 357 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain210 : intervalExcluded (runQ 95357623 52 1) 658691578308117877082853689841262851664095276720199867806434847168115842361919184987005100252902917375262730 :=
  intervalExcluded_join _ 263588884858131783375371140402679714449945424711319890847933073159865856950104334566089736438554049862696955 _ _ widereplayChain209 rw210 (by decide +kernel)
private theorem smallPrime9377 : IsPrimeNat 9377 :=
  primeNatOfCompact 9377 3 14 [2,2,2,2,2,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime293 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime412589 : IsPrimeNat 412589 :=
  primeNatOfCompact 412589 2 19 [2,2,11,9377]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime9377 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75091199 : IsPrimeNat 75091199 :=
  primeNatOfCompact 75091199 7 27 [2,7,13,412589]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime412589 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw211 : intervalExcluded (runQ 75091199 329 3) 1642432794375753802324285148644325023523865510159189628129223893342804562435271781265855494549603622856949770 :=
  replay_one_prime 75091199 329 3 3 3 359 24 1642432794375753802324285148644325023523865510159189628129223893342804562435271781265855494549603622856949770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75091199.2 (lucasChecks_of_half (75091199) (runP 75091199 329) 3 359 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75091199 329) (runQ 75091199 329 3) 3 359 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain211 : intervalExcluded (runQ 95357623 52 1) 1642432794375753802324285148644325023523865510159189628129223893342804562435271781265855494549603622856949770 :=
  intervalExcluded_join _ 658691578308117877082853689841262851664095276720199867806434847168115842361919184987005100252902917375262730 _ _ widereplayChain210 rw211 (by decide +kernel)
private theorem smallPrime1759 : IsPrimeNat 1759 :=
  primeNatOfCompact 1759 6 11 [2,3,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime293 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15574187 : IsPrimeNat 15574187 :=
  primeNatOfCompact 15574187 2 24 [2,19,233,1759]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime233 (PrimeFactors.cons smallPrime1759 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93445123 : IsPrimeNat 93445123 :=
  primeNatOfCompact 93445123 3 27 [2,3,15574187]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime15574187 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw212 : intervalExcluded (runQ 93445123 332 1) 4087758260183753951669103368615601279057097118193124719738716293715252928688091693377194906380800768386007035 :=
  replay_one_prime 93445123 332 1 3 2 360 6 4087758260183753951669103368615601279057097118193124719738716293715252928688091693377194906380800768386007035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93445123.2 (lucasChecks_of_half (93445123) (runP 93445123 332) 3 360 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93445123 332) (runQ 93445123 332 1) 2 360 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain212 : intervalExcluded (runQ 95357623 52 1) 4087758260183753951669103368615601279057097118193124719738716293715252928688091693377194906380800768386007035 :=
  intervalExcluded_join _ 1642432794375753802324285148644325023523865510159189628129223893342804562435271781265855494549603622856949770 _ _ widereplayChain211 rw212 (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116797601 : IsPrimeNat 116797601 :=
  primeNatOfCompact 116797601 3 27 [2,2,2,2,2,5,5,83,1759]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime1759 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw213 : intervalExcluded (runQ 116797601 333 1) 10218625497606681532844067619779812811983788290994499990315800856199909313169681141186661034727240333483048955 :=
  replay_one_prime 116797601 333 1 3 2 361 6 10218625497606681532844067619779812811983788290994499990315800856199909313169681141186661034727240333483048955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116797601.2 (lucasChecks_of_half (116797601) (runP 116797601 333) 3 361 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116797601 333) (runQ 116797601 333 1) 2 361 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain213 : intervalExcluded (runQ 95357623 52 1) 10218625497606681532844067619779812811983788290994499990315800856199909313169681141186661034727240333483048955 :=
  intervalExcluded_join _ 4087758260183753951669103368615601279057097118193124719738716293715252928688091693377194906380800768386007035 _ _ widereplayChain212 rw213 (by decide +kernel)
private theorem smallPrime1871 : IsPrimeNat 1871 :=
  primeNatOfCompact 1871 14 11 [2,5,11,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72871709 : IsPrimeNat 72871709 :=
  primeNatOfCompact 72871709 2 27 [2,2,7,13,107,1871]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime1871 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw214 : intervalExcluded (runQ 72871709 333 3) 25502191732228277295424478383418754065311815199319325878783960916969540745813464841400031070990314328618434570 :=
  replay_one_prime 72871709 333 3 3 3 363 24 25502191732228277295424478383418754065311815199319325878783960916969540745813464841400031070990314328618434570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72871709.2 (lucasChecks_of_half (72871709) (runP 72871709 333) 3 363 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72871709 333) (runQ 72871709 333 3) 3 363 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain214 : intervalExcluded (runQ 95357623 52 1) 25502191732228277295424478383418754065311815199319325878783960916969540745813464841400031070990314328618434570 :=
  intervalExcluded_join _ 10218625497606681532844067619779812811983788290994499990315800856199909313169681141186661034727240333483048955 _ _ widereplayChain213 rw214 (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7589671 : IsPrimeNat 7589671 :=
  primeNatOfCompact 7589671 15 23 [2,3,5,11,109,211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime211 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91076053 : IsPrimeNat 91076053 :=
  primeNatOfCompact 91076053 5 27 [2,2,3,7589671]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7589671 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw215 : intervalExcluded (runQ 91076053 336 1) 63745972139080322407610241465466406625548039297923217024055236580875206106429222128137157426160010334872535035 :=
  replay_one_prime 91076053 336 1 3 2 364 6 63745972139080322407610241465466406625548039297923217024055236580875206106429222128137157426160010334872535035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91076053.2 (lucasChecks_of_half (91076053) (runP 91076053 336) 3 364 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91076053 336) (runQ 91076053 336 1) 2 364 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain215 : intervalExcluded (runQ 95357623 52 1) 63745972139080322407610241465466406625548039297923217024055236580875206106429222128137157426160010334872535035 :=
  intervalExcluded_join _ 25502191732228277295424478383418754065311815199319325878783960916969540745813464841400031070990314328618434570 _ _ widereplayChain214 rw215 (by decide +kernel)
private theorem smallPrime1217 : IsPrimeNat 1217 :=
  primeNatOfCompact 1217 3 11 [2,2,2,2,2,2,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31643 : IsPrimeNat 31643 :=
  primeNatOfCompact 31643 2 15 [2,13,1217]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime1217 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113598371 : IsPrimeNat 113598371 :=
  primeNatOfCompact 113598371 2 27 [2,5,359,31643]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime359 (PrimeFactors.cons smallPrime31643 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw216 : intervalExcluded (runQ 113598371 337 1) 159019596354508469172666528124437639999306167703338244950341506117025804093192581820679786116386268065101250555 :=
  replay_one_prime 113598371 337 1 3 2 365 6 159019596354508469172666528124437639999306167703338244950341506117025804093192581820679786116386268065101250555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113598371.2 (lucasChecks_of_half (113598371) (runP 113598371 337) 3 365 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113598371 337) (runQ 113598371 337 1) 2 365 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain216 : intervalExcluded (runQ 95357623 52 1) 159019596354508469172666528124437639999306167703338244950341506117025804093192581820679786116386268065101250555 :=
  intervalExcluded_join _ 63745972139080322407610241465466406625548039297923217024055236580875206106429222128137157426160010334872535035 _ _ widereplayChain215 rw216 (by decide +kernel)
private theorem smallPrime1042781 : IsPrimeNat 1042781 :=
  primeNatOfCompact 1042781 3 20 [2,2,5,17,3067]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime3067 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70909109 : IsPrimeNat 70909109 :=
  primeNatOfCompact 70909109 2 27 [2,2,17,1042781]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime1042781 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw217 : intervalExcluded (runQ 70909109 337 3) 397045760138157040367691563585090993194385189556927406117556578147633807117069977783889221715107888944340008970 :=
  replay_one_prime 70909109 337 3 3 3 367 24 397045760138157040367691563585090993194385189556927406117556578147633807117069977783889221715107888944340008970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70909109.2 (lucasChecks_of_half (70909109) (runP 70909109 337) 3 367 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70909109 337) (runQ 70909109 337 3) 3 367 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain217 : intervalExcluded (runQ 95357623 52 1) 397045760138157040367691563585090993194385189556927406117556578147633807117069977783889221715107888944340008970 :=
  intervalExcluded_join _ 159019596354508469172666528124437639999306167703338244950341506117025804093192581820679786116386268065101250555 _ _ widereplayChain216 rw217 (by decide +kernel)
private theorem smallPrime353 : IsPrimeNat 353 :=
  primeNatOfCompact 353 3 9 [2,2,2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4943 : IsPrimeNat 4943 :=
  primeNatOfCompact 4943 7 13 [2,7,353]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime353 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime743 : IsPrimeNat 743 :=
  primeNatOfCompact 743 5 10 [2,7,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88143577 : IsPrimeNat 88143577 :=
  primeNatOfCompact 88143577 5 27 [2,2,2,3,743,4943]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime743 (PrimeFactors.cons smallPrime4943 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw218 : intervalExcluded (runQ 88143577 340 1) 987095565712472165620970632901701359994123376261028091737356883099813815046712985807860848278764418615748853755 :=
  replay_one_prime 88143577 340 1 3 2 368 6 987095565712472165620970632901701359994123376261028091737356883099813815046712985807860848278764418615748853755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88143577.2 (lucasChecks_of_half (88143577) (runP 88143577 340) 3 368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88143577 340) (runQ 88143577 340 1) 2 368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain218 : intervalExcluded (runQ 95357623 52 1) 987095565712472165620970632901701359994123376261028091737356883099813815046712985807860848278764418615748853755 :=
  intervalExcluded_join _ 397045760138157040367691563585090993194385189556927406117556578147633807117069977783889221715107888944340008970 _ _ widereplayChain217 rw218 (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime36791 : IsPrimeNat 36791 :=
  primeNatOfCompact 36791 17 16 [2,5,13,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime283 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73583 : IsPrimeNat 73583 :=
  primeNatOfCompact 73583 5 17 [2,36791]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime36791 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110080169 : IsPrimeNat 110080169 :=
  primeNatOfCompact 110080169 7 27 [2,2,2,11,17,73583]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime73583 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw219 : intervalExcluded (runQ 110080169 341 1) 2465514797357941155470748304527197622027137388936792534575621983322522720603383463147267638276348742062246461435 :=
  replay_one_prime 110080169 341 1 3 2 369 6 2465514797357941155470748304527197622027137388936792534575621983322522720603383463147267638276348742062246461435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110080169.2 (lucasChecks_of_half (110080169) (runP 110080169 341) 3 369 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110080169 341) (runQ 110080169 341 1) 2 369 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain219 : intervalExcluded (runQ 95357623 52 1) 2465514797357941155470748304527197622027137388936792534575621983322522720603383463147267638276348742062246461435 :=
  intervalExcluded_join _ 987095565712472165620970632901701359994123376261028091737356883099813815046712985807860848278764418615748853755 _ _ widereplayChain218 rw219 (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1031 : IsPrimeNat 1031 :=
  primeNatOfCompact 1031 14 11 [2,5,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2063 : IsPrimeNat 2063 :=
  primeNatOfCompact 2063 5 12 [2,1031]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1031 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53639 : IsPrimeNat 53639 :=
  primeNatOfCompact 53639 11 16 [2,13,2063]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime2063 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107279 : IsPrimeNat 107279 :=
  primeNatOfCompact 107279 7 17 [2,53639]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53639 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime214559 : IsPrimeNat 214559 :=
  primeNatOfCompact 214559 7 18 [2,107279]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime107279 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime429119 : IsPrimeNat 429119 :=
  primeNatOfCompact 429119 11 19 [2,214559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime214559 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3432953 : IsPrimeNat 3432953 :=
  primeNatOfCompact 3432953 3 22 [2,2,2,429119]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime429119 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68659061 : IsPrimeNat 68659061 :=
  primeNatOfCompact 68659061 2 27 [2,2,5,3432953]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3432953 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw220 : intervalExcluded (runQ 68659061 343 1) 6151150835104605285548810941821117214666200944600365349212799223296325794986512493548933441762494501203937853435 :=
  replay_one_prime 68659061 343 1 3 2 371 6 6151150835104605285548810941821117214666200944600365349212799223296325794986512493548933441762494501203937853435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68659061.2 (lucasChecks_of_half (68659061) (runP 68659061 343) 3 371 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68659061 343) (runQ 68659061 343 1) 2 371 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain220 : intervalExcluded (runQ 95357623 52 1) 6151150835104605285548810941821117214666200944600365349212799223296325794986512493548933441762494501203937853435 :=
  intervalExcluded_join _ 2465514797357941155470748304527197622027137388936792534575621983322522720603383463147267638276348742062246461435 _ _ widereplayChain219 rw220 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime607 : IsPrimeNat 607 :=
  primeNatOfCompact 607 3 10 [2,3,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85790953 : IsPrimeNat 85790953 :=
  primeNatOfCompact 85790953 5 27 [2,2,2,3,3,13,151,607]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime607 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw221 : intervalExcluded (runQ 85790953 344 1) 15371986872653849493690850759396817307796241370873555857606145972903753849775939375808514249921780984320349962235 :=
  replay_one_prime 85790953 344 1 3 2 372 6 15371986872653849493690850759396817307796241370873555857606145972903753849775939375808514249921780984320349962235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85790953.2 (lucasChecks_of_half (85790953) (runP 85790953 344) 3 372 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85790953 344) (runQ 85790953 344 1) 2 372 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain221 : intervalExcluded (runQ 95357623 52 1) 15371986872653849493690850759396817307796241370873555857606145972903753849775939375808514249921780984320349962235 :=
  intervalExcluded_join _ 6151150835104605285548810941821117214666200944600365349212799223296325794986512493548933441762494501203937853435 _ _ widereplayChain220 rw221 (by decide +kernel)
#print axioms widereplayChain221
end Erdos287
