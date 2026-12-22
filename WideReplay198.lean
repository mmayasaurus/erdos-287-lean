module

public import CompactPrime
public import WideReplay174

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17291 : IsPrimeNat 17291 :=
  primeNatOfCompact 17291 6 15 [2,5,7,13,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime34583 : IsPrimeNat 34583 :=
  primeNatOfCompact 34583 5 16 [2,17291]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17291 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85489177 : IsPrimeNat 85489177 :=
  primeNatOfCompact 85489177 5 27 [2,2,2,3,103,34583]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 (PrimeFactors.cons smallPrime34583 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw174 : intervalExcluded (runQ 85489177 282 1) 3321543295597585529957588633943866311455983879394777355219829053339314244479331012449444823035 :=
  replay_one_prime 85489177 282 1 3 2 310 6 3321543295597585529957588633943866311455983879394777355219829053339314244479331012449444823035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85489177.2 (lucasChecks_of_half (85489177) (runP 85489177 282) 3 310 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85489177 282) (runQ 85489177 282 1) 2 310 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain174 : intervalExcluded (runQ 95357623 52 1) 3321543295597585529957588633943866311455983879394777355219829053339314244479331012449444823035 :=
  intervalExcluded_join _ 1328759509945931781996652332672354565225246336084088524388050126493244127151983715010593423355 _ _ widereplayChain173 rw174 (by decide +kernel)
private theorem smallPrime613 : IsPrimeNat 613 :=
  primeNatOfCompact 613 2 10 [2,2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6131 : IsPrimeNat 6131 :=
  primeNatOfCompact 6131 2 13 [2,5,613]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime613 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime36787 : IsPrimeNat 36787 :=
  primeNatOfCompact 36787 2 16 [2,3,6131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6131 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106535153 : IsPrimeNat 106535153 :=
  primeNatOfCompact 106535153 3 27 [2,2,2,2,181,36787]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime181 (PrimeFactors.cons smallPrime36787 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw175 : intervalExcluded (runQ 106535153 281 3) 8278501106464342284278108996844613228701661155466642354956343463953314323067700950003215237130 :=
  replay_one_prime 106535153 281 3 3 3 311 24 8278501106464342284278108996844613228701661155466642354956343463953314323067700950003215237130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106535153.2 (lucasChecks_of_half (106535153) (runP 106535153 281) 3 311 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106535153 281) (runQ 106535153 281 3) 3 311 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain175 : intervalExcluded (runQ 95357623 52 1) 8278501106464342284278108996844613228701661155466642354956343463953314323067700950003215237130 :=
  intervalExcluded_join _ 3321543295597585529957588633943866311455983879394777355219829053339314244479331012449444823035 _ _ widereplayChain174 rw175 (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime22541 : IsPrimeNat 22541 :=
  primeNatOfCompact 22541 3 15 [2,2,5,7,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime491 : IsPrimeNat 491 :=
  primeNatOfCompact 491 2 9 [2,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime132811573 : IsPrimeNat 132811573 :=
  primeNatOfCompact 132811573 5 27 [2,2,3,491,22541]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime491 (PrimeFactors.cons smallPrime22541 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw176 : intervalExcluded (runQ 132811573 284 1) 20640712911573323918451383372704878350913456064037798306633610819067551793163549474857775267835 :=
  replay_one_prime 132811573 284 1 3 2 312 6 20640712911573323918451383372704878350913456064037798306633610819067551793163549474857775267835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime132811573.2 (lucasChecks_of_half (132811573) (runP 132811573 284) 3 312 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 132811573 284) (runQ 132811573 284 1) 2 312 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain176 : intervalExcluded (runQ 95357623 52 1) 20640712911573323918451383372704878350913456064037798306633610819067551793163549474857775267835 :=
  intervalExcluded_join _ 8278501106464342284278108996844613228701661155466642354956343463953314323067700950003215237130 _ _ widereplayChain175 rw176 (by decide +kernel)
private theorem smallPrime2003 : IsPrimeNat 2003 :=
  primeNatOfCompact 2003 5 11 [2,7,11,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime60091 : IsPrimeNat 60091 :=
  primeNatOfCompact 60091 2 16 [2,3,5,2003]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2003 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2764187 : IsPrimeNat 2764187 :=
  primeNatOfCompact 2764187 2 22 [2,23,60091]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime60091 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82925611 : IsPrimeNat 82925611 :=
  primeNatOfCompact 82925611 2 27 [2,3,5,2764187]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2764187 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw177 : intervalExcluded (runQ 82925611 284 3) 51551041554723754600466787332660919841079534604472745810257289259193916262771256029963899371530 :=
  replay_one_prime 82925611 284 3 3 3 314 24 51551041554723754600466787332660919841079534604472745810257289259193916262771256029963899371530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82925611.2 (lucasChecks_of_half (82925611) (runP 82925611 284) 3 314 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82925611 284) (runQ 82925611 284 3) 3 314 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain177 : intervalExcluded (runQ 95357623 52 1) 51551041554723754600466787332660919841079534604472745810257289259193916262771256029963899371530 :=
  intervalExcluded_join _ 20640712911573323918451383372704878350913456064037798306633610819067551793163549474857775267835 _ _ widereplayChain176 rw177 (by decide +kernel)
private theorem smallPrime769 : IsPrimeNat 769 :=
  primeNatOfCompact 769 11 10 [2,2,2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7691 : IsPrimeNat 7691 :=
  primeNatOfCompact 7691 2 13 [2,5,769]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime769 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime369169 : IsPrimeNat 369169 :=
  primeNatOfCompact 369169 7 19 [2,2,2,2,3,7691]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7691 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103367321 : IsPrimeNat 103367321 :=
  primeNatOfCompact 103367321 3 27 [2,2,2,5,7,369169]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime369169 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw178 : intervalExcluded (runQ 103367321 287 1) 128517426546823258452968821804735212270383807964734618643214345721129501079732696129847364157435 :=
  replay_one_prime 103367321 287 1 3 2 315 6 128517426546823258452968821804735212270383807964734618643214345721129501079732696129847364157435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103367321.2 (lucasChecks_of_half (103367321) (runP 103367321 287) 3 315 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103367321 287) (runQ 103367321 287 1) 2 315 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain178 : intervalExcluded (runQ 95357623 52 1) 128517426546823258452968821804735212270383807964734618643214345721129501079732696129847364157435 :=
  intervalExcluded_join _ 51551041554723754600466787332660919841079534604472745810257289259193916262771256029963899371530 _ _ widereplayChain177 rw178 (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2719 : IsPrimeNat 2719 :=
  primeNatOfCompact 2719 3 12 [2,3,3,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime151 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime659 : IsPrimeNat 659 :=
  primeNatOfCompact 659 2 10 [2,7,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1319 : IsPrimeNat 1319 :=
  primeNatOfCompact 1319 13 11 [2,659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime659 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129108997 : IsPrimeNat 129108997 :=
  primeNatOfCompact 129108997 2 27 [2,2,3,3,1319,2719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1319 (PrimeFactors.cons smallPrime2719 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw179 : intervalExcluded (runQ 129108997 288 1) 321044521188307171763396601049205737020336364359631570294888556356534994101563402720486002524155 :=
  replay_one_prime 129108997 288 1 3 2 316 6 321044521188307171763396601049205737020336364359631570294888556356534994101563402720486002524155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129108997.2 (lucasChecks_of_half (129108997) (runP 129108997 288) 3 316 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129108997 288) (runQ 129108997 288 1) 2 316 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain179 : intervalExcluded (runQ 95357623 52 1) 321044521188307171763396601049205737020336364359631570294888556356534994101563402720486002524155 :=
  intervalExcluded_join _ 128517426546823258452968821804735212270383807964734618643214345721129501079732696129847364157435 _ _ widereplayChain178 rw179 (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime853 : IsPrimeNat 853 :=
  primeNatOfCompact 853 2 10 [2,2,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3413 : IsPrimeNat 3413 :=
  primeNatOfCompact 3413 2 12 [2,2,853]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime853 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80662843 : IsPrimeNat 80662843 :=
  primeNatOfCompact 80662843 20 27 [2,3,3,13,101,3413]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime3413 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw180 : intervalExcluded (runQ 80662843 290 1) 802310122775490071593535597745081007483023974403015674966170152305771045629618974057658748764155 :=
  replay_one_prime 80662843 290 1 3 2 318 6 802310122775490071593535597745081007483023974403015674966170152305771045629618974057658748764155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80662843.2 (lucasChecks_of_half (80662843) (runP 80662843 290) 3 318 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80662843 290) (runQ 80662843 290 1) 2 318 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain180 : intervalExcluded (runQ 95357623 52 1) 802310122775490071593535597745081007483023974403015674966170152305771045629618974057658748764155 :=
  intervalExcluded_join _ 321044521188307171763396601049205737020336364359631570294888556356534994101563402720486002524155 _ _ widereplayChain179 rw180 (by decide +kernel)
private theorem smallPrime59357 : IsPrimeNat 59357 :=
  primeNatOfCompact 59357 2 16 [2,2,11,19,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime71 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100550759 : IsPrimeNat 100550759 :=
  primeNatOfCompact 100550759 7 27 [2,7,11,11,59357]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime59357 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw181 : intervalExcluded (runQ 100550759 291 1) 2000249155573619275871403239451567156364740088355670727022247607550625973306738536907232415580155 :=
  replay_one_prime 100550759 291 1 3 2 319 6 2000249155573619275871403239451567156364740088355670727022247607550625973306738536907232415580155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100550759.2 (lucasChecks_of_half (100550759) (runP 100550759 291) 3 319 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100550759 291) (runQ 100550759 291 1) 2 319 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain181 : intervalExcluded (runQ 95357623 52 1) 2000249155573619275871403239451567156364740088355670727022247607550625973306738536907232415580155 :=
  intervalExcluded_join _ 802310122775490071593535597745081007483023974403015674966170152305771045629618974057658748764155 _ _ widereplayChain180 rw181 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime311 : IsPrimeNat 311 :=
  primeNatOfCompact 311 17 9 [2,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31723 : IsPrimeNat 31723 :=
  primeNatOfCompact 31723 3 15 [2,3,17,311]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime311 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime20937181 : IsPrimeNat 20937181 :=
  primeNatOfCompact 20937181 2 25 [2,2,3,5,11,31723]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime31723 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125623087 : IsPrimeNat 125623087 :=
  primeNatOfCompact 125623087 3 27 [2,3,20937181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime20937181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw182 : intervalExcluded (runQ 125623087 292 1) 4998022415570255599913876134176293053548215341704026534181985879169229215846537625999421221109755 :=
  replay_one_prime 125623087 292 1 3 2 320 6 4998022415570255599913876134176293053548215341704026534181985879169229215846537625999421221109755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125623087.2 (lucasChecks_of_half (125623087) (runP 125623087 292) 3 320 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125623087 292) (runQ 125623087 292 1) 2 320 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain182 : intervalExcluded (runQ 95357623 52 1) 4998022415570255599913876134176293053548215341704026534181985879169229215846537625999421221109755 :=
  intervalExcluded_join _ 2000249155573619275871403239451567156364740088355670727022247607550625973306738536907232415580155 _ _ widereplayChain181 rw182 (by decide +kernel)
private theorem smallPrime1361 : IsPrimeNat 1361 :=
  primeNatOfCompact 1361 3 11 [2,2,2,2,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10889 : IsPrimeNat 10889 :=
  primeNatOfCompact 10889 3 14 [2,2,2,1361]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1361 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2613361 : IsPrimeNat 2613361 :=
  primeNatOfCompact 2613361 29 22 [2,2,2,2,3,5,10889]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime10889 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78400831 : IsPrimeNat 78400831 :=
  primeNatOfCompact 78400831 3 27 [2,3,5,2613361]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2613361 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw183 : intervalExcluded (runQ 78400831 292 3) 12476977603243753368858111800754868439038043424503479565851382020476320890023882898248530678251530 :=
  replay_one_prime 78400831 292 3 3 3 322 24 12476977603243753368858111800754868439038043424503479565851382020476320890023882898248530678251530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78400831.2 (lucasChecks_of_half (78400831) (runP 78400831 292) 3 322 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78400831 292) (runQ 78400831 292 3) 3 322 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain183 : intervalExcluded (runQ 95357623 52 1) 12476977603243753368858111800754868439038043424503479565851382020476320890023882898248530678251530 :=
  intervalExcluded_join _ 4998022415570255599913876134176293053548215341704026534181985879169229215846537625999421221109755 _ _ widereplayChain182 rw183 (by decide +kernel)
private theorem smallPrime571 : IsPrimeNat 571 :=
  primeNatOfCompact 571 3 10 [2,3,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97937921 : IsPrimeNat 97937921 :=
  primeNatOfCompact 97937921 3 27 [2,2,2,2,2,2,2,2,2,5,67,571]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime571 PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw184 : intervalExcluded (runQ 97937921 295 1) 31172354456938244983212221660035670936903748198883025766537269230277171365640467035404653706608635 :=
  replay_one_prime 97937921 295 1 3 2 323 6 31172354456938244983212221660035670936903748198883025766537269230277171365640467035404653706608635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97937921.2 (lucasChecks_of_half (97937921) (runP 97937921 295) 3 323 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97937921 295) (runQ 97937921 295 1) 2 323 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain184 : intervalExcluded (runQ 95357623 52 1) 31172354456938244983212221660035670936903748198883025766537269230277171365640467035404653706608635 :=
  intervalExcluded_join _ 12476977603243753368858111800754868439038043424503479565851382020476320890023882898248530678251530 _ _ widereplayChain183 rw184 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1457083 : IsPrimeNat 1457083 :=
  primeNatOfCompact 1457083 3 21 [2,3,3,3,11,11,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime223 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122394973 : IsPrimeNat 122394973 :=
  primeNatOfCompact 122394973 2 27 [2,2,3,7,1457083]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1457083 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw185 : intervalExcluded (runQ 122394973 296 1) 77913426038590019843031900245260079052713789266592387005103638475917927067574532044758079651184635 :=
  replay_one_prime 122394973 296 1 3 2 324 6 77913426038590019843031900245260079052713789266592387005103638475917927067574532044758079651184635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122394973.2 (lucasChecks_of_half (122394973) (runP 122394973 296) 3 324 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122394973 296) (runQ 122394973 296 1) 2 324 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain185 : intervalExcluded (runQ 95357623 52 1) 77913426038590019843031900245260079052713789266592387005103638475917927067574532044758079651184635 :=
  intervalExcluded_join _ 31172354456938244983212221660035670936903748198883025766537269230277171365640467035404653706608635 _ _ widereplayChain184 rw185 (by decide +kernel)
private theorem smallPrime457 : IsPrimeNat 457 :=
  primeNatOfCompact 457 13 9 [2,2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime317 : IsPrimeNat 317 :=
  primeNatOfCompact 317 2 9 [2,2,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime79 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76490833 : IsPrimeNat 76490833 :=
  primeNatOfCompact 76490833 5 27 [2,2,2,2,3,11,317,457]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime317 (PrimeFactors.cons smallPrime457 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw186 : intervalExcluded (runQ 76490833 298 1) 194768223350991409206979090402114725688543716630849234420068953595138672273150409394305395075317755 :=
  replay_one_prime 76490833 298 1 3 2 326 6 194768223350991409206979090402114725688543716630849234420068953595138672273150409394305395075317755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76490833.2 (lucasChecks_of_half (76490833) (runP 76490833 298) 3 326 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76490833 298) (runQ 76490833 298 1) 2 326 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain186 : intervalExcluded (runQ 95357623 52 1) 194768223350991409206979090402114725688543716630849234420068953595138672273150409394305395075317755 :=
  intervalExcluded_join _ 77913426038590019843031900245260079052713789266592387005103638475917927067574532044758079651184635 _ _ widereplayChain185 rw186 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime719 : IsPrimeNat 719 :=
  primeNatOfCompact 719 11 10 [2,359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime359 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1439 : IsPrimeNat 1439 :=
  primeNatOfCompact 1439 7 11 [2,719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime719 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime287801 : IsPrimeNat 287801 :=
  primeNatOfCompact 287801 7 19 [2,2,2,5,5,1439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1439 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95549933 : IsPrimeNat 95549933 :=
  primeNatOfCompact 95549933 2 27 [2,2,83,287801]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime287801 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw187 : intervalExcluded (runQ 95549933 297 3) 486596627643374327830955513854137399650327536415994582826386068286002566122099345330660762472939530 :=
  replay_one_prime 95549933 297 3 3 3 327 24 486596627643374327830955513854137399650327536415994582826386068286002566122099345330660762472939530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95549933.2 (lucasChecks_of_half (95549933) (runP 95549933 297) 3 327 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95549933 297) (runQ 95549933 297 3) 3 327 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain187 : intervalExcluded (runQ 95357623 52 1) 486596627643374327830955513854137399650327536415994582826386068286002566122099345330660762472939530 :=
  intervalExcluded_join _ 194768223350991409206979090402114725688543716630849234420068953595138672273150409394305395075317755 _ _ widereplayChain186 rw187 (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7193 : IsPrimeNat 7193 :=
  primeNatOfCompact 7193 3 13 [2,2,2,29,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime461 : IsPrimeNat 461 :=
  primeNatOfCompact 461 2 9 [2,2,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119375029 : IsPrimeNat 119375029 :=
  primeNatOfCompact 119375029 2 27 [2,2,3,3,461,7193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime461 (PrimeFactors.cons smallPrime7193 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw188 : intervalExcluded (runQ 119375029 298 3) 1215856143744862951241961029193972409237428549932272781159202672948761494681530062187037705392619530 :=
  replay_one_prime 119375029 298 3 3 3 328 24 1215856143744862951241961029193972409237428549932272781159202672948761494681530062187037705392619530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119375029.2 (lucasChecks_of_half (119375029) (runP 119375029 298) 3 328 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119375029 298) (runQ 119375029 298 3) 3 328 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain188 : intervalExcluded (runQ 95357623 52 1) 1215856143744862951241961029193972409237428549932272781159202672948761494681530062187037705392619530 :=
  intervalExcluded_join _ 486596627643374327830955513854137399650327536415994582826386068286002566122099345330660762472939530 _ _ widereplayChain187 rw188 (by decide +kernel)
private theorem smallPrime37321 : IsPrimeNat 37321 :=
  primeNatOfCompact 37321 23 16 [2,2,2,3,5,311]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime311 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74343433 : IsPrimeNat 74343433 :=
  primeNatOfCompact 74343433 11 27 [2,2,2,3,83,37321]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime37321 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw189 : intervalExcluded (runQ 74343433 302 1) 3028804952504249038878608241008029637755861001522423120628782297503346788308170765451721770700636155 :=
  replay_one_prime 74343433 302 1 3 2 330 6 3028804952504249038878608241008029637755861001522423120628782297503346788308170765451721770700636155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74343433.2 (lucasChecks_of_half (74343433) (runP 74343433 302) 3 330 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74343433 302) (runQ 74343433 302 1) 2 330 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain189 : intervalExcluded (runQ 95357623 52 1) 3028804952504249038878608241008029637755861001522423120628782297503346788308170765451721770700636155 :=
  intervalExcluded_join _ 1215856143744862951241961029193972409237428549932272781159202672948761494681530062187037705392619530 _ _ widereplayChain188 rw189 (by decide +kernel)
private theorem smallPrime2647 : IsPrimeNat 2647 :=
  primeNatOfCompact 2647 3 12 [2,3,3,3,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10589 : IsPrimeNat 10589 :=
  primeNatOfCompact 10589 2 14 [2,2,2647]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2647 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime21179 : IsPrimeNat 21179 :=
  primeNatOfCompact 21179 2 15 [2,10589]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime10589 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92806379 : IsPrimeNat 92806379 :=
  primeNatOfCompact 92806379 2 27 [2,7,313,21179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime313 (PrimeFactors.cons smallPrime21179 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw190 : intervalExcluded (runQ 92806379 301 3) 7561997314253333859698242651977466270754624569963283162655065665600520648653953466346720815386460170 :=
  replay_one_prime 92806379 301 3 3 3 331 24 7561997314253333859698242651977466270754624569963283162655065665600520648653953466346720815386460170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92806379.2 (lucasChecks_of_half (92806379) (runP 92806379 301) 3 331 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92806379 301) (runQ 92806379 301 3) 3 331 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain190 : intervalExcluded (runQ 95357623 52 1) 7561997314253333859698242651977466270754624569963283162655065665600520648653953466346720815386460170 :=
  intervalExcluded_join _ 3028804952504249038878608241008029637755861001522423120628782297503346788308170765451721770700636155 _ _ widereplayChain189 rw190 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2753 : IsPrimeNat 2753 :=
  primeNatOfCompact 2753 3 12 [2,2,2,2,2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime55061 : IsPrimeNat 55061 :=
  primeNatOfCompact 55061 2 16 [2,2,5,2753]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2753 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115958467 : IsPrimeNat 115958467 :=
  primeNatOfCompact 115958467 2 27 [2,3,3,3,3,13,55061]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime55061 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw191 : intervalExcluded (runQ 115958467 304 1) 18896925523167622863721497000056892798304590642276358219479569704306015620321918980308494445822607355 :=
  replay_one_prime 115958467 304 1 3 2 332 6 18896925523167622863721497000056892798304590642276358219479569704306015620321918980308494445822607355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115958467.2 (lucasChecks_of_half (115958467) (runP 115958467 304) 3 332 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115958467 304) (runQ 115958467 304 1) 2 332 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain191 : intervalExcluded (runQ 95357623 52 1) 18896925523167622863721497000056892798304590642276358219479569704306015620321918980308494445822607355 :=
  intervalExcluded_join _ 7561997314253333859698242651977466270754624569963283162655065665600520648653953466346720815386460170 _ _ widereplayChain190 rw191 (by decide +kernel)
private theorem smallPrime7591 : IsPrimeNat 7591 :=
  primeNatOfCompact 7591 6 13 [2,3,5,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72418141 : IsPrimeNat 72418141 :=
  primeNatOfCompact 72418141 2 27 [2,2,3,3,5,53,7591]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime7591 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw192 : intervalExcluded (runQ 72418141 304 3) 47205874738004312498536468388503172284590702844653849054585394802287662058887866950036749770943365130 :=
  replay_one_prime 72418141 304 3 3 3 334 24 47205874738004312498536468388503172284590702844653849054585394802287662058887866950036749770943365130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72418141.2 (lucasChecks_of_half (72418141) (runP 72418141 304) 3 334 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72418141 304) (runQ 72418141 304 3) 3 334 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain192 : intervalExcluded (runQ 95357623 52 1) 47205874738004312498536468388503172284590702844653849054585394802287662058887866950036749770943365130 :=
  intervalExcluded_join _ 18896925523167622863721497000056892798304590642276358219479569704306015620321918980308494445822607355 _ _ widereplayChain191 rw192 (by decide +kernel)
private theorem smallPrime90445679 : IsPrimeNat 90445679 :=
  primeNatOfCompact 90445679 7 27 [2,17,79,151,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime223 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw193 : intervalExcluded (runQ 90445679 307 1) 117914305297280336120705373800197528156205704199779138150079939123982162100478417725683759487448514555 :=
  replay_one_prime 90445679 307 1 3 2 335 6 117914305297280336120705373800197528156205704199779138150079939123982162100478417725683759487448514555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90445679.2 (lucasChecks_of_half (90445679) (runP 90445679 307) 3 335 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90445679 307) (runQ 90445679 307 1) 2 335 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain193 : intervalExcluded (runQ 95357623 52 1) 117914305297280336120705373800197528156205704199779138150079939123982162100478417725683759487448514555 :=
  intervalExcluded_join _ 47205874738004312498536468388503172284590702844653849054585394802287662058887866950036749770943365130 _ _ widereplayChain192 rw193 (by decide +kernel)
private theorem smallPrime23869 : IsPrimeNat 23869 :=
  primeNatOfCompact 23869 2 15 [2,2,3,3,3,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112995847 : IsPrimeNat 112995847 :=
  primeNatOfCompact 112995847 3 27 [2,3,3,263,23869]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime263 (PrimeFactors.cons smallPrime23869 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw194 : intervalExcluded (runQ 112995847 308 1) 294626055059695629603351155117204183105680744622095234161452772973771415203480487246570398513532764155 :=
  replay_one_prime 112995847 308 1 3 2 336 6 294626055059695629603351155117204183105680744622095234161452772973771415203480487246570398513532764155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112995847.2 (lucasChecks_of_half (112995847) (runP 112995847 308) 3 336 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112995847 308) (runQ 112995847 308 1) 2 336 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain194 : intervalExcluded (runQ 95357623 52 1) 294626055059695629603351155117204183105680744622095234161452772973771415203480487246570398513532764155 :=
  intervalExcluded_join _ 117914305297280336120705373800197528156205704199779138150079939123982162100478417725683759487448514555 _ _ widereplayChain193 rw194 (by decide +kernel)
private theorem smallPrime1033 : IsPrimeNat 1033 :=
  primeNatOfCompact 1033 5 11 [2,2,2,3,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4133 : IsPrimeNat 4133 :=
  primeNatOfCompact 4133 2 13 [2,2,1033]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1033 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70178341 : IsPrimeNat 70178341 :=
  primeNatOfCompact 70178341 6 27 [2,2,3,5,283,4133]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime283 (PrimeFactors.cons smallPrime4133 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw195 : intervalExcluded (runQ 70178341 308 3) 731933723527523812464140283193206211503221081504820809120791200658867203577931072841498980308138065930 :=
  replay_one_prime 70178341 308 3 3 3 338 24 731933723527523812464140283193206211503221081504820809120791200658867203577931072841498980308138065930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70178341.2 (lucasChecks_of_half (70178341) (runP 70178341 308) 3 338 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70178341 308) (runQ 70178341 308 3) 3 338 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain195 : intervalExcluded (runQ 95357623 52 1) 731933723527523812464140283193206211503221081504820809120791200658867203577931072841498980308138065930 :=
  intervalExcluded_join _ 294626055059695629603351155117204183105680744622095234161452772973771415203480487246570398513532764155 _ _ widereplayChain194 rw195 (by decide +kernel)
private theorem smallPrime26833 : IsPrimeNat 26833 :=
  primeNatOfCompact 26833 5 15 [2,2,2,2,3,13,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87368249 : IsPrimeNat 87368249 :=
  primeNatOfCompact 87368249 3 27 [2,2,2,11,37,26833]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime26833 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw196 : intervalExcluded (runQ 87368249 311 1) 1822436007960058753762683327978772122725445554518379941516336406304414460299948466346710032510101749755 :=
  replay_one_prime 87368249 311 1 3 2 339 6 1822436007960058753762683327978772122725445554518379941516336406304414460299948466346710032510101749755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87368249.2 (lucasChecks_of_half (87368249) (runP 87368249 311) 3 339 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87368249 311) (runQ 87368249 311 1) 2 339 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain196 : intervalExcluded (runQ 95357623 52 1) 1822436007960058753762683327978772122725445554518379941516336406304414460299948466346710032510101749755 :=
  intervalExcluded_join _ 731933723527523812464140283193206211503221081504820809120791200658867203577931072841498980308138065930 _ _ widereplayChain195 rw196 (by decide +kernel)
private theorem smallPrime1013 : IsPrimeNat 1013 :=
  primeNatOfCompact 1013 3 10 [2,2,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6079 : IsPrimeNat 6079 :=
  primeNatOfCompact 6079 17 13 [2,3,1013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1013 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109166683 : IsPrimeNat 109166683 :=
  primeNatOfCompact 109166683 2 27 [2,3,41,73,6079]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime6079 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw197 : intervalExcluded (runQ 109166683 312 1) 4554269914892336016334398737803332811461193662788576677302355820096456663293791298072311423156711587835 :=
  replay_one_prime 109166683 312 1 3 2 340 6 4554269914892336016334398737803332811461193662788576677302355820096456663293791298072311423156711587835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109166683.2 (lucasChecks_of_half (109166683) (runP 109166683 312) 3 340 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109166683 312) (runQ 109166683 312 1) 2 340 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain197 : intervalExcluded (runQ 95357623 52 1) 4554269914892336016334398737803332811461193662788576677302355820096456663293791298072311423156711587835 :=
  intervalExcluded_join _ 1822436007960058753762683327978772122725445554518379941516336406304414460299948466346710032510101749755 _ _ widereplayChain196 rw197 (by decide +kernel)
#print axioms widereplayChain197
end Erdos287
