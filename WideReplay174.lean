module

public import CompactPrime
public import WideReplay150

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
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1091 : IsPrimeNat 1091 :=
  primeNatOfCompact 1091 2 11 [2,5,109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime109 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106909273 : IsPrimeNat 106909273 :=
  primeNatOfCompact 106909273 10 27 [2,2,2,3,3,1091,1361]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1091 (PrimeFactors.cons smallPrime1361 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw150 : intervalExcluded (runQ 106909273 248 3) 967128756211921790926554771185368977537819119790998498497527626611126479450024181770 :=
  replay_one_prime 106909273 248 3 3 3 278 24 967128756211921790926554771185368977537819119790998498497527626611126479450024181770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106909273.2 (lucasChecks_of_half (106909273) (runP 106909273 248) 3 278 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106909273 248) (runQ 106909273 248 3) 3 278 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain150 : intervalExcluded (runQ 95357623 52 1) 967128756211921790926554771185368977537819119790998498497527626611126479450024181770 :=
  intervalExcluded_join _ 387705887984591711416546378186759000448837202053331156305529786801988604734377820170 _ _ widereplayChain149 rw150 (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9859 : IsPrimeNat 9859 :=
  primeNatOfCompact 9859 2 14 [2,3,31,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime53 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime133609169 : IsPrimeNat 133609169 :=
  primeNatOfCompact 133609169 3 27 [2,2,2,2,7,11,11,9859]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime9859 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw151 : intervalExcluded (runQ 133609169 251 1) 2417325753089321978247644112425351429472496341221715408438001720319525418028299714555 :=
  replay_one_prime 133609169 251 1 3 2 279 6 2417325753089321978247644112425351429472496341221715408438001720319525418028299714555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime133609169.2 (lucasChecks_of_half (133609169) (runP 133609169 251) 3 279 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 133609169 251) (runQ 133609169 251 1) 2 279 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain151 : intervalExcluded (runQ 95357623 52 1) 2417325753089321978247644112425351429472496341221715408438001720319525418028299714555 :=
  intervalExcluded_join _ 967128756211921790926554771185368977537819119790998498497527626611126479450024181770 _ _ widereplayChain150 rw151 (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime251 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83487941 : IsPrimeNat 83487941 :=
  primeNatOfCompact 83487941 2 27 [2,2,5,43,193,503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime193 (PrimeFactors.cons smallPrime503 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw152 : intervalExcluded (runQ 83487941 253 1) 6042026946569868451167227753573262836417025710522440086083097778534496812815205007355 :=
  replay_one_prime 83487941 253 1 3 2 281 6 6042026946569868451167227753573262836417025710522440086083097778534496812815205007355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83487941.2 (lucasChecks_of_half (83487941) (runP 83487941 253) 3 281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83487941 253) (runQ 83487941 253 1) 2 281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain152 : intervalExcluded (runQ 95357623 52 1) 6042026946569868451167227753573262836417025710522440086083097778534496812815205007355 :=
  intervalExcluded_join _ 2417325753089321978247644112425351429472496341221715408438001720319525418028299714555 _ _ widereplayChain151 rw152 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70321 : IsPrimeNat 70321 :=
  primeNatOfCompact 70321 7 17 [2,2,2,2,3,5,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime293 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104215723 : IsPrimeNat 104215723 :=
  primeNatOfCompact 104215723 2 27 [2,3,13,19,70321]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime70321 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw153 : intervalExcluded (runQ 104215723 252 3) 15084195371934282357095926805628214497857386707660805799374840806522380658273324892170 :=
  replay_one_prime 104215723 252 3 3 3 282 24 15084195371934282357095926805628214497857386707660805799374840806522380658273324892170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104215723.2 (lucasChecks_of_half (104215723) (runP 104215723 252) 3 282 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104215723 252) (runQ 104215723 252 3) 3 282 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain153 : intervalExcluded (runQ 95357623 52 1) 15084195371934282357095926805628214497857386707660805799374840806522380658273324892170 :=
  intervalExcluded_join _ 6042026946569868451167227753573262836417025710522440086083097778534496812815205007355 _ _ widereplayChain152 rw153 (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime829 : IsPrimeNat 829 :=
  primeNatOfCompact 829 2 10 [2,2,3,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2957873 : IsPrimeNat 2957873 :=
  primeNatOfCompact 2957873 3 22 [2,2,2,2,223,829]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime223 (PrimeFactors.cons smallPrime829 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime130146413 : IsPrimeNat 130146413 :=
  primeNatOfCompact 130146413 2 27 [2,2,11,2957873]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime2957873 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw154 : intervalExcluded (runQ 130146413 253 3) 37674812670031521452961948374393762608944047061995309392580487560690143595604129873930 :=
  replay_one_prime 130146413 253 3 3 3 283 24 37674812670031521452961948374393762608944047061995309392580487560690143595604129873930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime130146413.2 (lucasChecks_of_half (130146413) (runP 130146413 253) 3 283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 130146413 253) (runQ 130146413 253 3) 3 283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain154 : intervalExcluded (runQ 95357623 52 1) 37674812670031521452961948374393762608944047061995309392580487560690143595604129873930 :=
  intervalExcluded_join _ 15084195371934282357095926805628214497857386707660805799374840806522380658273324892170 _ _ widereplayChain153 rw154 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3083 : IsPrimeNat 3083 :=
  primeNatOfCompact 3083 2 12 [2,23,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime659 : IsPrimeNat 659 :=
  primeNatOfCompact 659 2 10 [2,7,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81267881 : IsPrimeNat 81267881 :=
  primeNatOfCompact 81267881 3 27 [2,2,2,5,659,3083]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime659 (PrimeFactors.cons smallPrime3083 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw155 : intervalExcluded (runQ 81267881 257 1) 94101777288795933290555114047388328615585105746791021471315182417025872779158916956155 :=
  replay_one_prime 81267881 257 1 3 2 285 6 94101777288795933290555114047388328615585105746791021471315182417025872779158916956155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81267881.2 (lucasChecks_of_half (81267881) (runP 81267881 257) 3 285 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81267881 257) (runQ 81267881 257 1) 2 285 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain155 : intervalExcluded (runQ 95357623 52 1) 94101777288795933290555114047388328615585105746791021471315182417025872779158916956155 :=
  intervalExcluded_join _ 37674812670031521452961948374393762608944047061995309392580487560690143595604129873930 _ _ widereplayChain154 rw155 (by decide +kernel)
private theorem smallPrime24151 : IsPrimeNat 24151 :=
  primeNatOfCompact 24151 6 15 [2,3,5,5,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime241511 : IsPrimeNat 241511 :=
  primeNatOfCompact 241511 7 18 [2,5,24151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime24151 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101434621 : IsPrimeNat 101434621 :=
  primeNatOfCompact 101434621 2 27 [2,2,3,5,7,241511]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime241511 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw156 : intervalExcluded (runQ 101434621 256 3) 234906533731706946799037146619058792807587290104701246711372181588366586119015492485130 :=
  replay_one_prime 101434621 256 3 3 3 286 24 234906533731706946799037146619058792807587290104701246711372181588366586119015492485130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101434621.2 (lucasChecks_of_half (101434621) (runP 101434621 256) 3 286 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101434621 256) (runQ 101434621 256 3) 3 286 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain156 : intervalExcluded (runQ 95357623 52 1) 234906533731706946799037146619058792807587290104701246711372181588366586119015492485130 :=
  intervalExcluded_join _ 94101777288795933290555114047388328615585105746791021471315182417025872779158916956155 _ _ widereplayChain155 rw156 (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126668543 : IsPrimeNat 126668543 :=
  primeNatOfCompact 126668543 10 27 [2,7,11,13,13,31,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime157 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw157 : intervalExcluded (runQ 126668543 257 3) 586688609384672948184280181125013585179678669729161296343051467063298264082432309329930 :=
  replay_one_prime 126668543 257 3 3 3 287 24 586688609384672948184280181125013585179678669729161296343051467063298264082432309329930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126668543.2 (lucasChecks_of_half (126668543) (runP 126668543 257) 3 287 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126668543 257) (runQ 126668543 257 3) 3 287 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain157 : intervalExcluded (runQ 95357623 52 1) 586688609384672948184280181125013585179678669729161296343051467063298264082432309329930 :=
  intervalExcluded_join _ 234906533731706946799037146619058792807587290104701246711372181588366586119015492485130 _ _ widereplayChain156 rw157 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6263 : IsPrimeNat 6263 :=
  primeNatOfCompact 6263 5 13 [2,31,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3958217 : IsPrimeNat 3958217 :=
  primeNatOfCompact 3958217 3 22 [2,2,2,79,6263]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime6263 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79164341 : IsPrimeNat 79164341 :=
  primeNatOfCompact 79164341 2 27 [2,2,5,3958217]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3958217 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw158 : intervalExcluded (runQ 79164341 261 1) 1466656709997652675093474063189385199979654884981686495208313221670173070910896115548155 :=
  replay_one_prime 79164341 261 1 3 2 289 6 1466656709997652675093474063189385199979654884981686495208313221670173070910896115548155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79164341.2 (lucasChecks_of_half (79164341) (runP 79164341 261) 3 289 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79164341 261) (runQ 79164341 261 1) 2 289 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain158 : intervalExcluded (runQ 95357623 52 1) 1466656709997652675093474063189385199979654884981686495208313221670173070910896115548155 :=
  intervalExcluded_join _ 586688609384672948184280181125013585179678669729161296343051467063298264082432309329930 _ _ widereplayChain157 rw158 (by decide +kernel)
private theorem smallPrime12721 : IsPrimeNat 12721 :=
  primeNatOfCompact 12721 13 14 [2,2,2,2,3,5,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98918497 : IsPrimeNat 98918497 :=
  primeNatOfCompact 98918497 7 27 [2,2,2,2,2,3,3,3,3,3,12721]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime12721 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw159 : intervalExcluded (runQ 98918497 262 1) 3665273418190462196818534467158060731814388293868227883844925729700480924975558494781435 :=
  replay_one_prime 98918497 262 1 3 2 290 6 3665273418190462196818534467158060731814388293868227883844925729700480924975558494781435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98918497.2 (lucasChecks_of_half (98918497) (runP 98918497 262) 3 290 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98918497 262) (runQ 98918497 262 1) 2 290 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain159 : intervalExcluded (runQ 95357623 52 1) 3665273418190462196818534467158060731814388293868227883844925729700480924975558494781435 :=
  intervalExcluded_join _ 1466656709997652675093474063189385199979654884981686495208313221670173070910896115548155 _ _ widereplayChain158 rw159 (by decide +kernel)
private theorem smallPrime241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68927 : IsPrimeNat 68927 :=
  primeNatOfCompact 68927 5 17 [2,11,13,241]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime241 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122965769 : IsPrimeNat 122965769 :=
  primeNatOfCompact 122965769 3 27 [2,2,2,223,68927]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime223 (PrimeFactors.cons smallPrime68927 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw160 : intervalExcluded (runQ 122965769 263 1) 9112616510197254058504759614515699372914229010578367894211614822665689645677710944501755 :=
  replay_one_prime 122965769 263 1 3 2 291 6 9112616510197254058504759614515699372914229010578367894211614822665689645677710944501755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122965769.2 (lucasChecks_of_half (122965769) (runP 122965769 263) 3 291 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122965769 263) (runQ 122965769 263 1) 2 291 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain160 : intervalExcluded (runQ 95357623 52 1) 9112616510197254058504759614515699372914229010578367894211614822665689645677710944501755 :=
  intervalExcluded_join _ 3665273418190462196818534467158060731814388293868227883844925729700480924975558494781435 _ _ widereplayChain159 rw160 (by decide +kernel)
private theorem smallPrime587 : IsPrimeNat 587 :=
  primeNatOfCompact 587 2 10 [2,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime293 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7677961 : IsPrimeNat 7677961 :=
  primeNatOfCompact 7677961 13 23 [2,2,2,3,5,109,587]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime587 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76779611 : IsPrimeNat 76779611 :=
  primeNatOfCompact 76779611 2 27 [2,5,7677961]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7677961 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw161 : intervalExcluded (runQ 76779611 263 3) 22759607215407165871671706777225956314567461121545849786291563394886120999799951730933770 :=
  replay_one_prime 76779611 263 3 3 3 293 24 22759607215407165871671706777225956314567461121545849786291563394886120999799951730933770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76779611.2 (lucasChecks_of_half (76779611) (runP 76779611 263) 3 293 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76779611 263) (runQ 76779611 263 3) 3 293 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain161 : intervalExcluded (runQ 95357623 52 1) 22759607215407165871671706777225956314567461121545849786291563394886120999799951730933770 :=
  intervalExcluded_join _ 9112616510197254058504759614515699372914229010578367894211614822665689645677710944501755 _ _ widereplayChain160 rw161 (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime347 : IsPrimeNat 347 :=
  primeNatOfCompact 347 2 9 [2,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime173 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime44417 : IsPrimeNat 44417 :=
  primeNatOfCompact 44417 3 16 [2,2,2,2,2,2,2,347]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime347 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime799507 : IsPrimeNat 799507 :=
  primeNatOfCompact 799507 7 20 [2,3,3,44417]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime44417 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95940841 : IsPrimeNat 95940841 :=
  primeNatOfCompact 95940841 11 27 [2,2,2,3,5,799507]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime799507 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw162 : intervalExcluded (runQ 95940841 264 3) 56879054963584841583911687807651380152182921875858736730418779102962361920499133574021130 :=
  replay_one_prime 95940841 264 3 3 3 294 24 56879054963584841583911687807651380152182921875858736730418779102962361920499133574021130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95940841.2 (lucasChecks_of_half (95940841) (runP 95940841 264) 3 294 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95940841 264) (runQ 95940841 264 3) 3 294 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain162 : intervalExcluded (runQ 95357623 52 1) 56879054963584841583911687807651380152182921875858736730418779102962361920499133574021130 :=
  intervalExcluded_join _ 22759607215407165871671706777225956314567461121545849786291563394886120999799951730933770 _ _ widereplayChain161 rw162 (by decide +kernel)
private theorem smallPrime1249 : IsPrimeNat 1249 :=
  primeNatOfCompact 1249 7 11 [2,2,2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime22483 : IsPrimeNat 22483 :=
  primeNatOfCompact 22483 2 15 [2,3,3,1249]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1249 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119609561 : IsPrimeNat 119609561 :=
  primeNatOfCompact 119609561 6 27 [2,2,2,5,7,19,22483]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime22483 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw163 : intervalExcluded (runQ 119609561 267 1) 141822371440109721116708193988881836486021890870620156401171541005384806014656850207703035 :=
  replay_one_prime 119609561 267 1 3 2 295 6 141822371440109721116708193988881836486021890870620156401171541005384806014656850207703035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119609561.2 (lucasChecks_of_half (119609561) (runP 119609561 267) 3 295 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119609561 267) (runQ 119609561 267 1) 2 295 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain163 : intervalExcluded (runQ 95357623 52 1) 141822371440109721116708193988881836486021890870620156401171541005384806014656850207703035 :=
  intervalExcluded_join _ 56879054963584841583911687807651380152182921875858736730418779102962361920499133574021130 _ _ widereplayChain162 rw163 (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1031 : IsPrimeNat 1031 :=
  primeNatOfCompact 1031 14 11 [2,5,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12373 : IsPrimeNat 12373 :=
  primeNatOfCompact 12373 2 14 [2,2,3,1031]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1031 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74732921 : IsPrimeNat 74732921 :=
  primeNatOfCompact 74732921 6 27 [2,2,2,5,151,12373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime12373 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw164 : intervalExcluded (runQ 74732921 267 3) 354446584110993468809637558703982908672151771369002094049534955868743077570318153033973770 :=
  replay_one_prime 74732921 267 3 3 3 297 24 354446584110993468809637558703982908672151771369002094049534955868743077570318153033973770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74732921.2 (lucasChecks_of_half (74732921) (runP 74732921 267) 3 297 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74732921 267) (runQ 74732921 267 3) 3 297 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain164 : intervalExcluded (runQ 95357623 52 1) 354446584110993468809637558703982908672151771369002094049534955868743077570318153033973770 :=
  intervalExcluded_join _ 141822371440109721116708193988881836486021890870620156401171541005384806014656850207703035 _ _ widereplayChain163 rw164 (by decide +kernel)
private theorem smallPrime1259 : IsPrimeNat 1259 :=
  primeNatOfCompact 1259 2 11 [2,17,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime307 : IsPrimeNat 307 :=
  primeNatOfCompact 307 5 9 [2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime773027 : IsPrimeNat 773027 :=
  primeNatOfCompact 773027 2 20 [2,307,1259]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime307 (PrimeFactors.cons smallPrime1259 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15460541 : IsPrimeNat 15460541 :=
  primeNatOfCompact 15460541 3 24 [2,2,5,773027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime773027 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92763247 : IsPrimeNat 92763247 :=
  primeNatOfCompact 92763247 3 27 [2,3,15460541]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime15460541 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw165 : intervalExcluded (runQ 92763247 270 1) 879923214300545339652258603367973973369333624440834298282927850401734295497310554701168635 :=
  replay_one_prime 92763247 270 1 3 2 298 6 879923214300545339652258603367973973369333624440834298282927850401734295497310554701168635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92763247.2 (lucasChecks_of_half (92763247) (runP 92763247 270) 3 298 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92763247 270) (runQ 92763247 270 1) 2 298 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain165 : intervalExcluded (runQ 95357623 52 1) 879923214300545339652258603367973973369333624440834298282927850401734295497310554701168635 :=
  intervalExcluded_join _ 354446584110993468809637558703982908672151771369002094049534955868743077570318153033973770 _ _ widereplayChain164 rw165 (by decide +kernel)
private theorem smallPrime3169 : IsPrimeNat 3169 :=
  primeNatOfCompact 3169 7 12 [2,2,2,2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115826951 : IsPrimeNat 115826951 :=
  primeNatOfCompact 115826951 7 27 [2,5,5,17,43,3169]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime3169 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw166 : intervalExcluded (runQ 115826951 271 1) 2197396626846228535514297258086077051242613588564033698957003268008007709337438570927882235 :=
  replay_one_prime 115826951 271 1 3 2 299 6 2197396626846228535514297258086077051242613588564033698957003268008007709337438570927882235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115826951.2 (lucasChecks_of_half (115826951) (runP 115826951 271) 3 299 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115826951 271) (runQ 115826951 271 1) 2 299 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain166 : intervalExcluded (runQ 95357623 52 1) 2197396626846228535514297258086077051242613588564033698957003268008007709337438570927882235 :=
  intervalExcluded_join _ 879923214300545339652258603367973973369333624440834298282927850401734295497310554701168635 _ _ widereplayChain165 rw166 (by decide +kernel)
private theorem smallPrime769 : IsPrimeNat 769 :=
  primeNatOfCompact 769 11 10 [2,2,2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7691 : IsPrimeNat 7691 :=
  primeNatOfCompact 7691 2 13 [2,5,769]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime769 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15383 : IsPrimeNat 15383 :=
  primeNatOfCompact 15383 5 14 [2,7691]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7691 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2341 : IsPrimeNat 2341 :=
  primeNatOfCompact 2341 7 12 [2,2,3,3,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72023207 : IsPrimeNat 72023207 :=
  primeNatOfCompact 72023207 5 27 [2,2341,15383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2341 (PrimeFactors.cons smallPrime15383 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw167 : intervalExcluded (runQ 72023207 271 3) 5465517334266967796904300204834570885996864951065153458281257199679449972129756607120670730 :=
  replay_one_prime 72023207 271 3 3 3 301 24 5465517334266967796904300204834570885996864951065153458281257199679449972129756607120670730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72023207.2 (lucasChecks_of_half (72023207) (runP 72023207 271) 3 301 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72023207 271) (runQ 72023207 271 3) 3 301 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain167 : intervalExcluded (runQ 95357623 52 1) 5465517334266967796904300204834570885996864951065153458281257199679449972129756607120670730 :=
  intervalExcluded_join _ 2197396626846228535514297258086077051242613588564033698957003268008007709337438570927882235 _ _ widereplayChain166 rw167 (by decide +kernel)
private theorem smallPrime3079 : IsPrimeNat 3079 :=
  primeNatOfCompact 3079 6 12 [2,3,3,3,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime443 : IsPrimeNat 443 :=
  primeNatOfCompact 443 2 9 [2,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90023803 : IsPrimeNat 90023803 :=
  primeNatOfCompact 90023803 3 27 [2,3,11,443,3079]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime443 (PrimeFactors.cons smallPrime3079 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw168 : intervalExcluded (runQ 90023803 274 1) 13663003253746661360298958403584751704558705056615821483569333888069562563060117532322037755 :=
  replay_one_prime 90023803 274 1 3 2 302 6 13663003253746661360298958403584751704558705056615821483569333888069562563060117532322037755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90023803.2 (lucasChecks_of_half (90023803) (runP 90023803 274) 3 302 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90023803 274) (runQ 90023803 274 1) 2 302 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain168 : intervalExcluded (runQ 95357623 52 1) 13663003253746661360298958403584751704558705056615821483569333888069562563060117532322037755 :=
  intervalExcluded_join _ 5465517334266967796904300204834570885996864951065153458281257199679449972129756607120670730 _ _ widereplayChain167 rw168 (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime227 : IsPrimeNat 227 :=
  primeNatOfCompact 227 2 8 [2,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5903 : IsPrimeNat 5903 :=
  primeNatOfCompact 5903 5 13 [2,13,227]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime227 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11807 : IsPrimeNat 11807 :=
  primeNatOfCompact 11807 5 14 [2,5903]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5903 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime953 : IsPrimeNat 953 :=
  primeNatOfCompact 953 3 10 [2,2,2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112520711 : IsPrimeNat 112520711 :=
  primeNatOfCompact 112520711 14 27 [2,5,953,11807]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime953 (PrimeFactors.cons smallPrime11807 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw169 : intervalExcluded (runQ 112520711 275 1) 34154763279815844930191762108312202952710350043970203906633365997257005395662006424688394235 :=
  replay_one_prime 112520711 275 1 3 2 303 6 34154763279815844930191762108312202952710350043970203906633365997257005395662006424688394235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112520711.2 (lucasChecks_of_half (112520711) (runP 112520711 275) 3 303 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112520711 275) (runQ 112520711 275 1) 2 303 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain169 : intervalExcluded (runQ 95357623 52 1) 34154763279815844930191762108312202952710350043970203906633365997257005395662006424688394235 :=
  intervalExcluded_join _ 13663003253746661360298958403584751704558705056615821483569333888069562563060117532322037755 _ _ widereplayChain168 rw169 (by decide +kernel)
private theorem smallPrime4903 : IsPrimeNat 4903 :=
  primeNatOfCompact 4903 3 13 [2,3,19,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime43 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70210961 : IsPrimeNat 70210961 :=
  primeNatOfCompact 70210961 3 27 [2,2,2,2,5,179,4903]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime4903 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw170 : intervalExcluded (runQ 70210961 275 3) 85247906142483666871807858800607324898145417201764403058231045174683893094547356788939816970 :=
  replay_one_prime 70210961 275 3 3 3 305 24 85247906142483666871807858800607324898145417201764403058231045174683893094547356788939816970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70210961.2 (lucasChecks_of_half (70210961) (runP 70210961 275) 3 305 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70210961 275) (runQ 70210961 275 3) 3 305 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain170 : intervalExcluded (runQ 95357623 52 1) 85247906142483666871807858800607324898145417201764403058231045174683893094547356788939816970 :=
  intervalExcluded_join _ 34154763279815844930191762108312202952710350043970203906633365997257005395662006424688394235 _ _ widereplayChain169 rw170 (by decide +kernel)
private theorem smallPrime2473 : IsPrimeNat 2473 :=
  primeNatOfCompact 2473 5 12 [2,2,2,3,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2,2,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14615431 : IsPrimeNat 14615431 :=
  primeNatOfCompact 14615431 3 24 [2,3,5,197,2473]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime197 (PrimeFactors.cons smallPrime2473 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87692587 : IsPrimeNat 87692587 :=
  primeNatOfCompact 87692587 2 27 [2,3,14615431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime14615431 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw171 : intervalExcluded (runQ 87692587 278 1) 212947076054622962737542604071634156708605174528718428129391135810885639143788198849297776635 :=
  replay_one_prime 87692587 278 1 3 2 306 6 212947076054622962737542604071634156708605174528718428129391135810885639143788198849297776635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87692587.2 (lucasChecks_of_half (87692587) (runP 87692587 278) 3 306 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87692587 278) (runQ 87692587 278 1) 2 306 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain171 : intervalExcluded (runQ 95357623 52 1) 212947076054622962737542604071634156708605174528718428129391135810885639143788198849297776635 :=
  intervalExcluded_join _ 85247906142483666871807858800607324898145417201764403058231045174683893094547356788939816970 _ _ widereplayChain170 rw171 (by decide +kernel)
private theorem smallPrime20899 : IsPrimeNat 20899 :=
  primeNatOfCompact 20899 2 15 [2,3,3,3,3,3,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2382487 : IsPrimeNat 2382487 :=
  primeNatOfCompact 2382487 14 22 [2,3,19,20899]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime20899 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109594403 : IsPrimeNat 109594403 :=
  primeNatOfCompact 109594403 2 27 [2,23,2382487]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime2382487 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw172 : intervalExcluded (runQ 109594403 277 3) 532264093675375296917907721898912952331718280022590791760745484283316502528016394620313272330 :=
  replay_one_prime 109594403 277 3 3 3 307 24 532264093675375296917907721898912952331718280022590791760745484283316502528016394620313272330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109594403.2 (lucasChecks_of_half (109594403) (runP 109594403 277) 3 307 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109594403 277) (runQ 109594403 277 3) 3 307 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain172 : intervalExcluded (runQ 95357623 52 1) 532264093675375296917907721898912952331718280022590791760745484283316502528016394620313272330 :=
  intervalExcluded_join _ 212947076054622962737542604071634156708605174528718428129391135810885639143788198849297776635 _ _ widereplayChain171 rw172 (by decide +kernel)
private theorem smallPrime7583 : IsPrimeNat 7583 :=
  primeNatOfCompact 7583 5 13 [2,17,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime223 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68398661 : IsPrimeNat 68398661 :=
  primeNatOfCompact 68398661 2 27 [2,2,5,11,41,7583]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime7583 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw173 : intervalExcluded (runQ 68398661 281 1) 1328759509945931781996652332672354565225246336084088524388050126493244127151983715010593423355 :=
  replay_one_prime 68398661 281 1 3 2 309 6 1328759509945931781996652332672354565225246336084088524388050126493244127151983715010593423355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68398661.2 (lucasChecks_of_half (68398661) (runP 68398661 281) 3 309 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68398661 281) (runQ 68398661 281 1) 2 309 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain173 : intervalExcluded (runQ 95357623 52 1) 1328759509945931781996652332672354565225246336084088524388050126493244127151983715010593423355 :=
  intervalExcluded_join _ 532264093675375296917907721898912952331718280022590791760745484283316502528016394620313272330 _ _ widereplayChain172 rw173 (by decide +kernel)
#print axioms widereplayChain173
end Erdos287
