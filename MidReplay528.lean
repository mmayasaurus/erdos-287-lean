module

public import CompactPrime
public import MidReplay480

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
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime659 : IsPrimeNat 659 :=
  primeNatOfCompact 659 2 10 [2,7,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1319 : IsPrimeNat 1319 :=
  primeNatOfCompact 1319 13 11 [2,659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime659 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime42209 : IsPrimeNat 42209 :=
  primeNatOfCompact 42209 3 16 [2,2,2,2,2,1319]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1319 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123672371 : IsPrimeNat 123672371 :=
  primeNatOfCompact 123672371 6 27 [2,5,293,42209]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime293 (PrimeFactors.cons smallPrime42209 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw480 : intervalExcluded (runQ 123672371 1125 1) 281830384605708815977274042370158451470140015582207937414654077249887573608985804754814595724880462292835864090635354104492910298540299033434687195040955944656919502885953482607862905087728917800929548273041749276170164217865709175735970479879191756717224743736524977574831953659048438750860388905190598992797475917380623939344466606360351851151355 :=
  replay_one_prime 123672371 1125 1 3 2 1153 6 281830384605708815977274042370158451470140015582207937414654077249887573608985804754814595724880462292835864090635354104492910298540299033434687195040955944656919502885953482607862905087728917800929548273041749276170164217865709175735970479879191756717224743736524977574831953659048438750860388905190598992797475917380623939344466606360351851151355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123672371.2 (lucasChecks_of_half (123672371) (runP 123672371 1125) 3 1153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123672371 1125) (runQ 123672371 1125 1) 2 1153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain480 : intervalExcluded (runQ 116063459 497 3) 281830384605708815977274042370158451470140015582207937414654077249887573608985804754814595724880462292835864090635354104492910298540299033434687195040955944656919502885953482607862905087728917800929548273041749276170164217865709175735970479879191756717224743736524977574831953659048438750860388905190598992797475917380623939344466606360351851151355 :=
  intervalExcluded_join _ 115563484465293538238209657463416513936331555247577491677734621134805124150224517292601677453688117933726687188955151946007484320365525192289560873088599476441520993594247968687002280684361163685359472760522430869086022372458490496949893298558051630148537126545716987812508996243130180772658881837336248142856915899717671968628285467256193978204155 _ _ midreplayChain479 rw480 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime51043 : IsPrimeNat 51043 :=
  primeNatOfCompact 51043 2 16 [2,3,47,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime181 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime743 : IsPrimeNat 743 :=
  primeNatOfCompact 743 5 10 [2,7,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75849899 : IsPrimeNat 75849899 :=
  primeNatOfCompact 75849899 2 27 [2,743,51043]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime743 (PrimeFactors.cons smallPrime51043 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw481 : intervalExcluded (runQ 75849899 1127 1) 691401192833091831490343866993485203190824948209940868681165104511246743044867758962473739569786847605110076359817455255386757074798591161992637687538142509313642379995440701124899043352239913135644770411196890706682742024523101818528137107222379587066672098417723459349809623266994841244224117335291566759181491742832444616308356158266115736207355 :=
  replay_one_prime 75849899 1127 1 3 2 1155 6 691401192833091831490343866993485203190824948209940868681165104511246743044867758962473739569786847605110076359817455255386757074798591161992637687538142509313642379995440701124899043352239913135644770411196890706682742024523101818528137107222379587066672098417723459349809623266994841244224117335291566759181491742832444616308356158266115736207355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75849899.2 (lucasChecks_of_half (75849899) (runP 75849899 1127) 3 1155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75849899 1127) (runQ 75849899 1127 1) 2 1155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain481 : intervalExcluded (runQ 116063459 497 3) 691401192833091831490343866993485203190824948209940868681165104511246743044867758962473739569786847605110076359817455255386757074798591161992637687538142509313642379995440701124899043352239913135644770411196890706682742024523101818528137107222379587066672098417723459349809623266994841244224117335291566759181491742832444616308356158266115736207355 :=
  intervalExcluded_join _ 281830384605708815977274042370158451470140015582207937414654077249887573608985804754814595724880462292835864090635354104492910298540299033434687195040955944656919502885953482607862905087728917800929548273041749276170164217865709175735970479879191756717224743736524977574831953659048438750860388905190598992797475917380623939344466606360351851151355 _ _ midreplayChain480 rw481 (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93933529 : IsPrimeNat 93933529 :=
  primeNatOfCompact 93933529 17 27 [2,2,2,3,13,37,79,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime103 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw482 : intervalExcluded (runQ 93933529 1126 3) 1712480961843385545258572561848887502012263663175134318281621287284646925211083905007349763975744262318218456848231989549203601494618961379874194163629856593605900427024451251198001909291926284449886188381569369206569776493968950330195311249583852508247513117722466069013899765156690179979401744706713798251175276341201508482084988567613485476741130 :=
  replay_one_prime 93933529 1126 3 3 3 1156 24 1712480961843385545258572561848887502012263663175134318281621287284646925211083905007349763975744262318218456848231989549203601494618961379874194163629856593605900427024451251198001909291926284449886188381569369206569776493968950330195311249583852508247513117722466069013899765156690179979401744706713798251175276341201508482084988567613485476741130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93933529.2 (lucasChecks_of_half (93933529) (runP 93933529 1126) 3 1156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93933529 1126) (runQ 93933529 1126 3) 3 1156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain482 : intervalExcluded (runQ 116063459 497 3) 1712480961843385545258572561848887502012263663175134318281621287284646925211083905007349763975744262318218456848231989549203601494618961379874194163629856593605900427024451251198001909291926284449886188381569369206569776493968950330195311249583852508247513117722466069013899765156690179979401744706713798251175276341201508482084988567613485476741130 :=
  intervalExcluded_join _ 691401192833091831490343866993485203190824948209940868681165104511246743044867758962473739569786847605110076359817455255386757074798591161992637687538142509313642379995440701124899043352239913135644770411196890706682742024523101818528137107222379587066672098417723459349809623266994841244224117335291566759181491742832444616308356158266115736207355 _ _ midreplayChain481 rw482 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1609 : IsPrimeNat 1609 :=
  primeNatOfCompact 1609 7 11 [2,2,2,3,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67579 : IsPrimeNat 67579 :=
  primeNatOfCompact 67579 7 17 [2,3,7,1609]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1609 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112181141 : IsPrimeNat 112181141 :=
  primeNatOfCompact 112181141 2 27 [2,2,5,83,67579]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime67579 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw483 : intervalExcluded (runQ 112181141 1129 1) 4090298113687785620617187926996786622514214998306435408236167414459228586042392984308299753304907509033564608788283221432673644295332722947718094094634473156801831947269652272050153063120768999905854488502936905697288605503332392986398642998464421570936995925247811459436683583237026007477790900810079524389223087550480308952120218468249743875112955 :=
  replay_one_prime 112181141 1129 1 3 2 1157 6 4090298113687785620617187926996786622514214998306435408236167414459228586042392984308299753304907509033564608788283221432673644295332722947718094094634473156801831947269652272050153063120768999905854488502936905697288605503332392986398642998464421570936995925247811459436683583237026007477790900810079524389223087550480308952120218468249743875112955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112181141.2 (lucasChecks_of_half (112181141) (runP 112181141 1129) 3 1157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112181141 1129) (runQ 112181141 1129 1) 2 1157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain483 : intervalExcluded (runQ 116063459 497 3) 4090298113687785620617187926996786622514214998306435408236167414459228586042392984308299753304907509033564608788283221432673644295332722947718094094634473156801831947269652272050153063120768999905854488502936905697288605503332392986398642998464421570936995925247811459436683583237026007477790900810079524389223087550480308952120218468249743875112955 :=
  intervalExcluded_join _ 1712480961843385545258572561848887502012263663175134318281621287284646925211083905007349763975744262318218456848231989549203601494618961379874194163629856593605900427024451251198001909291926284449886188381569369206569776493968950330195311249583852508247513117722466069013899765156690179979401744706713798251175276341201508482084988567613485476741130 _ _ midreplayChain482 rw483 (by decide +kernel)
private theorem smallPrime3823 : IsPrimeNat 3823 :=
  primeNatOfCompact 3823 3 12 [2,3,7,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime38231 : IsPrimeNat 38231 :=
  primeNatOfCompact 38231 13 16 [2,5,3823]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3823 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69580421 : IsPrimeNat 69580421 :=
  primeNatOfCompact 69580421 2 27 [2,2,5,7,13,38231]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime38231 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw484 : intervalExcluded (runQ 69580421 1131 1) 10148039580588754612160352899122453348614350715747348753187646616094040703403593575344999945370554070032742084881773360266380436464752990800069896825965800556921434074637276353352697072189083220581552675588279482194057545890883203155548751413104518394131061332457912892015561388002670159621708216654154885106112810697201899527785820742643090498519035 :=
  replay_one_prime 69580421 1131 1 3 2 1159 6 10148039580588754612160352899122453348614350715747348753187646616094040703403593575344999945370554070032742084881773360266380436464752990800069896825965800556921434074637276353352697072189083220581552675588279482194057545890883203155548751413104518394131061332457912892015561388002670159621708216654154885106112810697201899527785820742643090498519035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69580421.2 (lucasChecks_of_half (69580421) (runP 69580421 1131) 3 1159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69580421 1131) (runQ 69580421 1131 1) 2 1159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain484 : intervalExcluded (runQ 116063459 497 3) 10148039580588754612160352899122453348614350715747348753187646616094040703403593575344999945370554070032742084881773360266380436464752990800069896825965800556921434074637276353352697072189083220581552675588279482194057545890883203155548751413104518394131061332457912892015561388002670159621708216654154885106112810697201899527785820742643090498519035 :=
  intervalExcluded_join _ 4090298113687785620617187926996786622514214998306435408236167414459228586042392984308299753304907509033564608788283221432673644295332722947718094094634473156801831947269652272050153063120768999905854488502936905697288605503332392986398642998464421570936995925247811459436683583237026007477790900810079524389223087550480308952120218468249743875112955 _ _ midreplayChain483 rw484 (by decide +kernel)
private theorem smallPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23027 : IsPrimeNat 23027 :=
  primeNatOfCompact 23027 2 15 [2,29,397]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime397 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83311687 : IsPrimeNat 83311687 :=
  primeNatOfCompact 83311687 3 27 [2,3,3,3,67,23027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime23027 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw485 : intervalExcluded (runQ 83311687 1130 3) 24301384931304787591558542439438025477076681399745169417857056862206564735997214579209101148259183418828232968794418021571065905038858207019164279632259087616117304010486381106634042903650534281476746870577954137100532792788057363862529371329022896677718854811399792465551918678001790518129914544530253389455100660327868278614305599006053404256501770 :=
  replay_one_prime 83311687 1130 3 3 3 1160 24 24301384931304787591558542439438025477076681399745169417857056862206564735997214579209101148259183418828232968794418021571065905038858207019164279632259087616117304010486381106634042903650534281476746870577954137100532792788057363862529371329022896677718854811399792465551918678001790518129914544530253389455100660327868278614305599006053404256501770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83311687.2 (lucasChecks_of_half (83311687) (runP 83311687 1130) 3 1160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83311687 1130) (runQ 83311687 1130 3) 3 1160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain485 : intervalExcluded (runQ 116063459 497 3) 24301384931304787591558542439438025477076681399745169417857056862206564735997214579209101148259183418828232968794418021571065905038858207019164279632259087616117304010486381106634042903650534281476746870577954137100532792788057363862529371329022896677718854811399792465551918678001790518129914544530253389455100660327868278614305599006053404256501770 :=
  intervalExcluded_join _ 10148039580588754612160352899122453348614350715747348753187646616094040703403593575344999945370554070032742084881773360266380436464752990800069896825965800556921434074637276353352697072189083220581552675588279482194057545890883203155548751413104518394131061332457912892015561388002670159621708216654154885106112810697201899527785820742643090498519035 _ _ midreplayChain484 rw485 (by decide +kernel)
private theorem smallPrime491 : IsPrimeNat 491 :=
  primeNatOfCompact 491 2 9 [2,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8839 : IsPrimeNat 8839 :=
  primeNatOfCompact 8839 3 14 [2,3,3,491]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime491 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104035031 : IsPrimeNat 104035031 :=
  primeNatOfCompact 104035031 7 27 [2,5,11,107,8839]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime8839 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw486 : intervalExcluded (runQ 104035031 1133 1) 60692453260998698718853413711374026145610575351801772840994346068839602076788507107332271244039980681521458101880695597992260320782141160383492736754562244794646393905512319862313842213676776156027091048095819895468739679085411492848933016675689408511828072082815381293317473976379695554818178670840161760493854128901032733368030827081159336012021755 :=
  replay_one_prime 104035031 1133 1 3 2 1161 6 60692453260998698718853413711374026145610575351801772840994346068839602076788507107332271244039980681521458101880695597992260320782141160383492736754562244794646393905512319862313842213676776156027091048095819895468739679085411492848933016675689408511828072082815381293317473976379695554818178670840161760493854128901032733368030827081159336012021755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104035031.2 (lucasChecks_of_half (104035031) (runP 104035031 1133) 3 1161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104035031 1133) (runQ 104035031 1133 1) 2 1161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain486 : intervalExcluded (runQ 116063459 497 3) 60692453260998698718853413711374026145610575351801772840994346068839602076788507107332271244039980681521458101880695597992260320782141160383492736754562244794646393905512319862313842213676776156027091048095819895468739679085411492848933016675689408511828072082815381293317473976379695554818178670840161760493854128901032733368030827081159336012021755 :=
  intervalExcluded_join _ 24301384931304787591558542439438025477076681399745169417857056862206564735997214579209101148259183418828232968794418021571065905038858207019164279632259087616117304010486381106634042903650534281476746870577954137100532792788057363862529371329022896677718854811399792465551918678001790518129914544530253389455100660327868278614305599006053404256501770 _ _ midreplayChain485 rw486 (by decide +kernel)
private theorem smallPrime499 : IsPrimeNat 499 :=
  primeNatOfCompact 499 7 9 [2,3,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125831833 : IsPrimeNat 125831833 :=
  primeNatOfCompact 125831833 5 27 [2,2,2,3,7,19,79,499]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime499 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw487 : intervalExcluded (runQ 125831833 1132 3) 146816751428627798849948469868952634973350536142039250783362310114146672620550372165490053647232365306652031502587790345549995289128809234954750463005351310465896133235556858004055545233023026892616254696743218677652913046551581105492199710740155684900581775979608007782148849484702048017743627218668704089480180003488156300596470867051086263730831370 :=
  replay_one_prime 125831833 1132 3 3 3 1162 24 146816751428627798849948469868952634973350536142039250783362310114146672620550372165490053647232365306652031502587790345549995289128809234954750463005351310465896133235556858004055545233023026892616254696743218677652913046551581105492199710740155684900581775979608007782148849484702048017743627218668704089480180003488156300596470867051086263730831370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125831833.2 (lucasChecks_of_half (125831833) (runP 125831833 1132) 3 1162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125831833 1132) (runQ 125831833 1132 3) 3 1162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain487 : intervalExcluded (runQ 116063459 497 3) 146816751428627798849948469868952634973350536142039250783362310114146672620550372165490053647232365306652031502587790345549995289128809234954750463005351310465896133235556858004055545233023026892616254696743218677652913046551581105492199710740155684900581775979608007782148849484702048017743627218668704089480180003488156300596470867051086263730831370 :=
  intervalExcluded_join _ 60692453260998698718853413711374026145610575351801772840994346068839602076788507107332271244039980681521458101880695597992260320782141160383492736754562244794646393905512319862313842213676776156027091048095819895468739679085411492848933016675689408511828072082815381293317473976379695554818178670840161760493854128901032733368030827081159336012021755 _ _ midreplayChain486 rw487 (by decide +kernel)
private theorem smallPrime661 : IsPrimeNat 661 :=
  primeNatOfCompact 661 2 10 [2,2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4333517 : IsPrimeNat 4333517 :=
  primeNatOfCompact 4333517 2 23 [2,2,11,149,661]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime149 (PrimeFactors.cons smallPrime661 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78003307 : IsPrimeNat 78003307 :=
  primeNatOfCompact 78003307 2 27 [2,3,3,4333517]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4333517 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw488 : intervalExcluded (runQ 78003307 1134 3) 364047534281089039922887475679327095371334173898653555651679993187828327906477693573421137720898840958660359194482264429083612455568958271429155179649924066929029289778717438244605462907430799478984042084176050639939234321237878567885359824399142659460276470751009060503452916434969381875150705345963483068195563875393843361700398981206673402374389770 :=
  replay_one_prime 78003307 1134 3 3 3 1164 24 364047534281089039922887475679327095371334173898653555651679993187828327906477693573421137720898840958660359194482264429083612455568958271429155179649924066929029289778717438244605462907430799478984042084176050639939234321237878567885359824399142659460276470751009060503452916434969381875150705345963483068195563875393843361700398981206673402374389770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78003307.2 (lucasChecks_of_half (78003307) (runP 78003307 1134) 3 1164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78003307 1134) (runQ 78003307 1134 3) 3 1164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain488 : intervalExcluded (runQ 116063459 497 3) 364047534281089039922887475679327095371334173898653555651679993187828327906477693573421137720898840958660359194482264429083612455568958271429155179649924066929029289778717438244605462907430799478984042084176050639939234321237878567885359824399142659460276470751009060503452916434969381875150705345963483068195563875393843361700398981206673402374389770 :=
  intervalExcluded_join _ 146816751428627798849948469868952634973350536142039250783362310114146672620550372165490053647232365306652031502587790345549995289128809234954750463005351310465896133235556858004055545233023026892616254696743218677652913046551581105492199710740155684900581775979608007782148849484702048017743627218668704089480180003488156300596470867051086263730831370 _ _ midreplayChain487 rw488 (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime27799 : IsPrimeNat 27799 :=
  primeNatOfCompact 27799 7 15 [2,3,41,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime113 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96184541 : IsPrimeNat 96184541 :=
  primeNatOfCompact 96184541 2 27 [2,2,5,173,27799]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime173 (PrimeFactors.cons smallPrime27799 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw489 : intervalExcluded (runQ 96184541 1137 1) 897801550567806420953757953950971331437396675350089266558270305735996411190157563014556855426204971669745915362701387436100223665152636289781065435402642276754290989558222919093756426912611716248110332916812278074192713934031332847613516573846596978092377546820822142101381616612969661522558008970766939962575227985934955756966813099968479729821941755 :=
  replay_one_prime 96184541 1137 1 3 2 1165 6 897801550567806420953757953950971331437396675350089266558270305735996411190157563014556855426204971669745915362701387436100223665152636289781065435402642276754290989558222919093756426912611716248110332916812278074192713934031332847613516573846596978092377546820822142101381616612969661522558008970766939962575227985934955756966813099968479729821941755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96184541.2 (lucasChecks_of_half (96184541) (runP 96184541 1137) 3 1165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96184541 1137) (runQ 96184541 1137 1) 2 1165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain489 : intervalExcluded (runQ 116063459 497 3) 897801550567806420953757953950971331437396675350089266558270305735996411190157563014556855426204971669745915362701387436100223665152636289781065435402642276754290989558222919093756426912611716248110332916812278074192713934031332847613516573846596978092377546820822142101381616612969661522558008970766939962575227985934955756966813099968479729821941755 :=
  intervalExcluded_join _ 364047534281089039922887475679327095371334173898653555651679993187828327906477693573421137720898840958660359194482264429083612455568958271429155179649924066929029289778717438244605462907430799478984042084176050639939234321237878567885359824399142659460276470751009060503452916434969381875150705345963483068195563875393843361700398981206673402374389770 _ _ midreplayChain488 rw489 (by decide +kernel)
private theorem smallPrime433 : IsPrimeNat 433 :=
  primeNatOfCompact 433 5 9 [2,2,2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime58889 : IsPrimeNat 58889 :=
  primeNatOfCompact 58889 3 16 [2,2,2,17,433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime433 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3180007 : IsPrimeNat 3180007 :=
  primeNatOfCompact 3180007 3 22 [2,3,3,3,58889]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime58889 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114480253 : IsPrimeNat 114480253 :=
  primeNatOfCompact 114480253 6 27 [2,2,3,3,3180007]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3180007 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw490 : intervalExcluded (runQ 114480253 1138 1) 2137153176263424134358778337759485645800399984347528004696206302903586562005660949689824095372589405746820475785992295729430677192570084335509126890868037613473193188503040587535823796743632600312515535822557962769504398049256840438049308227060138598385593770865259199932515540504617471375713194371841289775483206420094351265893492724326788677930844155 :=
  replay_one_prime 114480253 1138 1 3 2 1166 6 2137153176263424134358778337759485645800399984347528004696206302903586562005660949689824095372589405746820475785992295729430677192570084335509126890868037613473193188503040587535823796743632600312515535822557962769504398049256840438049308227060138598385593770865259199932515540504617471375713194371841289775483206420094351265893492724326788677930844155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114480253.2 (lucasChecks_of_half (114480253) (runP 114480253 1138) 3 1166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114480253 1138) (runQ 114480253 1138 1) 2 1166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain490 : intervalExcluded (runQ 116063459 497 3) 2137153176263424134358778337759485645800399984347528004696206302903586562005660949689824095372589405746820475785992295729430677192570084335509126890868037613473193188503040587535823796743632600312515535822557962769504398049256840438049308227060138598385593770865259199932515540504617471375713194371841289775483206420094351265893492724326788677930844155 :=
  intervalExcluded_join _ 897801550567806420953757953950971331437396675350089266558270305735996411190157563014556855426204971669745915362701387436100223665152636289781065435402642276754290989558222919093756426912611716248110332916812278074192713934031332847613516573846596978092377546820822142101381616612969661522558008970766939962575227985934955756966813099968479729821941755 _ _ midreplayChain489 rw490 (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime847309 : IsPrimeNat 847309 :=
  primeNatOfCompact 847309 2 20 [2,2,3,7,7,11,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime131 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71173957 : IsPrimeNat 71173957 :=
  primeNatOfCompact 71173957 5 27 [2,2,3,7,847309]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime847309 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw491 : intervalExcluded (runQ 71173957 1140 1) 5314790779499286047581111197726829191976537615399981034721982505261893336660209728565247091185676444767457089051393234030598540098784159814248494731687408195218564817504667993580673126884443440859312821695692795932738091977091987848544766148709491095046287868250319505840060083784315263843581538575183755727890691784754154690472216819473580699062108155 :=
  replay_one_prime 71173957 1140 1 3 2 1168 6 5314790779499286047581111197726829191976537615399981034721982505261893336660209728565247091185676444767457089051393234030598540098784159814248494731687408195218564817504667993580673126884443440859312821695692795932738091977091987848544766148709491095046287868250319505840060083784315263843581538575183755727890691784754154690472216819473580699062108155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71173957.2 (lucasChecks_of_half (71173957) (runP 71173957 1140) 3 1168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71173957 1140) (runQ 71173957 1140 1) 2 1168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain491 : intervalExcluded (runQ 116063459 497 3) 5314790779499286047581111197726829191976537615399981034721982505261893336660209728565247091185676444767457089051393234030598540098784159814248494731687408195218564817504667993580673126884443440859312821695692795932738091977091987848544766148709491095046287868250319505840060083784315263843581538575183755727890691784754154690472216819473580699062108155 :=
  intervalExcluded_join _ 2137153176263424134358778337759485645800399984347528004696206302903586562005660949689824095372589405746820475785992295729430677192570084335509126890868037613473193188503040587535823796743632600312515535822557962769504398049256840438049308227060138598385593770865259199932515540504617471375713194371841289775483206420094351265893492724326788677930844155 _ _ midreplayChain490 rw491 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1747 : IsPrimeNat 1747 :=
  primeNatOfCompact 1747 2 11 [2,3,3,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime97 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4419911 : IsPrimeNat 4419911 :=
  primeNatOfCompact 4419911 11 23 [2,5,11,23,1747]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime1747 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88398221 : IsPrimeNat 88398221 :=
  primeNatOfCompact 88398221 2 27 [2,2,5,4419911]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime4419911 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw492 : intervalExcluded (runQ 88398221 1141 1) 13201965148430349527321955222532616657567413286883586559706452264787652878496459638799082796147994930197514952441993339213711849965843095967230187474585379946154794682571950013350274297636481634626046286014123017579873576221406503481743322670873574125362560921186681442985119457097050738008517083811684623757650491070254312177600287609911661657283624955 :=
  replay_one_prime 88398221 1141 1 3 2 1169 6 13201965148430349527321955222532616657567413286883586559706452264787652878496459638799082796147994930197514952441993339213711849965843095967230187474585379946154794682571950013350274297636481634626046286014123017579873576221406503481743322670873574125362560921186681442985119457097050738008517083811684623757650491070254312177600287609911661657283624955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88398221.2 (lucasChecks_of_half (88398221) (runP 88398221 1141) 3 1169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88398221 1141) (runQ 88398221 1141 1) 2 1169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain492 : intervalExcluded (runQ 116063459 497 3) 13201965148430349527321955222532616657567413286883586559706452264787652878496459638799082796147994930197514952441993339213711849965843095967230187474585379946154794682571950013350274297636481634626046286014123017579873576221406503481743322670873574125362560921186681442985119457097050738008517083811684623757650491070254312177600287609911661657283624955 :=
  intervalExcluded_join _ 5314790779499286047581111197726829191976537615399981034721982505261893336660209728565247091185676444767457089051393234030598540098784159814248494731687408195218564817504667993580673126884443440859312821695692795932738091977091987848544766148709491095046287868250319505840060083784315263843581538575183755727890691784754154690472216819473580699062108155 _ _ midreplayChain491 rw492 (by decide +kernel)
private theorem smallPrime31769 : IsPrimeNat 31769 :=
  primeNatOfCompact 31769 6 15 [2,2,2,11,19,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17917717 : IsPrimeNat 17917717 :=
  primeNatOfCompact 17917717 2 25 [2,2,3,47,31769]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime31769 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107506303 : IsPrimeNat 107506303 :=
  primeNatOfCompact 107506303 3 27 [2,3,17917717]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17917717 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw493 : intervalExcluded (runQ 107506303 1142 1) 32111380735650621988878733129844862234756728322528861353771575295238071386401827574245068827907149303565235601839985577300047427359843984315275453459398931927859522015660674380225109592981962351166388828486921052567703039791991348999633207896382976635110959059890006039239985991253625727303205665031095186907233625461705940259175268531214194940900802555 :=
  replay_one_prime 107506303 1142 1 3 2 1170 6 32111380735650621988878733129844862234756728322528861353771575295238071386401827574245068827907149303565235601839985577300047427359843984315275453459398931927859522015660674380225109592981962351166388828486921052567703039791991348999633207896382976635110959059890006039239985991253625727303205665031095186907233625461705940259175268531214194940900802555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime107506303.2 (lucasChecks_of_half (107506303) (runP 107506303 1142) 3 1170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107506303 1142) (runQ 107506303 1142 1) 2 1170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain493 : intervalExcluded (runQ 116063459 497 3) 32111380735650621988878733129844862234756728322528861353771575295238071386401827574245068827907149303565235601839985577300047427359843984315275453459398931927859522015660674380225109592981962351166388828486921052567703039791991348999633207896382976635110959059890006039239985991253625727303205665031095186907233625461705940259175268531214194940900802555 :=
  intervalExcluded_join _ 13201965148430349527321955222532616657567413286883586559706452264787652878496459638799082796147994930197514952441993339213711849965843095967230187474585379946154794682571950013350274297636481634626046286014123017579873576221406503481743322670873574125362560921186681442985119457097050738008517083811684623757650491070254312177600287609911661657283624955 _ _ midreplayChain492 rw493 (by decide +kernel)
private theorem smallPrime2129 : IsPrimeNat 2129 :=
  primeNatOfCompact 2129 3 12 [2,2,2,2,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime701 : IsPrimeNat 701 :=
  primeNatOfCompact 701 2 10 [2,2,5,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime62682019 : IsPrimeNat 62682019 :=
  primeNatOfCompact 62682019 7 26 [2,3,7,701,2129]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime701 (PrimeFactors.cons smallPrime2129 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw494 : intervalExcluded (runQ 62682019 1142 3) 74890722542594968217583095150834649077325399426695650223428317661190280170486215962372115611758453376707144909783025872112727810672490912905294416606462956118276979102018258001266532020336617128508130605462450947403474965615713072593730238510463066438758709911185300324642567141890968073107615141649387537641500679216158536108845231387174397034385899530 :=
  replay_one_prime 62682019 1142 3 3 3 1171 24 74890722542594968217583095150834649077325399426695650223428317661190280170486215962372115611758453376707144909783025872112727810672490912905294416606462956118276979102018258001266532020336617128508130605462450947403474965615713072593730238510463066438758709911185300324642567141890968073107615141649387537641500679216158536108845231387174397034385899530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime62682019.2 (lucasChecks_of_half (62682019) (runP 62682019 1142) 3 1171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 62682019 1142) (runQ 62682019 1142 3) 3 1171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain494 : intervalExcluded (runQ 116063459 497 3) 74890722542594968217583095150834649077325399426695650223428317661190280170486215962372115611758453376707144909783025872112727810672490912905294416606462956118276979102018258001266532020336617128508130605462450947403474965615713072593730238510463066438758709911185300324642567141890968073107615141649387537641500679216158536108845231387174397034385899530 :=
  intervalExcluded_join _ 32111380735650621988878733129844862234756728322528861353771575295238071386401827574245068827907149303565235601839985577300047427359843984315275453459398931927859522015660674380225109592981962351166388828486921052567703039791991348999633207896382976635110959059890006039239985991253625727303205665031095186907233625461705940259175268531214194940900802555 _ _ midreplayChain493 rw494 (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16057 : IsPrimeNat 16057 :=
  primeNatOfCompact 16057 7 14 [2,2,2,3,3,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime223 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime487 : IsPrimeNat 487 :=
  primeNatOfCompact 487 3 9 [2,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78197591 : IsPrimeNat 78197591 :=
  primeNatOfCompact 78197591 17 27 [2,5,487,16057]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime487 (PrimeFactors.cons smallPrime16057 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw495 : intervalExcluded (runQ 78197591 1145 1) 186856587726707443911038088390836651167130368225068849095326881614577032113375013876411545914403373890822318420628568326425139408266121081983170788559819625439568908478687357333385121271051797758418510331026034915774472655067367693565768082721574111707661495247066449470894250759587973322139715628244389258392815162497154592221996259766764250046461378555 :=
  replay_one_prime 78197591 1145 1 3 2 1173 6 186856587726707443911038088390836651167130368225068849095326881614577032113375013876411545914403373890822318420628568326425139408266121081983170788559819625439568908478687357333385121271051797758418510331026034915774472655067367693565768082721574111707661495247066449470894250759587973322139715628244389258392815162497154592221996259766764250046461378555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78197591.2 (lucasChecks_of_half (78197591) (runP 78197591 1145) 3 1173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78197591 1145) (runQ 78197591 1145 1) 2 1173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain495 : intervalExcluded (runQ 116063459 497 3) 186856587726707443911038088390836651167130368225068849095326881614577032113375013876411545914403373890822318420628568326425139408266121081983170788559819625439568908478687357333385121271051797758418510331026034915774472655067367693565768082721574111707661495247066449470894250759587973322139715628244389258392815162497154592221996259766764250046461378555 :=
  intervalExcluded_join _ 74890722542594968217583095150834649077325399426695650223428317661190280170486215962372115611758453376707144909783025872112727810672490912905294416606462956118276979102018258001266532020336617128508130605462450947403474965615713072593730238510463066438758709911185300324642567141890968073107615141649387537641500679216158536108845231387174397034385899530 _ _ midreplayChain494 rw495 (by decide +kernel)
private theorem smallPrime1429 : IsPrimeNat 1429 :=
  primeNatOfCompact 1429 6 11 [2,2,3,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime845969 : IsPrimeNat 845969 :=
  primeNatOfCompact 845969 3 20 [2,2,2,2,37,1429]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime1429 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96440467 : IsPrimeNat 96440467 :=
  primeNatOfCompact 96440467 2 27 [2,3,19,845969]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime845969 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw496 : intervalExcluded (runQ 96440467 1146 1) 460897486788055510895644335110005247074021698737691316191718795546106349605779627773254799426672962454981801229864525185740028361571608450828166228022734411681738528553005380644719241702263410058538358752470402737485757317854634596817581480518069624630688228734447043694861250927020728164648847416158569135695926073116663531107598620631677908169460285435 :=
  replay_one_prime 96440467 1146 1 3 2 1174 6 460897486788055510895644335110005247074021698737691316191718795546106349605779627773254799426672962454981801229864525185740028361571608450828166228022734411681738528553005380644719241702263410058538358752470402737485757317854634596817581480518069624630688228734447043694861250927020728164648847416158569135695926073116663531107598620631677908169460285435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96440467.2 (lucasChecks_of_half (96440467) (runP 96440467 1146) 3 1174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96440467 1146) (runQ 96440467 1146 1) 2 1174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain496 : intervalExcluded (runQ 116063459 497 3) 460897486788055510895644335110005247074021698737691316191718795546106349605779627773254799426672962454981801229864525185740028361571608450828166228022734411681738528553005380644719241702263410058538358752470402737485757317854634596817581480518069624630688228734447043694861250927020728164648847416158569135695926073116663531107598620631677908169460285435 :=
  intervalExcluded_join _ 186856587726707443911038088390836651167130368225068849095326881614577032113375013876411545914403373890822318420628568326425139408266121081983170788559819625439568908478687357333385121271051797758418510331026034915774472655067367693565768082721574111707661495247066449470894250759587973322139715628244389258392815162497154592221996259766764250046461378555 _ _ midreplayChain495 rw496 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1213 : IsPrimeNat 1213 :=
  primeNatOfCompact 1213 2 11 [2,2,3,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14557 : IsPrimeNat 14557 :=
  primeNatOfCompact 14557 2 14 [2,2,3,1213]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1213 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime118843349 : IsPrimeNat 118843349 :=
  primeNatOfCompact 118843349 2 27 [2,2,13,157,14557]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime157 (PrimeFactors.cons smallPrime14557 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw497 : intervalExcluded (runQ 118843349 1147 1) 1135925666464799887639373672824527217808872484548551772243943773705400296274294912332745402284065977944741785462515833511428185304083043306149089843518061886237081968414177908342941015593328566762684477649969170819166092164508126462246727304320200963072563248323542820170015252010268633964733755093207523997869883815174871804446834531061511721965699727355 :=
  replay_one_prime 118843349 1147 1 3 2 1175 6 1135925666464799887639373672824527217808872484548551772243943773705400296274294912332745402284065977944741785462515833511428185304083043306149089843518061886237081968414177908342941015593328566762684477649969170819166092164508126462246727304320200963072563248323542820170015252010268633964733755093207523997869883815174871804446834531061511721965699727355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime118843349.2 (lucasChecks_of_half (118843349) (runP 118843349 1147) 3 1175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 118843349 1147) (runQ 118843349 1147 1) 2 1175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain497 : intervalExcluded (runQ 116063459 497 3) 1135925666464799887639373672824527217808872484548551772243943773705400296274294912332745402284065977944741785462515833511428185304083043306149089843518061886237081968414177908342941015593328566762684477649969170819166092164508126462246727304320200963072563248323542820170015252010268633964733755093207523997869883815174871804446834531061511721965699727355 :=
  intervalExcluded_join _ 460897486788055510895644335110005247074021698737691316191718795546106349605779627773254799426672962454981801229864525185740028361571608450828166228022734411681738528553005380644719241702263410058538358752470402737485757317854634596817581480518069624630688228734447043694861250927020728164648847416158569135695926073116663531107598620631677908169460285435 _ _ midreplayChain496 rw497 (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime33961 : IsPrimeNat 33961 :=
  primeNatOfCompact 33961 13 16 [2,2,2,3,5,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime283 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1222597 : IsPrimeNat 1222597 :=
  primeNatOfCompact 1222597 2 21 [2,2,3,3,33961]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime33961 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70910627 : IsPrimeNat 70910627 :=
  primeNatOfCompact 70910627 2 27 [2,29,1222597]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime1222597 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw498 : intervalExcluded (runQ 70910627 1147 3) 2711105060979452319608985001837337518766581175439127623768975071417620460857124321409858926386544378025893947510566460112899857286408657531426009083039141018413210588020152517585026266459041159674937013541306394300859738058208319054799011490238810387528857216427959136008663913354079554687499305046470508595529401506556408951348095205995003448529120133130 :=
  replay_one_prime 70910627 1147 3 3 3 1177 24 2711105060979452319608985001837337518766581175439127623768975071417620460857124321409858926386544378025893947510566460112899857286408657531426009083039141018413210588020152517585026266459041159674937013541306394300859738058208319054799011490238810387528857216427959136008663913354079554687499305046470508595529401506556408951348095205995003448529120133130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70910627.2 (lucasChecks_of_half (70910627) (runP 70910627 1147) 3 1177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70910627 1147) (runQ 70910627 1147 3) 3 1177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain498 : intervalExcluded (runQ 116063459 497 3) 2711105060979452319608985001837337518766581175439127623768975071417620460857124321409858926386544378025893947510566460112899857286408657531426009083039141018413210588020152517585026266459041159674937013541306394300859738058208319054799011490238810387528857216427959136008663913354079554687499305046470508595529401506556408951348095205995003448529120133130 :=
  intervalExcluded_join _ 1135925666464799887639373672824527217808872484548551772243943773705400296274294912332745402284065977944741785462515833511428185304083043306149089843518061886237081968414177908342941015593328566762684477649969170819166092164508126462246727304320200963072563248323542820170015252010268633964733755093207523997869883815174871804446834531061511721965699727355 _ _ midreplayChain497 rw498 (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime294551 : IsPrimeNat 294551 :=
  primeNatOfCompact 294551 11 19 [2,5,5,43,137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime137 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14727551 : IsPrimeNat 14727551 :=
  primeNatOfCompact 14727551 11 24 [2,5,5,294551]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime294551 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88365307 : IsPrimeNat 88365307 :=
  primeNatOfCompact 88365307 2 27 [2,3,14727551]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime14727551 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw499 : intervalExcluded (runQ 88365307 1150 1) 6756889373512464497433087981178107307059270732667456805494780895426716710123611621669876275578197739906662301017676546331473011777760418060393724636154809041763965969897609265342520371134695368024649659556407439845610760639675685937208381294710029378495734899899335326335792838592574835148028380928517689132549748619572059059735080236788111327666991267835 :=
  replay_one_prime 88365307 1150 1 3 2 1178 6 6756889373512464497433087981178107307059270732667456805494780895426716710123611621669876275578197739906662301017676546331473011777760418060393724636154809041763965969897609265342520371134695368024649659556407439845610760639675685937208381294710029378495734899899335326335792838592574835148028380928517689132549748619572059059735080236788111327666991267835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88365307.2 (lucasChecks_of_half (88365307) (runP 88365307 1150) 3 1178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88365307 1150) (runQ 88365307 1150 1) 2 1178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain499 : intervalExcluded (runQ 116063459 497 3) 6756889373512464497433087981178107307059270732667456805494780895426716710123611621669876275578197739906662301017676546331473011777760418060393724636154809041763965969897609265342520371134695368024649659556407439845610760639675685937208381294710029378495734899899335326335792838592574835148028380928517689132549748619572059059735080236788111327666991267835 :=
  intervalExcluded_join _ 2711105060979452319608985001837337518766581175439127623768975071417620460857124321409858926386544378025893947510566460112899857286408657531426009083039141018413210588020152517585026266459041159674937013541306394300859738058208319054799011490238810387528857216427959136008663913354079554687499305046470508595529401506556408951348095205995003448529120133130 _ _ midreplayChain498 rw499 (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2287 : IsPrimeNat 2287 :=
  primeNatOfCompact 2287 19 12 [2,3,3,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime127 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime338477 : IsPrimeNat 338477 :=
  primeNatOfCompact 338477 2 19 [2,2,37,2287]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime2287 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106281779 : IsPrimeNat 106281779 :=
  primeNatOfCompact 106281779 2 27 [2,157,338477]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime157 (PrimeFactors.cons smallPrime338477 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw500 : intervalExcluded (runQ 106281779 1149 3) 16253759478775990796060483875264027780657369343163844260590692878624060369777581445083405895445938062797866210194735673598347265001372764251073659366490082456545069240265941939577850601207907812434114706790965679678496380538301301537984563505496681214241490703442885778703029103063687871760897852537818531745187148827331356537056145717313735309141171240970 :=
  replay_one_prime 106281779 1149 3 3 3 1179 24 16253759478775990796060483875264027780657369343163844260590692878624060369777581445083405895445938062797866210194735673598347265001372764251073659366490082456545069240265941939577850601207907812434114706790965679678496380538301301537984563505496681214241490703442885778703029103063687871760897852537818531745187148827331356537056145717313735309141171240970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106281779.2 (lucasChecks_of_half (106281779) (runP 106281779 1149) 3 1179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106281779 1149) (runQ 106281779 1149 3) 3 1179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain500 : intervalExcluded (runQ 116063459 497 3) 16253759478775990796060483875264027780657369343163844260590692878624060369777581445083405895445938062797866210194735673598347265001372764251073659366490082456545069240265941939577850601207907812434114706790965679678496380538301301537984563505496681214241490703442885778703029103063687871760897852537818531745187148827331356537056145717313735309141171240970 :=
  intervalExcluded_join _ 6756889373512464497433087981178107307059270732667456805494780895426716710123611621669876275578197739906662301017676546331473011777760418060393724636154809041763965969897609265342520371134695368024649659556407439845610760639675685937208381294710029378495734899899335326335792838592574835148028380928517689132549748619572059059735080236788111327666991267835 _ _ midreplayChain499 rw500 (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime853 : IsPrimeNat 853 :=
  primeNatOfCompact 853 2 10 [2,2,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13649 : IsPrimeNat 13649 :=
  primeNatOfCompact 13649 3 14 [2,2,2,2,853]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime853 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1579 : IsPrimeNat 1579 :=
  primeNatOfCompact 1579 3 11 [2,3,263]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime263 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129310627 : IsPrimeNat 129310627 :=
  primeNatOfCompact 129310627 2 27 [2,3,1579,13649]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1579 (PrimeFactors.cons smallPrime13649 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw501 : intervalExcluded (runQ 129310627 1152 1) 39551160115746962842705338980706772378400307016597734312808856662049515443315846401240635681034482787563378176091596322494180888730939816241305488796254630847636510811833561780188266825200987962086215529475864907656608295663517992426394146511550089770941611586627104138583753667059206820949003787274182822103298712137750958244070772223509805355009793064955 :=
  replay_one_prime 129310627 1152 1 3 2 1180 6 39551160115746962842705338980706772378400307016597734312808856662049515443315846401240635681034482787563378176091596322494180888730939816241305488796254630847636510811833561780188266825200987962086215529475864907656608295663517992426394146511550089770941611586627104138583753667059206820949003787274182822103298712137750958244070772223509805355009793064955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129310627.2 (lucasChecks_of_half (129310627) (runP 129310627 1152) 3 1180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129310627 1152) (runQ 129310627 1152 1) 2 1180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain501 : intervalExcluded (runQ 116063459 497 3) 39551160115746962842705338980706772378400307016597734312808856662049515443315846401240635681034482787563378176091596322494180888730939816241305488796254630847636510811833561780188266825200987962086215529475864907656608295663517992426394146511550089770941611586627104138583753667059206820949003787274182822103298712137750958244070772223509805355009793064955 :=
  intervalExcluded_join _ 16253759478775990796060483875264027780657369343163844260590692878624060369777581445083405895445938062797866210194735673598347265001372764251073659366490082456545069240265941939577850601207907812434114706790965679678496380538301301537984563505496681214241490703442885778703029103063687871760897852537818531745187148827331356537056145717313735309141171240970 _ _ midreplayChain500 rw501 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime683 : IsPrimeNat 683 :=
  primeNatOfCompact 683 5 10 [2,11,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1367 : IsPrimeNat 1367 :=
  primeNatOfCompact 1367 5 11 [2,683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime683 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime653 : IsPrimeNat 653 :=
  primeNatOfCompact 653 2 10 [2,2,163]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime163 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80338591 : IsPrimeNat 80338591 :=
  primeNatOfCompact 80338591 3 27 [2,3,3,5,653,1367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime653 (PrimeFactors.cons smallPrime1367 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw502 : intervalExcluded (runQ 80338591 1152 3) 98289971979317922797243928355164754619537944075729385752136730310650221901676664760061625022006451784247991493146150640502705111770016641946230729217866467216936561873726727191007343007274743619701665390901242948500343202651656638079256299372378712172541296799648059518080830436391582559494735018902091584605267592902832646360255602030874533982601184542730 :=
  replay_one_prime 80338591 1152 3 3 3 1182 24 98289971979317922797243928355164754619537944075729385752136730310650221901676664760061625022006451784247991493146150640502705111770016641946230729217866467216936561873726727191007343007274743619701665390901242948500343202651656638079256299372378712172541296799648059518080830436391582559494735018902091584605267592902832646360255602030874533982601184542730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80338591.2 (lucasChecks_of_half (80338591) (runP 80338591 1152) 3 1182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80338591 1152) (runQ 80338591 1152 3) 3 1182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain502 : intervalExcluded (runQ 116063459 497 3) 98289971979317922797243928355164754619537944075729385752136730310650221901676664760061625022006451784247991493146150640502705111770016641946230729217866467216936561873726727191007343007274743619701665390901242948500343202651656638079256299372378712172541296799648059518080830436391582559494735018902091584605267592902832646360255602030874533982601184542730 :=
  intervalExcluded_join _ 39551160115746962842705338980706772378400307016597734312808856662049515443315846401240635681034482787563378176091596322494180888730939816241305488796254630847636510811833561780188266825200987962086215529475864907656608295663517992426394146511550089770941611586627104138583753667059206820949003787274182822103298712137750958244070772223509805355009793064955 _ _ midreplayChain501 rw502 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4027 : IsPrimeNat 4027 :=
  primeNatOfCompact 4027 3 12 [2,3,11,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime314107 : IsPrimeNat 314107 :=
  primeNatOfCompact 314107 2 19 [2,3,13,4027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime4027 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99257813 : IsPrimeNat 99257813 :=
  primeNatOfCompact 99257813 2 27 [2,2,79,314107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime314107 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw503 : intervalExcluded (runQ 99257813 1153 3) 242873257722390930370120002628931861606011571685971072347794895422200064074440309196308574665205101144838437240013119023828728337498784633979625701316086712598415366565871116674849877161598070392528816422947907414752038557525093730426004133982772577577391860719015237831555626519266789144071241752067453406386560340629063060932233207290950988187163342929930 :=
  replay_one_prime 99257813 1153 3 3 3 1183 24 242873257722390930370120002628931861606011571685971072347794895422200064074440309196308574665205101144838437240013119023828728337498784633979625701316086712598415366565871116674849877161598070392528816422947907414752038557525093730426004133982772577577391860719015237831555626519266789144071241752067453406386560340629063060932233207290950988187163342929930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99257813.2 (lucasChecks_of_half (99257813) (runP 99257813 1153) 3 1183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99257813 1153) (runQ 99257813 1153 3) 3 1183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain503 : intervalExcluded (runQ 116063459 497 3) 242873257722390930370120002628931861606011571685971072347794895422200064074440309196308574665205101144838437240013119023828728337498784633979625701316086712598415366565871116674849877161598070392528816422947907414752038557525093730426004133982772577577391860719015237831555626519266789144071241752067453406386560340629063060932233207290950988187163342929930 :=
  intervalExcluded_join _ 98289971979317922797243928355164754619537944075729385752136730310650221901676664760061625022006451784247991493146150640502705111770016641946230729217866467216936561873726727191007343007274743619701665390901242948500343202651656638079256299372378712172541296799648059518080830436391582559494735018902091584605267592902832646360255602030874533982601184542730 _ _ midreplayChain502 rw503 (by decide +kernel)
private theorem smallPrime443 : IsPrimeNat 443 :=
  primeNatOfCompact 443 2 9 [2,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime120213367 : IsPrimeNat 120213367 :=
  primeNatOfCompact 120213367 5 27 [2,3,7,7,13,71,443]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime443 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw504 : intervalExcluded (runQ 120213367 1154 3) 588298516411345170985274110564429838832670602430711409519551259992310252695255500118853469630147965363624991649577533247205530607027202166111667500772823092231879621998574444180702388700264978487666268986351009283906104703594762949796210023325583680668986302477324634667037862534318605111475749700167336652830497526591414392940330302817656619574242112962570 :=
  replay_one_prime 120213367 1154 3 3 3 1184 24 588298516411345170985274110564429838832670602430711409519551259992310252695255500118853469630147965363624991649577533247205530607027202166111667500772823092231879621998574444180702388700264978487666268986351009283906104703594762949796210023325583680668986302477324634667037862534318605111475749700167336652830497526591414392940330302817656619574242112962570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120213367.2 (lucasChecks_of_half (120213367) (runP 120213367 1154) 3 1184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120213367 1154) (runQ 120213367 1154 3) 3 1184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain504 : intervalExcluded (runQ 116063459 497 3) 588298516411345170985274110564429838832670602430711409519551259992310252695255500118853469630147965363624991649577533247205530607027202166111667500772823092231879621998574444180702388700264978487666268986351009283906104703594762949796210023325583680668986302477324634667037862534318605111475749700167336652830497526591414392940330302817656619574242112962570 :=
  intervalExcluded_join _ 242873257722390930370120002628931861606011571685971072347794895422200064074440309196308574665205101144838437240013119023828728337498784633979625701316086712598415366565871116674849877161598070392528816422947907414752038557525093730426004133982772577577391860719015237831555626519266789144071241752067453406386560340629063060932233207290950988187163342929930 _ _ midreplayChain503 rw504 (by decide +kernel)
private theorem smallPrime281 : IsPrimeNat 281 :=
  primeNatOfCompact 281 3 9 [2,2,2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74667883 : IsPrimeNat 74667883 :=
  primeNatOfCompact 74667883 3 27 [2,3,67,281,661]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime281 (PrimeFactors.cons smallPrime661 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw505 : intervalExcluded (runQ 74667883 1158 1) 1461634621463548262473787694859388179940645206945609472290080343348453183178864704387858530390815575457900728539335638171783430250927955762409435013416022670106834175453176775753222744931249034317941761525384635741634782061923727312225379524228847301977698735016031485894114489823168669460422757677168455771317318086509202215310535608977439415852815100149755 :=
  replay_one_prime 74667883 1158 1 3 2 1186 6 1461634621463548262473787694859388179940645206945609472290080343348453183178864704387858530390815575457900728539335638171783430250927955762409435013416022670106834175453176775753222744931249034317941761525384635741634782061923727312225379524228847301977698735016031485894114489823168669460422757677168455771317318086509202215310535608977439415852815100149755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74667883.2 (lucasChecks_of_half (74667883) (runP 74667883 1158) 3 1186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74667883 1158) (runQ 74667883 1158 1) 2 1186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain505 : intervalExcluded (runQ 116063459 497 3) 1461634621463548262473787694859388179940645206945609472290080343348453183178864704387858530390815575457900728539335638171783430250927955762409435013416022670106834175453176775753222744931249034317941761525384635741634782061923727312225379524228847301977698735016031485894114489823168669460422757677168455771317318086509202215310535608977439415852815100149755 :=
  intervalExcluded_join _ 588298516411345170985274110564429838832670602430711409519551259992310252695255500118853469630147965363624991649577533247205530607027202166111667500772823092231879621998574444180702388700264978487666268986351009283906104703594762949796210023325583680668986302477324634667037862534318605111475749700167336652830497526591414392940330302817656619574242112962570 _ _ midreplayChain504 rw505 (by decide +kernel)
private theorem smallPrime3413 : IsPrimeNat 3413 :=
  primeNatOfCompact 3413 2 12 [2,2,853]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime853 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3307 : IsPrimeNat 3307 :=
  primeNatOfCompact 3307 2 12 [2,3,19,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90294329 : IsPrimeNat 90294329 :=
  primeNatOfCompact 90294329 3 27 [2,2,2,3307,3413]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3307 (PrimeFactors.cons smallPrime3413 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw506 : intervalExcluded (runQ 90294329 1157 3) 3535049129174322200059871524569277129720466797973097664935187675234831376243777407335495014598573797752375382922546807829223484689550965115977464040476566473595747992127026499064416151750419459076843628150342019237382959132312333184439262618724117558697537473840563211405954362138815256426961106177056722870722735843492773629507571265766950114082701453557770 :=
  replay_one_prime 90294329 1157 3 3 3 1187 24 3535049129174322200059871524569277129720466797973097664935187675234831376243777407335495014598573797752375382922546807829223484689550965115977464040476566473595747992127026499064416151750419459076843628150342019237382959132312333184439262618724117558697537473840563211405954362138815256426961106177056722870722735843492773629507571265766950114082701453557770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90294329.2 (lucasChecks_of_half (90294329) (runP 90294329 1157) 3 1187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90294329 1157) (runQ 90294329 1157 3) 3 1187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain506 : intervalExcluded (runQ 116063459 497 3) 3535049129174322200059871524569277129720466797973097664935187675234831376243777407335495014598573797752375382922546807829223484689550965115977464040476566473595747992127026499064416151750419459076843628150342019237382959132312333184439262618724117558697537473840563211405954362138815256426961106177056722870722735843492773629507571265766950114082701453557770 :=
  intervalExcluded_join _ 1461634621463548262473787694859388179940645206945609472290080343348453183178864704387858530390815575457900728539335638171783430250927955762409435013416022670106834175453176775753222744931249034317941761525384635741634782061923727312225379524228847301977698735016031485894114489823168669460422757677168455771317318086509202215310535608977439415852815100149755 _ _ midreplayChain505 rw506 (by decide +kernel)
private theorem smallPrime227 : IsPrimeNat 227 :=
  primeNatOfCompact 227 2 8 [2,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime339139 : IsPrimeNat 339139 :=
  primeNatOfCompact 339139 2 19 [2,3,3,83,227]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime227 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime18313507 : IsPrimeNat 18313507 :=
  primeNatOfCompact 18313507 3 25 [2,3,3,3,339139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime339139 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109881043 : IsPrimeNat 109881043 :=
  primeNatOfCompact 109881043 2 27 [2,3,18313507]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime18313507 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw507 : intervalExcluded (runQ 109881043 1160 1) 8603749308994062122342884802115807223501958582762252042737765937782173264741613701517401898526573362309432806196584759173428098187260270766289646235979212851286214214850048007020165595125744073049358282712610708487123352782982731331215663537326189479835419988716817450998849810871571594723450232786352183406711364526480300426689864588933435087919557472419835 :=
  replay_one_prime 109881043 1160 1 3 2 1188 6 8603749308994062122342884802115807223501958582762252042737765937782173264741613701517401898526573362309432806196584759173428098187260270766289646235979212851286214214850048007020165595125744073049358282712610708487123352782982731331215663537326189479835419988716817450998849810871571594723450232786352183406711364526480300426689864588933435087919557472419835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109881043.2 (lucasChecks_of_half (109881043) (runP 109881043 1160) 3 1188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109881043 1160) (runQ 109881043 1160 1) 2 1188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain507 : intervalExcluded (runQ 116063459 497 3) 8603749308994062122342884802115807223501958582762252042737765937782173264741613701517401898526573362309432806196584759173428098187260270766289646235979212851286214214850048007020165595125744073049358282712610708487123352782982731331215663537326189479835419988716817450998849810871571594723450232786352183406711364526480300426689864588933435087919557472419835 :=
  intervalExcluded_join _ 3535049129174322200059871524569277129720466797973097664935187675234831376243777407335495014598573797752375382922546807829223484689550965115977464040476566473595747992127026499064416151750419459076843628150342019237382959132312333184439262618724117558697537473840563211405954362138815256426961106177056722870722735843492773629507571265766950114082701453557770 _ _ midreplayChain506 rw507 (by decide +kernel)
private theorem smallPrime613 : IsPrimeNat 613 :=
  primeNatOfCompact 613 2 10 [2,2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime818969 : IsPrimeNat 818969 :=
  primeNatOfCompact 818969 3 20 [2,2,2,167,613]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime167 (PrimeFactors.cons smallPrime613 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime63879583 : IsPrimeNat 63879583 :=
  primeNatOfCompact 63879583 3 26 [2,3,13,818969]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime818969 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw508 : intervalExcluded (runQ 63879583 1162 1) 20007233389478432156904752503166366309271123826158936209987983694589763695105911435515518378226017414240761607126632405196736677961283713297758670120081467141093823716008719510186274835690424378338474472517618199146216718941731427636306345211255481764980098978823672209115432564581858220096400111223738768739581089244395106405084655786077103333424662482780155 :=
  replay_one_prime 63879583 1162 1 3 2 1189 6 20007233389478432156904752503166366309271123826158936209987983694589763695105911435515518378226017414240761607126632405196736677961283713297758670120081467141093823716008719510186274835690424378338474472517618199146216718941731427636306345211255481764980098978823672209115432564581858220096400111223738768739581089244395106405084655786077103333424662482780155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime63879583.2 (lucasChecks_of_half (63879583) (runP 63879583 1162) 3 1189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 63879583 1162) (runQ 63879583 1162 1) 2 1189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain508 : intervalExcluded (runQ 116063459 497 3) 20007233389478432156904752503166366309271123826158936209987983694589763695105911435515518378226017414240761607126632405196736677961283713297758670120081467141093823716008719510186274835690424378338474472517618199146216718941731427636306345211255481764980098978823672209115432564581858220096400111223738768739581089244395106405084655786077103333424662482780155 :=
  intervalExcluded_join _ 8603749308994062122342884802115807223501958582762252042737765937782173264741613701517401898526573362309432806196584759173428098187260270766289646235979212851286214214850048007020165595125744073049358282712610708487123352782982731331215663537326189479835419988716817450998849810871571594723450232786352183406711364526480300426689864588933435087919557472419835 _ _ midreplayChain507 rw508 (by decide +kernel)
private theorem smallPrime821 : IsPrimeNat 821 :=
  primeNatOfCompact 821 2 10 [2,2,5,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6569 : IsPrimeNat 6569 :=
  primeNatOfCompact 6569 3 13 [2,2,2,821]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime821 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77185751 : IsPrimeNat 77185751 :=
  primeNatOfCompact 77185751 11 27 [2,5,5,5,47,6569]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime6569 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw509 : intervalExcluded (runQ 77185751 1163 1) 48349512068642285417963456568776469987983169994584057842989245012531329383264283321628864051215775840529556351613506127491358960113651096781774219471024042923609872186602837965992350735450699768993898546757928004394402394902091501831202001465664170440711688419595294979881246506794094998825021602952160971150356125484621865130252004789225269823536135971799035 :=
  replay_one_prime 77185751 1163 1 3 2 1191 6 48349512068642285417963456568776469987983169994584057842989245012531329383264283321628864051215775840529556351613506127491358960113651096781774219471024042923609872186602837965992350735450699768993898546757928004394402394902091501831202001465664170440711688419595294979881246506794094998825021602952160971150356125484621865130252004789225269823536135971799035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77185751.2 (lucasChecks_of_half (77185751) (runP 77185751 1163) 3 1191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77185751 1163) (runQ 77185751 1163 1) 2 1191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain509 : intervalExcluded (runQ 116063459 497 3) 48349512068642285417963456568776469987983169994584057842989245012531329383264283321628864051215775840529556351613506127491358960113651096781774219471024042923609872186602837965992350735450699768993898546757928004394402394902091501831202001465664170440711688419595294979881246506794094998825021602952160971150356125484621865130252004789225269823536135971799035 :=
  intervalExcluded_join _ 20007233389478432156904752503166366309271123826158936209987983694589763695105911435515518378226017414240761607126632405196736677961283713297758670120081467141093823716008719510186274835690424378338474472517618199146216718941731427636306345211255481764980098978823672209115432564581858220096400111223738768739581089244395106405084655786077103333424662482780155 _ _ midreplayChain508 rw509 (by decide +kernel)
private theorem smallPrime587 : IsPrimeNat 587 :=
  primeNatOfCompact 587 2 10 [2,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime293 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8219 : IsPrimeNat 8219 :=
  primeNatOfCompact 8219 2 14 [2,7,587]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime587 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115067 : IsPrimeNat 115067 :=
  primeNatOfCompact 115067 2 17 [2,7,8219]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime8219 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91823467 : IsPrimeNat 91823467 :=
  primeNatOfCompact 91823467 2 27 [2,3,7,19,115067]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime115067 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw510 : intervalExcluded (runQ 91823467 1164 1) 115037290390581977491699178037381003711891408727838365246243807895659008619098576157203895948471061783729045537874553469124128681708367590667221758146742231259826042752392045367975903739255787259623058313174268631522034767609196864570970270197056593711061130392084692469738133468066479211155810608954620536454006328880185018612208506294050789742463377851023355 :=
  replay_one_prime 91823467 1164 1 3 2 1192 6 115037290390581977491699178037381003711891408727838365246243807895659008619098576157203895948471061783729045537874553469124128681708367590667221758146742231259826042752392045367975903739255787259623058313174268631522034767609196864570970270197056593711061130392084692469738133468066479211155810608954620536454006328880185018612208506294050789742463377851023355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91823467.2 (lucasChecks_of_half (91823467) (runP 91823467 1164) 3 1192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91823467 1164) (runQ 91823467 1164 1) 2 1192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain510 : intervalExcluded (runQ 116063459 497 3) 115037290390581977491699178037381003711891408727838365246243807895659008619098576157203895948471061783729045537874553469124128681708367590667221758146742231259826042752392045367975903739255787259623058313174268631522034767609196864570970270197056593711061130392084692469738133468066479211155810608954620536454006328880185018612208506294050789742463377851023355 :=
  intervalExcluded_join _ 48349512068642285417963456568776469987983169994584057842989245012531329383264283321628864051215775840529556351613506127491358960113651096781774219471024042923609872186602837965992350735450699768993898546757928004394402394902091501831202001465664170440711688419595294979881246506794094998825021602952160971150356125484621865130252004789225269823536135971799035 _ _ midreplayChain509 rw510 (by decide +kernel)
private theorem smallPrime1481 : IsPrimeNat 1481 :=
  primeNatOfCompact 1481 3 11 [2,2,2,5,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8887 : IsPrimeNat 8887 :=
  primeNatOfCompact 8887 3 14 [2,3,1481]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1481 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1279 : IsPrimeNat 1279 :=
  primeNatOfCompact 1279 3 11 [2,3,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113664731 : IsPrimeNat 113664731 :=
  primeNatOfCompact 113664731 2 27 [2,5,1279,8887]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1279 (PrimeFactors.cons smallPrime8887 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw511 : intervalExcluded (runQ 113664731 1165 1) 284800456667888294939724761308348762989359538651721786919547509241308810141453733638517363870282813410474734916059343126591177225224271321454413644762433425487798631176606334049459864394020391302765383157755674812925332092567292732205434285572026042448256829827003397699860550486290687535314200496345299932600460909289425139453440005349070296298323371318312955 :=
  replay_one_prime 113664731 1165 1 3 2 1193 6 284800456667888294939724761308348762989359538651721786919547509241308810141453733638517363870282813410474734916059343126591177225224271321454413644762433425487798631176606334049459864394020391302765383157755674812925332092567292732205434285572026042448256829827003397699860550486290687535314200496345299932600460909289425139453440005349070296298323371318312955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113664731.2 (lucasChecks_of_half (113664731) (runP 113664731 1165) 3 1193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113664731 1165) (runQ 113664731 1165 1) 2 1193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain511 : intervalExcluded (runQ 116063459 497 3) 284800456667888294939724761308348762989359538651721786919547509241308810141453733638517363870282813410474734916059343126591177225224271321454413644762433425487798631176606334049459864394020391302765383157755674812925332092567292732205434285572026042448256829827003397699860550486290687535314200496345299932600460909289425139453440005349070296298323371318312955 :=
  intervalExcluded_join _ 115037290390581977491699178037381003711891408727838365246243807895659008619098576157203895948471061783729045537874553469124128681708367590667221758146742231259826042752392045367975903739255787259623058313174268631522034767609196864570970270197056593711061130392084692469738133468066479211155810608954620536454006328880185018612208506294050789742463377851023355 _ _ midreplayChain510 rw511 (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3271 : IsPrimeNat 3271 :=
  primeNatOfCompact 3271 3 12 [2,3,5,109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime109 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67644281 : IsPrimeNat 67644281 :=
  primeNatOfCompact 67644281 6 27 [2,2,2,5,11,47,3271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime3271 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw512 : intervalExcluded (runQ 67644281 1167 1) 677963056799772288187216835681417180133198455115771300710965342731306510934659093390825725352595368560146288898090283401297176847015839848816558067657564768353314896904149431781843779326447711173106727552837553326550998342236518766285107261293509782016298897746461009861154582344784994575740163469532899934285038284302608676798880811620414223706984216883363835 :=
  replay_one_prime 67644281 1167 1 3 2 1195 6 677963056799772288187216835681417180133198455115771300710965342731306510934659093390825725352595368560146288898090283401297176847015839848816558067657564768353314896904149431781843779326447711173106727552837553326550998342236518766285107261293509782016298897746461009861154582344784994575740163469532899934285038284302608676798880811620414223706984216883363835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67644281.2 (lucasChecks_of_half (67644281) (runP 67644281 1167) 3 1195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67644281 1167) (runQ 67644281 1167 1) 2 1195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain512 : intervalExcluded (runQ 116063459 497 3) 677963056799772288187216835681417180133198455115771300710965342731306510934659093390825725352595368560146288898090283401297176847015839848816558067657564768353314896904149431781843779326447711173106727552837553326550998342236518766285107261293509782016298897746461009861154582344784994575740163469532899934285038284302608676798880811620414223706984216883363835 :=
  intervalExcluded_join _ 284800456667888294939724761308348762989359538651721786919547509241308810141453733638517363870282813410474734916059343126591177225224271321454413644762433425487798631176606334049459864394020391302765383157755674812925332092567292732205434285572026042448256829827003397699860550486290687535314200496345299932600460909289425139453440005349070296298323371318312955 _ _ midreplayChain511 rw512 (by decide +kernel)
private theorem smallPrime2441 : IsPrimeNat 2441 :=
  primeNatOfCompact 2441 6 12 [2,2,2,5,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82911007 : IsPrimeNat 82911007 :=
  primeNatOfCompact 82911007 3 27 [2,3,3,3,17,37,2441]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime2441 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw513 : intervalExcluded (runQ 82911007 1166 3) 1661946846565412315766837772248620089315277903374947547262597188606461889875039003954832647285854426358907381389820250250481161552834547145710916423620877162162314058461918217964663474230484066087048219194772940338313097286381398690218790030064981209315295465263326932658956242135844273332261591297085013090221369909603491184135218897941301055285644453960744970 :=
  replay_one_prime 82911007 1166 3 3 3 1196 24 1661946846565412315766837772248620089315277903374947547262597188606461889875039003954832647285854426358907381389820250250481161552834547145710916423620877162162314058461918217964663474230484066087048219194772940338313097286381398690218790030064981209315295465263326932658956242135844273332261591297085013090221369909603491184135218897941301055285644453960744970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82911007.2 (lucasChecks_of_half (82911007) (runP 82911007 1166) 3 1196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82911007 1166) (runQ 82911007 1166 3) 3 1196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain513 : intervalExcluded (runQ 116063459 497 3) 1661946846565412315766837772248620089315277903374947547262597188606461889875039003954832647285854426358907381389820250250481161552834547145710916423620877162162314058461918217964663474230484066087048219194772940338313097286381398690218790030064981209315295465263326932658956242135844273332261591297085013090221369909603491184135218897941301055285644453960744970 :=
  intervalExcluded_join _ 677963056799772288187216835681417180133198455115771300710965342731306510934659093390825725352595368560146288898090283401297176847015839848816558067657564768353314896904149431781843779326447711173106727552837553326550998342236518766285107261293509782016298897746461009861154582344784994575740163469532899934285038284302608676798880811620414223706984216883363835 _ _ midreplayChain512 rw513 (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime32621 : IsPrimeNat 32621 :=
  primeNatOfCompact 32621 3 15 [2,2,5,7,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime233 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103017119 : IsPrimeNat 103017119 :=
  primeNatOfCompact 103017119 7 27 [2,1579,32621]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1579 (PrimeFactors.cons smallPrime32621 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw514 : intervalExcluded (runQ 103017119 1169 1) 4129945643147328359367723106714431615256647703966434109167413654202446936345177624004891544750672065939141190713399443059800193403671513255672116412992217390360664770986182474622064955012673057117574527964085834171858523016364513055708350727502748747769948119558902883850697449903149377291681402199859209203233838429212229785883767092595265808970015614582128635 :=
  replay_one_prime 103017119 1169 1 3 2 1197 6 4129945643147328359367723106714431615256647703966434109167413654202446936345177624004891544750672065939141190713399443059800193403671513255672116412992217390360664770986182474622064955012673057117574527964085834171858523016364513055708350727502748747769948119558902883850697449903149377291681402199859209203233838429212229785883767092595265808970015614582128635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103017119.2 (lucasChecks_of_half (103017119) (runP 103017119 1169) 3 1197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103017119 1169) (runQ 103017119 1169 1) 2 1197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain514 : intervalExcluded (runQ 116063459 497 3) 4129945643147328359367723106714431615256647703966434109167413654202446936345177624004891544750672065939141190713399443059800193403671513255672116412992217390360664770986182474622064955012673057117574527964085834171858523016364513055708350727502748747769948119558902883850697449903149377291681402199859209203233838429212229785883767092595265808970015614582128635 :=
  intervalExcluded_join _ 1661946846565412315766837772248620089315277903374947547262597188606461889875039003954832647285854426358907381389820250250481161552834547145710916423620877162162314058461918217964663474230484066087048219194772940338313097286381398690218790030064981209315295465263326932658956242135844273332261591297085013090221369909603491184135218897941301055285644453960744970 _ _ midreplayChain513 rw514 (by decide +kernel)
private theorem smallPrime599021 : IsPrimeNat 599021 :=
  primeNatOfCompact 599021 2 20 [2,2,5,61,491]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime491 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125794411 : IsPrimeNat 125794411 :=
  primeNatOfCompact 125794411 2 27 [2,3,5,7,599021]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime599021 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw515 : intervalExcluded (runQ 125794411 1168 3) 10086169846037615499425082167561530627564698479967391488263703065191611252811216976511928915247395617595701311189468475573183193113776424818790870928855790156670502548894940724048109103489114362743431904630243186340565701088447586680125313299581398303454946885099160423622405857608358916762637036847931915173177770589214742841175835947697273961385420434775736330 :=
  replay_one_prime 125794411 1168 3 3 3 1198 24 10086169846037615499425082167561530627564698479967391488263703065191611252811216976511928915247395617595701311189468475573183193113776424818790870928855790156670502548894940724048109103489114362743431904630243186340565701088447586680125313299581398303454946885099160423622405857608358916762637036847931915173177770589214742841175835947697273961385420434775736330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125794411.2 (lucasChecks_of_half (125794411) (runP 125794411 1168) 3 1198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125794411 1168) (runQ 125794411 1168 3) 3 1198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain515 : intervalExcluded (runQ 116063459 497 3) 10086169846037615499425082167561530627564698479967391488263703065191611252811216976511928915247395617595701311189468475573183193113776424818790870928855790156670502548894940724048109103489114362743431904630243186340565701088447586680125313299581398303454946885099160423622405857608358916762637036847931915173177770589214742841175835947697273961385420434775736330 :=
  intervalExcluded_join _ 4129945643147328359367723106714431615256647703966434109167413654202446936345177624004891544750672065939141190713399443059800193403671513255672116412992217390360664770986182474622064955012673057117574527964085834171858523016364513055708350727502748747769948119558902883850697449903149377291681402199859209203233838429212229785883767092595265808970015614582128635 _ _ midreplayChain514 rw515 (by decide +kernel)
private theorem smallPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime39847 : IsPrimeNat 39847 :=
  primeNatOfCompact 39847 5 16 [2,3,29,229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime229 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime398471 : IsPrimeNat 398471 :=
  primeNatOfCompact 398471 13 19 [2,5,39847]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime39847 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76506433 : IsPrimeNat 76506433 :=
  primeNatOfCompact 76506433 5 27 [2,2,2,2,2,2,3,398471]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime398471 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw516 : intervalExcluded (runQ 76506433 1172 1) 24537079872411728870419420696585351994222590936025832787805406867844920025111367889372206313844501445841791602411627659103292802434130318313692359757705078845939230363210969890971011356069865273189857988258511424946248366866516585203604942784252415708662591134780943973929627479043451356682397196896922050273232202746213525998087426448588180745466609185681571835 :=
  replay_one_prime 76506433 1172 1 3 2 1200 6 24537079872411728870419420696585351994222590936025832787805406867844920025111367889372206313844501445841791602411627659103292802434130318313692359757705078845939230363210969890971011356069865273189857988258511424946248366866516585203604942784252415708662591134780943973929627479043451356682397196896922050273232202746213525998087426448588180745466609185681571835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76506433.2 (lucasChecks_of_half (76506433) (runP 76506433 1172) 3 1200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76506433 1172) (runQ 76506433 1172 1) 2 1200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain516 : intervalExcluded (runQ 116063459 497 3) 24537079872411728870419420696585351994222590936025832787805406867844920025111367889372206313844501445841791602411627659103292802434130318313692359757705078845939230363210969890971011356069865273189857988258511424946248366866516585203604942784252415708662591134780943973929627479043451356682397196896922050273232202746213525998087426448588180745466609185681571835 :=
  intervalExcluded_join _ 10086169846037615499425082167561530627564698479967391488263703065191611252811216976511928915247395617595701311189468475573183193113776424818790870928855790156670502548894940724048109103489114362743431904630243186340565701088447586680125313299581398303454946885099160423622405857608358916762637036847931915173177770589214742841175835947697273961385420434775736330 _ _ midreplayChain515 rw516 (by decide +kernel)
private theorem smallPrime2791 : IsPrimeNat 2791 :=
  primeNatOfCompact 2791 6 12 [2,3,3,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94559081 : IsPrimeNat 94559081 :=
  primeNatOfCompact 94559081 3 27 [2,2,2,5,7,11,11,2791]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime2791 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw517 : intervalExcluded (runQ 94559081 1173 1) 60653820395962005851404116713204776456777314617439622121045619268500051181134738572165441198376968734693750140398282459698223062421062708124955172211726951763770092509541662254960678443093281633628035171636707485001103631864490610040885876269685444659041896693409643042364124676697331304312427892581242176131061710622102255065237580809278930015028082168834293755 :=
  replay_one_prime 94559081 1173 1 3 2 1201 6 60653820395962005851404116713204776456777314617439622121045619268500051181134738572165441198376968734693750140398282459698223062421062708124955172211726951763770092509541662254960678443093281633628035171636707485001103631864490610040885876269685444659041896693409643042364124676697331304312427892581242176131061710622102255065237580809278930015028082168834293755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94559081.2 (lucasChecks_of_half (94559081) (runP 94559081 1173) 3 1201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94559081 1173) (runQ 94559081 1173 1) 2 1201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain517 : intervalExcluded (runQ 116063459 497 3) 60653820395962005851404116713204776456777314617439622121045619268500051181134738572165441198376968734693750140398282459698223062421062708124955172211726951763770092509541662254960678443093281633628035171636707485001103631864490610040885876269685444659041896693409643042364124676697331304312427892581242176131061710622102255065237580809278930015028082168834293755 :=
  intervalExcluded_join _ 24537079872411728870419420696585351994222590936025832787805406867844920025111367889372206313844501445841791602411627659103292802434130318313692359757705078845939230363210969890971011356069865273189857988258511424946248366866516585203604942784252415708662591134780943973929627479043451356682397196896922050273232202746213525998087426448588180745466609185681571835 _ _ midreplayChain516 rw517 (by decide +kernel)
private theorem smallPrime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2,2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1109 : IsPrimeNat 1109 :=
  primeNatOfCompact 1109 2 11 [2,2,277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime277 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime353 : IsPrimeNat 353 :=
  primeNatOfCompact 353 3 9 [2,2,2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117443101 : IsPrimeNat 117443101 :=
  primeNatOfCompact 117443101 2 27 [2,2,3,5,5,353,1109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime353 (PrimeFactors.cons smallPrime1109 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw518 : intervalExcluded (runQ 117443101 1172 3) 150665016611124337077029009428818298162092338759610785603210227674653429200970690413952345822196545568848756087372711821107204725063818506392900136382125832640327355029549090137989702108478127601930106133203265215076288631623401437849916796382870322424596491934934831741825349871620622598961726469055594472133672063031668591913545750132233351864468195751409745930 :=
  replay_one_prime 117443101 1172 3 3 3 1202 24 150665016611124337077029009428818298162092338759610785603210227674653429200970690413952345822196545568848756087372711821107204725063818506392900136382125832640327355029549090137989702108478127601930106133203265215076288631623401437849916796382870322424596491934934831741825349871620622598961726469055594472133672063031668591913545750132233351864468195751409745930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117443101.2 (lucasChecks_of_half (117443101) (runP 117443101 1172) 3 1202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117443101 1172) (runQ 117443101 1172 3) 3 1202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain518 : intervalExcluded (runQ 116063459 497 3) 150665016611124337077029009428818298162092338759610785603210227674653429200970690413952345822196545568848756087372711821107204725063818506392900136382125832640327355029549090137989702108478127601930106133203265215076288631623401437849916796382870322424596491934934831741825349871620622598961726469055594472133672063031668591913545750132233351864468195751409745930 :=
  intervalExcluded_join _ 60653820395962005851404116713204776456777314617439622121045619268500051181134738572165441198376968734693750140398282459698223062421062708124955172211726951763770092509541662254960678443093281633628035171636707485001103631864490610040885876269685444659041896693409643042364124676697331304312427892581242176131061710622102255065237580809278930015028082168834293755 _ _ midreplayChain517 rw518 (by decide +kernel)
private theorem smallPrime4789 : IsPrimeNat 4789 :=
  primeNatOfCompact 4789 2 13 [2,2,3,3,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime311 : IsPrimeNat 311 :=
  primeNatOfCompact 311 17 9 [2,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71490193 : IsPrimeNat 71490193 :=
  primeNatOfCompact 71490193 5 27 [2,2,2,2,3,311,4789]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime311 (PrimeFactors.cons smallPrime4789 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw519 : intervalExcluded (runQ 71490193 1176 1) 366852408499584315459581052808373644614153251343251083523590563094375883746095241304525945568537899102316528937572928392765635147366359896746941809027488043788717813036697154545988373918962111824367119188148314934429069068891935069336020233571765147587737185364389673724491332517341602973509203401773016076698088467021733451944107810684703832737786484593252106235 :=
  replay_one_prime 71490193 1176 1 3 2 1204 6 366852408499584315459581052808373644614153251343251083523590563094375883746095241304525945568537899102316528937572928392765635147366359896746941809027488043788717813036697154545988373918962111824367119188148314934429069068891935069336020233571765147587737185364389673724491332517341602973509203401773016076698088467021733451944107810684703832737786484593252106235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71490193.2 (lucasChecks_of_half (71490193) (runP 71490193 1176) 3 1204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71490193 1176) (runQ 71490193 1176 1) 2 1204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain519 : intervalExcluded (runQ 116063459 497 3) 366852408499584315459581052808373644614153251343251083523590563094375883746095241304525945568537899102316528937572928392765635147366359896746941809027488043788717813036697154545988373918962111824367119188148314934429069068891935069336020233571765147587737185364389673724491332517341602973509203401773016076698088467021733451944107810684703832737786484593252106235 :=
  intervalExcluded_join _ 150665016611124337077029009428818298162092338759610785603210227674653429200970690413952345822196545568848756087372711821107204725063818506392900136382125832640327355029549090137989702108478127601930106133203265215076288631623401437849916796382870322424596491934934831741825349871620622598961726469055594472133672063031668591913545750132233351864468195751409745930 _ _ midreplayChain518 rw519 (by decide +kernel)
private theorem smallPrime65827 : IsPrimeNat 65827 :=
  primeNatOfCompact 65827 2 17 [2,3,3,3,23,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime53 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87549911 : IsPrimeNat 87549911 :=
  primeNatOfCompact 87549911 7 27 [2,5,7,19,65827]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime65827 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw520 : intervalExcluded (runQ 87549911 1175 3) 898525919891536741423603242214198880137720330268579994269813209186678044707949941434198406254584806241460055991552140215819655180127900713715067041504156375330147656349940910481372670056712648757162787803602019295408415887038989639827868433462118385502421437582153918759129792310524698035940848991864514891335845719646587016024125597194867542672659816798706728970 :=
  replay_one_prime 87549911 1175 3 3 3 1205 24 898525919891536741423603242214198880137720330268579994269813209186678044707949941434198406254584806241460055991552140215819655180127900713715067041504156375330147656349940910481372670056712648757162787803602019295408415887038989639827868433462118385502421437582153918759129792310524698035940848991864514891335845719646587016024125597194867542672659816798706728970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87549911.2 (lucasChecks_of_half (87549911) (runP 87549911 1175) 3 1205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87549911 1175) (runQ 87549911 1175 3) 3 1205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain520 : intervalExcluded (runQ 116063459 497 3) 898525919891536741423603242214198880137720330268579994269813209186678044707949941434198406254584806241460055991552140215819655180127900713715067041504156375330147656349940910481372670056712648757162787803602019295408415887038989639827868433462118385502421437582153918759129792310524698035940848991864514891335845719646587016024125597194867542672659816798706728970 :=
  intervalExcluded_join _ 366852408499584315459581052808373644614153251343251083523590563094375883746095241304525945568537899102316528937572928392765635147366359896746941809027488043788717813036697154545988373918962111824367119188148314934429069068891935069336020233571765147587737185364389673724491332517341602973509203401773016076698088467021733451944107810684703832737786484593252106235 _ _ midreplayChain519 rw520 (by decide +kernel)
private theorem smallPrime108232741 : IsPrimeNat 108232741 :=
  primeNatOfCompact 108232741 6 27 [2,2,3,3,3,5,7,11,19,137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime137 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw521 : intervalExcluded (runQ 108232741 1176 3) 2221588167449021032733769906432678244902748760907219630585031141568620108894501712336698198282925893470460060250184856954897254934276093663218869494927427336724686351342610957752649080882027062811245391378758025727220706504708525005563351600459792415538189052566299726134317513961351970229351680329100120897315263605247243804492320626406174765280947863731851755530 :=
  replay_one_prime 108232741 1176 3 3 3 1206 24 2221588167449021032733769906432678244902748760907219630585031141568620108894501712336698198282925893470460060250184856954897254934276093663218869494927427336724686351342610957752649080882027062811245391378758025727220706504708525005563351600459792415538189052566299726134317513961351970229351680329100120897315263605247243804492320626406174765280947863731851755530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108232741.2 (lucasChecks_of_half (108232741) (runP 108232741 1176) 3 1206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108232741 1176) (runQ 108232741 1176 3) 3 1206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain521 : intervalExcluded (runQ 116063459 497 3) 2221588167449021032733769906432678244902748760907219630585031141568620108894501712336698198282925893470460060250184856954897254934276093663218869494927427336724686351342610957752649080882027062811245391378758025727220706504708525005563351600459792415538189052566299726134317513961351970229351680329100120897315263605247243804492320626406174765280947863731851755530 :=
  intervalExcluded_join _ 898525919891536741423603242214198880137720330268579994269813209186678044707949941434198406254584806241460055991552140215819655180127900713715067041504156375330147656349940910481372670056712648757162787803602019295408415887038989639827868433462118385502421437582153918759129792310524698035940848991864514891335845719646587016024125597194867542672659816798706728970 _ _ midreplayChain520 rw521 (by decide +kernel)
private theorem smallPrime619 : IsPrimeNat 619 :=
  primeNatOfCompact 619 2 10 [2,3,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2477 : IsPrimeNat 2477 :=
  primeNatOfCompact 2477 2 12 [2,2,619]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime619 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime44587 : IsPrimeNat 44587 :=
  primeNatOfCompact 44587 3 16 [2,3,3,2477]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2477 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67148023 : IsPrimeNat 67148023 :=
  primeNatOfCompact 67148023 5 27 [2,3,251,44587]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime251 (PrimeFactors.cons smallPrime44587 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw522 : intervalExcluded (runQ 67148023 1180 1) 5513128540813531300421965089245936282453732057312287217065866401730173650515254180009133996240951465954280948914000007781717394996533798424193097091734386515711284953514749163424657564349967391115852834178701826389706150986397642664141456464629716868901393742955104612396755377997113949393772514948210079510624459148316491316455077073038230842961084709687514890235 :=
  replay_one_prime 67148023 1180 1 3 2 1208 6 5513128540813531300421965089245936282453732057312287217065866401730173650515254180009133996240951465954280948914000007781717394996533798424193097091734386515711284953514749163424657564349967391115852834178701826389706150986397642664141456464629716868901393742955104612396755377997113949393772514948210079510624459148316491316455077073038230842961084709687514890235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67148023.2 (lucasChecks_of_half (67148023) (runP 67148023 1180) 3 1208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67148023 1180) (runQ 67148023 1180 1) 2 1208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain522 : intervalExcluded (runQ 116063459 497 3) 5513128540813531300421965089245936282453732057312287217065866401730173650515254180009133996240951465954280948914000007781717394996533798424193097091734386515711284953514749163424657564349967391115852834178701826389706150986397642664141456464629716868901393742955104612396755377997113949393772514948210079510624459148316491316455077073038230842961084709687514890235 :=
  intervalExcluded_join _ 2221588167449021032733769906432678244902748760907219630585031141568620108894501712336698198282925893470460060250184856954897254934276093663218869494927427336724686351342610957752649080882027062811245391378758025727220706504708525005563351600459792415538189052566299726134317513961351970229351680329100120897315263605247243804492320626406174765280947863731851755530 _ _ midreplayChain521 rw522 (by decide +kernel)
private theorem smallPrime171811 : IsPrimeNat 171811 :=
  primeNatOfCompact 171811 15 18 [2,3,3,5,23,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime83 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79033061 : IsPrimeNat 79033061 :=
  primeNatOfCompact 79033061 10 27 [2,2,5,23,171811]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime171811 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw523 : intervalExcluded (runQ 79033061 1179 3) 12977877971685236626896922717687295907826773555588300542396813688641028780899916146128885065821964346047957642674246607945938946363980082613034099849223151820680928822566029532474543001433784526167510698287222137452030598219791968050386062487585814870904325944845438058330745612311592988713574968365793853819881875836043759784837281361898978129075366179787621007370 :=
  replay_one_prime 79033061 1179 3 3 3 1209 24 12977877971685236626896922717687295907826773555588300542396813688641028780899916146128885065821964346047957642674246607945938946363980082613034099849223151820680928822566029532474543001433784526167510698287222137452030598219791968050386062487585814870904325944845438058330745612311592988713574968365793853819881875836043759784837281361898978129075366179787621007370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79033061.2 (lucasChecks_of_half (79033061) (runP 79033061 1179) 3 1209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79033061 1179) (runQ 79033061 1179 3) 3 1209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain523 : intervalExcluded (runQ 116063459 497 3) 12977877971685236626896922717687295907826773555588300542396813688641028780899916146128885065821964346047957642674246607945938946363980082613034099849223151820680928822566029532474543001433784526167510698287222137452030598219791968050386062487585814870904325944845438058330745612311592988713574968365793853819881875836043759784837281361898978129075366179787621007370 :=
  intervalExcluded_join _ 5513128540813531300421965089245936282453732057312287217065866401730173650515254180009133996240951465954280948914000007781717394996533798424193097091734386515711284953514749163424657564349967391115852834178701826389706150986397642664141456464629716868901393742955104612396755377997113949393772514948210079510624459148316491316455077073038230842961084709687514890235 _ _ midreplayChain522 rw523 (by decide +kernel)
private theorem smallPrime23251 : IsPrimeNat 23251 :=
  primeNatOfCompact 23251 2 15 [2,3,5,5,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90818407 : IsPrimeNat 90818407 :=
  primeNatOfCompact 90818407 3 27 [2,3,3,7,31,23251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime23251 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw524 : intervalExcluded (runQ 90818407 1182 1) 29826257232497784588473218174416170936019962741118059519362778599152884353612026005800396833017538002706797822525190992129324643721824548403715614279077127883820458654532751918954341486108326910121401897211171992402735302016925357597650379000884224448106382510469448872156714153647129088605991305386913739664278899474772651054210962359118437500743268425095855472635 :=
  replay_one_prime 90818407 1182 1 3 2 1210 6 29826257232497784588473218174416170936019962741118059519362778599152884353612026005800396833017538002706797822525190992129324643721824548403715614279077127883820458654532751918954341486108326910121401897211171992402735302016925357597650379000884224448106382510469448872156714153647129088605991305386913739664278899474772651054210962359118437500743268425095855472635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90818407.2 (lucasChecks_of_half (90818407) (runP 90818407 1182) 3 1210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90818407 1182) (runQ 90818407 1182 1) 2 1210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain524 : intervalExcluded (runQ 116063459 497 3) 29826257232497784588473218174416170936019962741118059519362778599152884353612026005800396833017538002706797822525190992129324643721824548403715614279077127883820458654532751918954341486108326910121401897211171992402735302016925357597650379000884224448106382510469448872156714153647129088605991305386913739664278899474772651054210962359118437500743268425095855472635 :=
  intervalExcluded_join _ 12977877971685236626896922717687295907826773555588300542396813688641028780899916146128885065821964346047957642674246607945938946363980082613034099849223151820680928822566029532474543001433784526167510698287222137452030598219791968050386062487585814870904325944845438058330745612311592988713574968365793853819881875836043759784837281361898978129075366179787621007370 _ _ midreplayChain523 rw524 (by decide +kernel)
private theorem smallPrime937 : IsPrimeNat 937 :=
  primeNatOfCompact 937 5 10 [2,2,2,3,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5623 : IsPrimeNat 5623 :=
  primeNatOfCompact 5623 5 13 [2,3,937]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime937 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112606199 : IsPrimeNat 112606199 :=
  primeNatOfCompact 112606199 19 27 [2,17,19,31,5623]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime5623 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw525 : intervalExcluded (runQ 112606199 1181 3) 73963452306487489885805821542734702519930352718010693421020022959203654099478361676225715785958294882288878162243879467578024454151543876796560256797215141614054856688327231165889189166215390578215838914601062720682359019207262646344087063984704998275605791723346178999118637110023416154618410990773458084647311264681338104165778627132105504510286315244150021160970 :=
  replay_one_prime 112606199 1181 3 3 3 1211 24 73963452306487489885805821542734702519930352718010693421020022959203654099478361676225715785958294882288878162243879467578024454151543876796560256797215141614054856688327231165889189166215390578215838914601062720682359019207262646344087063984704998275605791723346178999118637110023416154618410990773458084647311264681338104165778627132105504510286315244150021160970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112606199.2 (lucasChecks_of_half (112606199) (runP 112606199 1181) 3 1211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112606199 1181) (runQ 112606199 1181 3) 3 1211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain525 : intervalExcluded (runQ 116063459 497 3) 73963452306487489885805821542734702519930352718010693421020022959203654099478361676225715785958294882288878162243879467578024454151543876796560256797215141614054856688327231165889189166215390578215838914601062720682359019207262646344087063984704998275605791723346178999118637110023416154618410990773458084647311264681338104165778627132105504510286315244150021160970 :=
  intervalExcluded_join _ 29826257232497784588473218174416170936019962741118059519362778599152884353612026005800396833017538002706797822525190992129324643721824548403715614279077127883820458654532751918954341486108326910121401897211171992402735302016925357597650379000884224448106382510469448872156714153647129088605991305386913739664278899474772651054210962359118437500743268425095855472635 _ _ midreplayChain524 rw525 (by decide +kernel)
private theorem smallPrime547 : IsPrimeNat 547 :=
  primeNatOfCompact 547 2 10 [2,3,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime528403 : IsPrimeNat 528403 :=
  primeNatOfCompact 528403 5 20 [2,3,7,23,547]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime547 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime33817793 : IsPrimeNat 33817793 :=
  primeNatOfCompact 33817793 3 26 [2,2,2,2,2,2,528403]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime528403 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67635587 : IsPrimeNat 67635587 :=
  primeNatOfCompact 67635587 2 27 [2,33817793]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime33817793 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw526 : intervalExcluded (runQ 67635587 1183 3) 177701105542006094587493880618778623020775920345191607854829640119518329450518985576267616729642233351032625764229765892262721779886887295197346375197350762842273991765440491530652222306554135982936345367149307577184747806249191796222718877198299947241966155124666286651322330969591375173329453678414788570388263806273566542130405547500420730602384064827732441169930 :=
  replay_one_prime 67635587 1183 3 3 3 1213 24 177701105542006094587493880618778623020775920345191607854829640119518329450518985576267616729642233351032625764229765892262721779886887295197346375197350762842273991765440491530652222306554135982936345367149307577184747806249191796222718877198299947241966155124666286651322330969591375173329453678414788570388263806273566542130405547500420730602384064827732441169930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67635587.2 (lucasChecks_of_half (67635587) (runP 67635587 1183) 3 1213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67635587 1183) (runQ 67635587 1183 3) 3 1213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain526 : intervalExcluded (runQ 116063459 497 3) 177701105542006094587493880618778623020775920345191607854829640119518329450518985576267616729642233351032625764229765892262721779886887295197346375197350762842273991765440491530652222306554135982936345367149307577184747806249191796222718877198299947241966155124666286651322330969591375173329453678414788570388263806273566542130405547500420730602384064827732441169930 :=
  intervalExcluded_join _ 73963452306487489885805821542734702519930352718010693421020022959203654099478361676225715785958294882288878162243879467578024454151543876796560256797215141614054856688327231165889189166215390578215838914601062720682359019207262646344087063984704998275605791723346178999118637110023416154618410990773458084647311264681338104165778627132105504510286315244150021160970 _ _ midreplayChain525 rw526 (by decide +kernel)
private theorem smallPrime1129 : IsPrimeNat 1129 :=
  primeNatOfCompact 1129 11 11 [2,2,2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76600393 : IsPrimeNat 76600393 :=
  primeNatOfCompact 76600393 15 27 [2,2,2,3,11,257,1129]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime257 (PrimeFactors.cons smallPrime1129 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw527 : intervalExcluded (runQ 76600393 1184 3) 402509244757560686323228159178792244484853296634458804119844110503651605969302176651573406605134359936487461530035228633273195295517877662799725384130768939510142339207065814904840902024119737204864218864763197814494594851807109991461630443804931119785028954513203280141323960770733619497897734523746158113587427581525419824887159541852202617225448079654924331253770 :=
  replay_one_prime 76600393 1184 3 3 3 1214 24 402509244757560686323228159178792244484853296634458804119844110503651605969302176651573406605134359936487461530035228633273195295517877662799725384130768939510142339207065814904840902024119737204864218864763197814494594851807109991461630443804931119785028954513203280141323960770733619497897734523746158113587427581525419824887159541852202617225448079654924331253770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76600393.2 (lucasChecks_of_half (76600393) (runP 76600393 1184) 3 1214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76600393 1184) (runQ 76600393 1184 3) 3 1214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain527 : intervalExcluded (runQ 116063459 497 3) 402509244757560686323228159178792244484853296634458804119844110503651605969302176651573406605134359936487461530035228633273195295517877662799725384130768939510142339207065814904840902024119737204864218864763197814494594851807109991461630443804931119785028954513203280141323960770733619497897734523746158113587427581525419824887159541852202617225448079654924331253770 :=
  intervalExcluded_join _ 177701105542006094587493880618778623020775920345191607854829640119518329450518985576267616729642233351032625764229765892262721779886887295197346375197350762842273991765440491530652222306554135982936345367149307577184747806249191796222718877198299947241966155124666286651322330969591375173329453678414788570388263806273566542130405547500420730602384064827732441169930 _ _ midreplayChain526 rw527 (by decide +kernel)
#print axioms midreplayChain527
end Erdos287
