module

public import SharedLucas
public import MidReplay720

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5881 : IsPrimeNat 5881 :=
  primeNatOfCompact 5881 31 13 [2,2,2,3,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123218713 : IsPrimeNat 123218713 :=
  primeNatOfCompact 123218713 5 27 [2,2,2,3,3,3,97,5881]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime5881 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw720 : intervalExcluded (runQ 123218713 1432 3) 292860267568647000723637031368658606402576345771052018362448245214466959472931579116458512380634067644344441439752630310865937566817501789137982441131527049833173105243225646921148495823349317665620029425416518363731139325222521667567284650576404331746870795832492872655240608667240562392789248286497780971528051360425966455138721793497408833980270406600388930763090786840467524793464248902708326856847522883369918646520450143915038694440970 :=
  replay_one_prime 123218713 1432 3 3 3 1462 24 292860267568647000723637031368658606402576345771052018362448245214466959472931579116458512380634067644344441439752630310865937566817501789137982441131527049833173105243225646921148495823349317665620029425416518363731139325222521667567284650576404331746870795832492872655240608667240562392789248286497780971528051360425966455138721793497408833980270406600388930763090786840467524793464248902708326856847522883369918646520450143915038694440970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123218713.2 (shared_lucas (123218713) 1431 (runP 123218713 1432) 3 1462 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 123218713 1432) 2 (runQ 123218713 1432 3) 3 1462 1459 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain720 : intervalExcluded (runQ 116063459 497 3) 292860267568647000723637031368658606402576345771052018362448245214466959472931579116458512380634067644344441439752630310865937566817501789137982441131527049833173105243225646921148495823349317665620029425416518363731139325222521667567284650576404331746870795832492872655240608667240562392789248286497780971528051360425966455138721793497408833980270406600388930763090786840467524793464248902708326856847522883369918646520450143915038694440970 :=
  intervalExcluded_join _ 120557966718410484173042363776655708537684218077847413457563835939136211760505447630477787143114842759783882620585420165391836498261502320355347761469933690974141437423121692724851398009314437207721384869359365273902993095016864979538270048591854440056011302616960730550328310304296295173462331003239838624217118048311823663738534013313679902322192054150640863794710794931897833351444565110765904441061643644631768357490304196637311641845755 _ _ midreplayChain719 rw720 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2423 : IsPrimeNat 2423 :=
  primeNatOfCompact 2423 5 12 [2,7,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime173 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74638093 : IsPrimeNat 74638093 :=
  primeNatOfCompact 74638093 2 27 [2,2,3,17,151,2423]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime2423 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw721 : intervalExcluded (runQ 74638093 1432 5) 709584814014201194397538888286809434535349796593312486695884247192362408997662495784421584656785595214157815273182108894029132040823001050671487642418142808469814441715282757575494076068567862526306070374780644279846441958922775566350934878120149497699291662568480664169216099086576473144799246296549519079834604328264646097821984072311691676560231002347432174542064276085791978009521667436195086758154440382398480053640147474787990755082310 :=
  replay_one_prime 74638093 1432 5 3 3 1464 96 709584814014201194397538888286809434535349796593312486695884247192362408997662495784421584656785595214157815273182108894029132040823001050671487642418142808469814441715282757575494076068567862526306070374780644279846441958922775566350934878120149497699291662568480664169216099086576473144799246296549519079834604328264646097821984072311691676560231002347432174542064276085791978009521667436195086758154440382398480053640147474787990755082310
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74638093.2 (shared_lucas (74638093) 1431 (runP 74638093 1432) 3 1464 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 74638093 1432) 4 (runQ 74638093 1432 5) 3 1464 1459 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain721 : intervalExcluded (runQ 116063459 497 3) 709584814014201194397538888286809434535349796593312486695884247192362408997662495784421584656785595214157815273182108894029132040823001050671487642418142808469814441715282757575494076068567862526306070374780644279846441958922775566350934878120149497699291662568480664169216099086576473144799246296549519079834604328264646097821984072311691676560231002347432174542064276085791978009521667436195086758154440382398480053640147474787990755082310 :=
  intervalExcluded_join _ 292860267568647000723637031368658606402576345771052018362448245214466959472931579116458512380634067644344441439752630310865937566817501789137982441131527049833173105243225646921148495823349317665620029425416518363731139325222521667567284650576404331746870795832492872655240608667240562392789248286497780971528051360425966455138721793497408833980270406600388930763090786840467524793464248902708326856847522883369918646520450143915038694440970 _ _ midreplayChain720 rw721 (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5077 : IsPrimeNat 5077 :=
  primeNatOfCompact 5077 2 13 [2,2,3,3,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1831 : IsPrimeNat 1831 :=
  primeNatOfCompact 1831 3 11 [2,3,5,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92959871 : IsPrimeNat 92959871 :=
  primeNatOfCompact 92959871 11 27 [2,5,1831,5077]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1831 (PrimeFactors.cons smallPrime5077 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw722 : intervalExcluded (runQ 92959871 1435 3) 1767540142653943079688307089320334484858530938918564498316928216532384387839918281665043996215454438413005216557096082352932055344899364229557310758657370400257457218147031271893353493707248272144122074730835643015461639522608074019520698284706974488398061020764329849830559061636565842462655155367500373804391372102487215344962927183205217476411483281289568642293145918898104945114285569342549949551145283843866519375902628961253535053250570 :=
  replay_one_prime 92959871 1435 3 3 3 1465 24 1767540142653943079688307089320334484858530938918564498316928216532384387839918281665043996215454438413005216557096082352932055344899364229557310758657370400257457218147031271893353493707248272144122074730835643015461639522608074019520698284706974488398061020764329849830559061636565842462655155367500373804391372102487215344962927183205217476411483281289568642293145918898104945114285569342549949551145283843866519375902628961253535053250570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92959871.2 (shared_lucas (92959871) 1434 (runP 92959871 1435) 3 1465 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 92959871 1435) 2 (runQ 92959871 1435 3) 3 1465 1462 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain722 : intervalExcluded (runQ 116063459 497 3) 1767540142653943079688307089320334484858530938918564498316928216532384387839918281665043996215454438413005216557096082352932055344899364229557310758657370400257457218147031271893353493707248272144122074730835643015461639522608074019520698284706974488398061020764329849830559061636565842462655155367500373804391372102487215344962927183205217476411483281289568642293145918898104945114285569342549949551145283843866519375902628961253535053250570 :=
  intervalExcluded_join _ 709584814014201194397538888286809434535349796593312486695884247192362408997662495784421584656785595214157815273182108894029132040823001050671487642418142808469814441715282757575494076068567862526306070374780644279846441958922775566350934878120149497699291662568480664169216099086576473144799246296549519079834604328264646097821984072311691676560231002347432174542064276085791978009521667436195086758154440382398480053640147474787990755082310 _ _ midreplayChain721 rw722 (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80071 : IsPrimeNat 80071 :=
  primeNatOfCompact 80071 3 17 [2,3,5,17,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime157 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime480427 : IsPrimeNat 480427 :=
  primeNatOfCompact 480427 3 19 [2,3,80071]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime80071 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1921709 : IsPrimeNat 1921709 :=
  primeNatOfCompact 1921709 2 21 [2,2,480427]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime480427 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3843419 : IsPrimeNat 3843419 :=
  primeNatOfCompact 3843419 2 22 [2,1921709]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1921709 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115302571 : IsPrimeNat 115302571 :=
  primeNatOfCompact 115302571 10 27 [2,3,5,3843419]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3843419 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw723 : intervalExcluded (runQ 115302571 1436 3) 4384729036332384763651827486640148385837351012252468514834040511709157270198959598510667760968733846078178428312254146508460524210090361074907088077158698192448736921652151640070664375949446984786047255902914981844605179988511893692473835294844678520341451573421645922411131017469753357268000315970258670929252393081192021531632233093553875427481517831628734939560728523969423047058467087876978419627267925570218837004687507900943450631045130 :=
  replay_one_prime 115302571 1436 3 3 3 1466 24 4384729036332384763651827486640148385837351012252468514834040511709157270198959598510667760968733846078178428312254146508460524210090361074907088077158698192448736921652151640070664375949446984786047255902914981844605179988511893692473835294844678520341451573421645922411131017469753357268000315970258670929252393081192021531632233093553875427481517831628734939560728523969423047058467087876978419627267925570218837004687507900943450631045130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115302571.2 (shared_lucas (115302571) 1435 (runP 115302571 1436) 3 1466 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 115302571 1436) 2 (runQ 115302571 1436 3) 3 1466 1463 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain723 : intervalExcluded (runQ 116063459 497 3) 4384729036332384763651827486640148385837351012252468514834040511709157270198959598510667760968733846078178428312254146508460524210090361074907088077158698192448736921652151640070664375949446984786047255902914981844605179988511893692473835294844678520341451573421645922411131017469753357268000315970258670929252393081192021531632233093553875427481517831628734939560728523969423047058467087876978419627267925570218837004687507900943450631045130 :=
  intervalExcluded_join _ 1767540142653943079688307089320334484858530938918564498316928216532384387839918281665043996215454438413005216557096082352932055344899364229557310758657370400257457218147031271893353493707248272144122074730835643015461639522608074019520698284706974488398061020764329849830559061636565842462655155367500373804391372102487215344962927183205217476411483281289568642293145918898104945114285569342549949551145283843866519375902628961253535053250570 _ _ midreplayChain722 rw723 (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84913 : IsPrimeNat 84913 :=
  primeNatOfCompact 84913 5 17 [2,2,2,2,3,29,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71836399 : IsPrimeNat 71836399 :=
  primeNatOfCompact 71836399 6 27 [2,3,3,47,84913]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime84913 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw724 : intervalExcluded (runQ 71836399 1438 3) 10927185467906303268925837791056675357714890725870187819716719169472923326775194669457704808104811161294108897864280422957306896232355859757232801583892349795854118553864187622481397550304076998541079203095893010013343543124343890355684565933945912419038015430462349420432231292127325507921020100416167615831687766306107760749339204856743065103200790902693631106752177416010907087519768073622527798334482931214588194824717193440129837034373130 :=
  replay_one_prime 71836399 1438 3 3 3 1468 24 10927185467906303268925837791056675357714890725870187819716719169472923326775194669457704808104811161294108897864280422957306896232355859757232801583892349795854118553864187622481397550304076998541079203095893010013343543124343890355684565933945912419038015430462349420432231292127325507921020100416167615831687766306107760749339204856743065103200790902693631106752177416010907087519768073622527798334482931214588194824717193440129837034373130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71836399.2 (shared_lucas (71836399) 1437 (runP 71836399 1438) 3 1468 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 71836399 1438) 2 (runQ 71836399 1438 3) 3 1468 1465 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain724 : intervalExcluded (runQ 116063459 497 3) 10927185467906303268925837791056675357714890725870187819716719169472923326775194669457704808104811161294108897864280422957306896232355859757232801583892349795854118553864187622481397550304076998541079203095893010013343543124343890355684565933945912419038015430462349420432231292127325507921020100416167615831687766306107760749339204856743065103200790902693631106752177416010907087519768073622527798334482931214588194824717193440129837034373130 :=
  intervalExcluded_join _ 4384729036332384763651827486640148385837351012252468514834040511709157270198959598510667760968733846078178428312254146508460524210090361074907088077158698192448736921652151640070664375949446984786047255902914981844605179988511893692473835294844678520341451573421645922411131017469753357268000315970258670929252393081192021531632233093553875427481517831628734939560728523969423047058467087876978419627267925570218837004687507900943450631045130 _ _ midreplayChain723 rw724 (by decide +kernel)
private theorem smallPrime1951 : IsPrimeNat 1951 :=
  primeNatOfCompact 1951 3 11 [2,3,5,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime42923 : IsPrimeNat 42923 :=
  primeNatOfCompact 42923 2 16 [2,11,1951]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1951 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85847 : IsPrimeNat 85847 :=
  primeNatOfCompact 85847 5 17 [2,42923]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime42923 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1716941 : IsPrimeNat 1716941 :=
  primeNatOfCompact 1716941 2 21 [2,2,5,85847]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime85847 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3433883 : IsPrimeNat 3433883 :=
  primeNatOfCompact 3433883 2 22 [2,1716941]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1716941 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89280959 : IsPrimeNat 89280959 :=
  primeNatOfCompact 89280959 19 27 [2,13,3433883]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime3433883 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw725 : intervalExcluded (runQ 89280959 1437 5) 27161428226532860534797511157650917309717974381925699757150349247996857947959216538704059907192968093911325467518381816620679323108559993058539911268843749880539249429490134289472642774073314449951455727822801833243003016523678442644274781871552935578013142754788595949785395124578468123168333391083028642518583548832317957280780814915499271309888475377251665089812360306078141228478388096001356800734436559604538886311091064966196341076131910 :=
  replay_one_prime 89280959 1437 5 3 3 1469 96 27161428226532860534797511157650917309717974381925699757150349247996857947959216538704059907192968093911325467518381816620679323108559993058539911268843749880539249429490134289472642774073314449951455727822801833243003016523678442644274781871552935578013142754788595949785395124578468123168333391083028642518583548832317957280780814915499271309888475377251665089812360306078141228478388096001356800734436559604538886311091064966196341076131910
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89280959.2 (shared_lucas (89280959) 1436 (runP 89280959 1437) 3 1469 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 89280959 1437) 4 (runQ 89280959 1437 5) 3 1469 1464 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain725 : intervalExcluded (runQ 116063459 497 3) 27161428226532860534797511157650917309717974381925699757150349247996857947959216538704059907192968093911325467518381816620679323108559993058539911268843749880539249429490134289472642774073314449951455727822801833243003016523678442644274781871552935578013142754788595949785395124578468123168333391083028642518583548832317957280780814915499271309888475377251665089812360306078141228478388096001356800734436559604538886311091064966196341076131910 :=
  intervalExcluded_join _ 10927185467906303268925837791056675357714890725870187819716719169472923326775194669457704808104811161294108897864280422957306896232355859757232801583892349795854118553864187622481397550304076998541079203095893010013343543124343890355684565933945912419038015430462349420432231292127325507921020100416167615831687766306107760749339204856743065103200790902693631106752177416010907087519768073622527798334482931214588194824717193440129837034373130 _ _ midreplayChain724 rw725 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime809 : IsPrimeNat 809 :=
  primeNatOfCompact 809 3 10 [2,2,2,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1619 : IsPrimeNat 1619 :=
  primeNatOfCompact 1619 2 11 [2,809]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime809 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime111594433 : IsPrimeNat 111594433 :=
  primeNatOfCompact 111594433 5 27 [2,2,2,2,2,2,3,359,1619]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime359 (PrimeFactors.cons smallPrime1619 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw726 : intervalExcluded (runQ 111594433 1442 1) 67899453956585079406434355783504245941351565031005634975928762594993760057708436504605693586719468280512648118534966361714252758802099109886391278702929900954863069388166518577103488312312116326461940881951948904404431248240725704597569678416080380035207819223104254511477584836612216815761226944994572410106415256921026901569615909653772515900958718486858114147351495737148088296989936506556139913520719047015147345008641069956895172890460155 :=
  replay_one_prime 111594433 1442 1 3 2 1470 6 67899453956585079406434355783504245941351565031005634975928762594993760057708436504605693586719468280512648118534966361714252758802099109886391278702929900954863069388166518577103488312312116326461940881951948904404431248240725704597569678416080380035207819223104254511477584836612216815761226944994572410106415256921026901569615909653772515900958718486858114147351495737148088296989936506556139913520719047015147345008641069956895172890460155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime111594433.2 (shared_lucas (111594433) 1441 (runP 111594433 1442) 3 1470 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 111594433 1442) 0 (runQ 111594433 1442 1) 2 1470 1469 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain726 : intervalExcluded (runQ 116063459 497 3) 67899453956585079406434355783504245941351565031005634975928762594993760057708436504605693586719468280512648118534966361714252758802099109886391278702929900954863069388166518577103488312312116326461940881951948904404431248240725704597569678416080380035207819223104254511477584836612216815761226944994572410106415256921026901569615909653772515900958718486858114147351495737148088296989936506556139913520719047015147345008641069956895172890460155 :=
  intervalExcluded_join _ 27161428226532860534797511157650917309717974381925699757150349247996857947959216538704059907192968093911325467518381816620679323108559993058539911268843749880539249429490134289472642774073314449951455727822801833243003016523678442644274781871552935578013142754788595949785395124578468123168333391083028642518583548832317957280780814915499271309888475377251665089812360306078141228478388096001356800734436559604538886311091064966196341076131910 _ _ midreplayChain725 rw726 (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime251 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime923509 : IsPrimeNat 923509 :=
  primeNatOfCompact 923509 2 20 [2,2,3,3,3,17,503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime503 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime66492649 : IsPrimeNat 66492649 :=
  primeNatOfCompact 66492649 13 26 [2,2,2,3,3,923509]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime923509 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw727 : intervalExcluded (runQ 66492649 1442 3) 161829382984610815616910494474349551662239789298712841830615498901571523543918245916067632766709381133475038182460442718187307676479153277364229994213245141925546587647073795277917552931199423876013716452052097378961489988802665157359019401262186928821715727187119589940058946127127272803735968838619984212663723909119898928493181008247033520951690012416173760094350845823113204801273898839119460737423112345426503133716050965790677958309969930 :=
  replay_one_prime 66492649 1442 3 3 3 1471 24 161829382984610815616910494474349551662239789298712841830615498901571523543918245916067632766709381133475038182460442718187307676479153277364229994213245141925546587647073795277917552931199423876013716452052097378961489988802665157359019401262186928821715727187119589940058946127127272803735968838619984212663723909119898928493181008247033520951690012416173760094350845823113204801273898839119460737423112345426503133716050965790677958309969930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime66492649.2 (shared_lucas (66492649) 1441 (runP 66492649 1442) 3 1471 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 66492649 1442) 2 (runQ 66492649 1442 3) 3 1471 1468 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain727 : intervalExcluded (runQ 116063459 497 3) 161829382984610815616910494474349551662239789298712841830615498901571523543918245916067632766709381133475038182460442718187307676479153277364229994213245141925546587647073795277917552931199423876013716452052097378961489988802665157359019401262186928821715727187119589940058946127127272803735968838619984212663723909119898928493181008247033520951690012416173760094350845823113204801273898839119460737423112345426503133716050965790677958309969930 :=
  intervalExcluded_join _ 67899453956585079406434355783504245941351565031005634975928762594993760057708436504605693586719468280512648118534966361714252758802099109886391278702929900954863069388166518577103488312312116326461940881951948904404431248240725704597569678416080380035207819223104254511477584836612216815761226944994572410106415256921026901569615909653772515900958718486858114147351495737148088296989936506556139913520719047015147345008641069956895172890460155 _ _ midreplayChain726 rw727 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4651 : IsPrimeNat 4651 :=
  primeNatOfCompact 4651 3 13 [2,3,5,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2111 : IsPrimeNat 2111 :=
  primeNatOfCompact 2111 7 12 [2,5,211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime211 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78546089 : IsPrimeNat 78546089 :=
  primeNatOfCompact 78546089 3 27 [2,2,2,2111,4651]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2111 (PrimeFactors.cons smallPrime4651 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw728 : intervalExcluded (runQ 78546089 1445 1) 382329936012154569260985273846324519330622079129316880122205626113714889841317585420527758288386774533372891441215890578284591652443107807856850297600356932583678946133530006105399465952881523024119503425518459141688757812404289709893210686921691053273186593613956182286417093948160918779744357632660173221448277244516442499032638370803402009826824869487509489953860311182594877259171520496783752583346210584597670581589848823364836804253450235 :=
  replay_one_prime 78546089 1445 1 3 2 1473 6 382329936012154569260985273846324519330622079129316880122205626113714889841317585420527758288386774533372891441215890578284591652443107807856850297600356932583678946133530006105399465952881523024119503425518459141688757812404289709893210686921691053273186593613956182286417093948160918779744357632660173221448277244516442499032638370803402009826824869487509489953860311182594877259171520496783752583346210584597670581589848823364836804253450235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78546089.2 (shared_lucas (78546089) 1444 (runP 78546089 1445) 3 1473 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 78546089 1445) 0 (runQ 78546089 1445 1) 2 1473 1472 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain728 : intervalExcluded (runQ 116063459 497 3) 382329936012154569260985273846324519330622079129316880122205626113714889841317585420527758288386774533372891441215890578284591652443107807856850297600356932583678946133530006105399465952881523024119503425518459141688757812404289709893210686921691053273186593613956182286417093948160918779744357632660173221448277244516442499032638370803402009826824869487509489953860311182594877259171520496783752583346210584597670581589848823364836804253450235 :=
  intervalExcluded_join _ 161829382984610815616910494474349551662239789298712841830615498901571523543918245916067632766709381133475038182460442718187307676479153277364229994213245141925546587647073795277917552931199423876013716452052097378961489988802665157359019401262186928821715727187119589940058946127127272803735968838619984212663723909119898928493181008247033520951690012416173760094350845823113204801273898839119460737423112345426503133716050965790677958309969930 _ _ midreplayChain727 rw728 (by decide +kernel)
private theorem smallPrime1201 : IsPrimeNat 1201 :=
  primeNatOfCompact 1201 11 11 [2,2,2,2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95594797 : IsPrimeNat 95594797 :=
  primeNatOfCompact 95594797 14 27 [2,2,3,3,3,11,67,1201]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime1201 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw729 : intervalExcluded (runQ 95594797 1442 5) 930632017085023942595698871100477112782366376970977737770128364267722452998471172531722379874150097250610435425398977993807639416475426165170123473837015821319365102158268779672898100672437573780192417567811472354849674062293595719232573560588347336666666063020595146693173684390686124527044232076012080731077115989550254599110536526684656241478486053028304534111502758943401681650385365210771525011339688257523952489090921777919469198287831110 :=
  replay_one_prime 95594797 1442 5 3 3 1474 96 930632017085023942595698871100477112782366376970977737770128364267722452998471172531722379874150097250610435425398977993807639416475426165170123473837015821319365102158268779672898100672437573780192417567811472354849674062293595719232573560588347336666666063020595146693173684390686124527044232076012080731077115989550254599110536526684656241478486053028304534111502758943401681650385365210771525011339688257523952489090921777919469198287831110
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95594797.2 (shared_lucas (95594797) 1441 (runP 95594797 1442) 3 1474 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 95594797 1442) 4 (runQ 95594797 1442 5) 3 1474 1469 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain729 : intervalExcluded (runQ 116063459 497 3) 930632017085023942595698871100477112782366376970977737770128364267722452998471172531722379874150097250610435425398977993807639416475426165170123473837015821319365102158268779672898100672437573780192417567811472354849674062293595719232573560588347336666666063020595146693173684390686124527044232076012080731077115989550254599110536526684656241478486053028304534111502758943401681650385365210771525011339688257523952489090921777919469198287831110 :=
  intervalExcluded_join _ 382329936012154569260985273846324519330622079129316880122205626113714889841317585420527758288386774533372891441215890578284591652443107807856850297600356932583678946133530006105399465952881523024119503425518459141688757812404289709893210686921691053273186593613956182286417093948160918779744357632660173221448277244516442499032638370803402009826824869487509489953860311182594877259171520496783752583346210584597670581589848823364836804253450235 _ _ midreplayChain728 rw729 (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10739 : IsPrimeNat 10739 :=
  primeNatOfCompact 10739 6 14 [2,7,13,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5521 : IsPrimeNat 5521 :=
  primeNatOfCompact 5521 11 13 [2,2,2,2,3,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime118580039 : IsPrimeNat 118580039 :=
  primeNatOfCompact 118580039 7 27 [2,5521,10739]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5521 (PrimeFactors.cons smallPrime10739 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw730 : intervalExcluded (runQ 118580039 1447 1) 2308794711506962150438621327211993534592482130455431418781371426938073521255228536741123442997625354522823626196952798614465422014622684479522325533311375005810564047103243413260130967604096146026035168058265127891541967277655561313380510089580191066831375597836326391238369521906537484109637506616569592120422054477471044429802111230911261369509729568839450953775629179988031570437212832236518702078192303202966837820484070466128820722162728955 :=
  replay_one_prime 118580039 1447 1 3 2 1475 6 2308794711506962150438621327211993534592482130455431418781371426938073521255228536741123442997625354522823626196952798614465422014622684479522325533311375005810564047103243413260130967604096146026035168058265127891541967277655561313380510089580191066831375597836326391238369521906537484109637506616569592120422054477471044429802111230911261369509729568839450953775629179988031570437212832236518702078192303202966837820484070466128820722162728955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime118580039.2 (shared_lucas (118580039) 1446 (runP 118580039 1447) 3 1475 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 118580039 1447) 0 (runQ 118580039 1447 1) 2 1475 1474 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain730 : intervalExcluded (runQ 116063459 497 3) 2308794711506962150438621327211993534592482130455431418781371426938073521255228536741123442997625354522823626196952798614465422014622684479522325533311375005810564047103243413260130967604096146026035168058265127891541967277655561313380510089580191066831375597836326391238369521906537484109637506616569592120422054477471044429802111230911261369509729568839450953775629179988031570437212832236518702078192303202966837820484070466128820722162728955 :=
  intervalExcluded_join _ 930632017085023942595698871100477112782366376970977737770128364267722452998471172531722379874150097250610435425398977993807639416475426165170123473837015821319365102158268779672898100672437573780192417567811472354849674062293595719232573560588347336666666063020595146693173684390686124527044232076012080731077115989550254599110536526684656241478486053028304534111502758943401681650385365210771525011339688257523952489090921777919469198287831110 _ _ midreplayChain729 rw730 (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime743 : IsPrimeNat 743 :=
  primeNatOfCompact 743 5 10 [2,7,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1487 : IsPrimeNat 1487 :=
  primeNatOfCompact 1487 5 11 [2,743]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime743 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8923 : IsPrimeNat 8923 :=
  primeNatOfCompact 8923 2 14 [2,3,1487]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1487 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime401 : IsPrimeNat 401 :=
  primeNatOfCompact 401 3 9 [2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71562461 : IsPrimeNat 71562461 :=
  primeNatOfCompact 71562461 2 27 [2,2,5,401,8923]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime401 (PrimeFactors.cons smallPrime8923 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw731 : intervalExcluded (runQ 71562461 1449 1) 5573384286008650414400351871106283783614766844659706112753650224951274835723741437009435069782808471690610233636304099029299047498878872447701647985017089586543086328680597574603091679673351899985070731804972469013894801069191831786187944547587437699954499417781901446541658182960295175873033868419810635748015248235291843533192996257312721451081547085361306860119392132881841596499451185224366890054446875277633849178333169340704823141633884155 :=
  replay_one_prime 71562461 1449 1 3 2 1477 6 5573384286008650414400351871106283783614766844659706112753650224951274835723741437009435069782808471690610233636304099029299047498878872447701647985017089586543086328680597574603091679673351899985070731804972469013894801069191831786187944547587437699954499417781901446541658182960295175873033868419810635748015248235291843533192996257312721451081547085361306860119392132881841596499451185224366890054446875277633849178333169340704823141633884155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71562461.2 (shared_lucas (71562461) 1448 (runP 71562461 1449) 3 1477 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 71562461 1449) 0 (runQ 71562461 1449 1) 2 1477 1476 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain731 : intervalExcluded (runQ 116063459 497 3) 5573384286008650414400351871106283783614766844659706112753650224951274835723741437009435069782808471690610233636304099029299047498878872447701647985017089586543086328680597574603091679673351899985070731804972469013894801069191831786187944547587437699954499417781901446541658182960295175873033868419810635748015248235291843533192996257312721451081547085361306860119392132881841596499451185224366890054446875277633849178333169340704823141633884155 :=
  intervalExcluded_join _ 2308794711506962150438621327211993534592482130455431418781371426938073521255228536741123442997625354522823626196952798614465422014622684479522325533311375005810564047103243413260130967604096146026035168058265127891541967277655561313380510089580191066831375597836326391238369521906537484109637506616569592120422054477471044429802111230911261369509729568839450953775629179988031570437212832236518702078192303202966837820484070466128820722162728955 _ _ midreplayChain730 rw731 (by decide +kernel)
private theorem smallPrime389 : IsPrimeNat 389 :=
  primeNatOfCompact 389 2 9 [2,2,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85233013 : IsPrimeNat 85233013 :=
  primeNatOfCompact 85233013 5 27 [2,2,3,19,31,31,389]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime389 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw732 : intervalExcluded (runQ 85233013 1450 1) 13276131889968709122036498388018718643857891065620275738826570970518326149790027995523067895204275371248507343017623291197812023160007323413885846738232923598085636046321985654571431884484538290123986470779777456678114878138772821077966290121514943319708134360675417162017498446561562973890000290975627832984917843365863472992037112348846877485261787371642022688558609833555493075018157281178294610543934234691787485515818421637218306955474370555 :=
  replay_one_prime 85233013 1450 1 3 2 1478 6 13276131889968709122036498388018718643857891065620275738826570970518326149790027995523067895204275371248507343017623291197812023160007323413885846738232923598085636046321985654571431884484538290123986470779777456678114878138772821077966290121514943319708134360675417162017498446561562973890000290975627832984917843365863472992037112348846877485261787371642022688558609833555493075018157281178294610543934234691787485515818421637218306955474370555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85233013.2 (shared_lucas (85233013) 1449 (runP 85233013 1450) 3 1478 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 85233013 1450) 0 (runQ 85233013 1450 1) 2 1478 1477 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain732 : intervalExcluded (runQ 116063459 497 3) 13276131889968709122036498388018718643857891065620275738826570970518326149790027995523067895204275371248507343017623291197812023160007323413885846738232923598085636046321985654571431884484538290123986470779777456678114878138772821077966290121514943319708134360675417162017498446561562973890000290975627832984917843365863472992037112348846877485261787371642022688558609833555493075018157281178294610543934234691787485515818421637218306955474370555 :=
  intervalExcluded_join _ 5573384286008650414400351871106283783614766844659706112753650224951274835723741437009435069782808471690610233636304099029299047498878872447701647985017089586543086328680597574603091679673351899985070731804972469013894801069191831786187944547587437699954499417781901446541658182960295175873033868419810635748015248235291843533192996257312721451081547085361306860119392132881841596499451185224366890054446875277633849178333169340704823141633884155 _ _ midreplayChain731 rw732 (by decide +kernel)
private theorem smallPrime941 : IsPrimeNat 941 :=
  primeNatOfCompact 941 2 10 [2,2,5,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime431 : IsPrimeNat 431 :=
  primeNatOfCompact 431 7 9 [2,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime863 : IsPrimeNat 863 :=
  primeNatOfCompact 863 5 10 [2,431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime431 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime105570791 : IsPrimeNat 105570791 :=
  primeNatOfCompact 105570791 7 27 [2,5,13,863,941]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime863 (PrimeFactors.cons smallPrime941 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw733 : intervalExcluded (runQ 105570791 1447 5) 32888001860131861987849911294192100191002865319083942635843003911530321511204062195936091956374238642121535179606493971808232398268316355274141235013245857834275239880310805538313161123323267583141211722587338145736484056335749963233198711852737593227679364886250896329316962356939685643868524927272656477598267417676489020557714993649787619123570763241657532488522471685679626187207278558518211108321609548365764003903182298263060387293130915910 :=
  replay_one_prime 105570791 1447 5 3 3 1479 96 32888001860131861987849911294192100191002865319083942635843003911530321511204062195936091956374238642121535179606493971808232398268316355274141235013245857834275239880310805538313161123323267583141211722587338145736484056335749963233198711852737593227679364886250896329316962356939685643868524927272656477598267417676489020557714993649787619123570763241657532488522471685679626187207278558518211108321609548365764003903182298263060387293130915910
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime105570791.2 (shared_lucas (105570791) 1446 (runP 105570791 1447) 3 1479 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 105570791 1447) 4 (runQ 105570791 1447 5) 3 1479 1474 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain733 : intervalExcluded (runQ 116063459 497 3) 32888001860131861987849911294192100191002865319083942635843003911530321511204062195936091956374238642121535179606493971808232398268316355274141235013245857834275239880310805538313161123323267583141211722587338145736484056335749963233198711852737593227679364886250896329316962356939685643868524927272656477598267417676489020557714993649787619123570763241657532488522471685679626187207278558518211108321609548365764003903182298263060387293130915910 :=
  intervalExcluded_join _ 13276131889968709122036498388018718643857891065620275738826570970518326149790027995523067895204275371248507343017623291197812023160007323413885846738232923598085636046321985654571431884484538290123986470779777456678114878138772821077966290121514943319708134360675417162017498446561562973890000290975627832984917843365863472992037112348846877485261787371642022688558609833555493075018157281178294610543934234691787485515818421637218306955474370555 _ _ midreplayChain732 rw733 (by decide +kernel)
private theorem smallPrime3217 : IsPrimeNat 3217 :=
  primeNatOfCompact 3217 5 12 [2,2,2,2,3,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime557 : IsPrimeNat 557 :=
  primeNatOfCompact 557 2 10 [2,2,139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime139 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129014569 : IsPrimeNat 129014569 :=
  primeNatOfCompact 129014569 7 27 [2,2,2,3,3,557,3217]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime557 (PrimeFactors.cons smallPrime3217 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw734 : intervalExcluded (runQ 129014569 1450 3) 80382676781423574964592991300186924039378512317988833369336204013312708061445153996390695894207881820577722237872962595760739417296270536257404915728283662088395141427516824470289049351787223322228116989809292908100909807591164127931881808123160355222996711864996700001812242988115864403046582006908295703541685617156647285525893985781826464154533800180079912437337409574636235218198949686569427803020340527119735179767354057976854307885149061130 :=
  replay_one_prime 129014569 1450 3 3 3 1480 24 80382676781423574964592991300186924039378512317988833369336204013312708061445153996390695894207881820577722237872962595760739417296270536257404915728283662088395141427516824470289049351787223322228116989809292908100909807591164127931881808123160355222996711864996700001812242988115864403046582006908295703541685617156647285525893985781826464154533800180079912437337409574636235218198949686569427803020340527119735179767354057976854307885149061130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129014569.2 (shared_lucas (129014569) 1449 (runP 129014569 1450) 3 1480 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 129014569 1450) 2 (runQ 129014569 1450 3) 3 1480 1477 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain734 : intervalExcluded (runQ 116063459 497 3) 80382676781423574964592991300186924039378512317988833369336204013312708061445153996390695894207881820577722237872962595760739417296270536257404915728283662088395141427516824470289049351787223322228116989809292908100909807591164127931881808123160355222996711864996700001812242988115864403046582006908295703541685617156647285525893985781826464154533800180079912437337409574636235218198949686569427803020340527119735179767354057976854307885149061130 :=
  intervalExcluded_join _ 32888001860131861987849911294192100191002865319083942635843003911530321511204062195936091956374238642121535179606493971808232398268316355274141235013245857834275239880310805538313161123323267583141211722587338145736484056335749963233198711852737593227679364886250896329316962356939685643868524927272656477598267417676489020557714993649787619123570763241657532488522471685679626187207278558518211108321609548365764003903182298263060387293130915910 _ _ midreplayChain733 rw734 (by decide +kernel)
private theorem smallPrime24001 : IsPrimeNat 24001 :=
  primeNatOfCompact 24001 14 15 [2,2,2,2,2,2,3,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76611193 : IsPrimeNat 76611193 :=
  primeNatOfCompact 76611193 5 27 [2,2,2,3,7,19,24001]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime24001 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw735 : intervalExcluded (runQ 76611193 1452 3) 190930770454560378103108706209635638085406208883163261510506033083791473090082734818335405408530802944509972354085915580762262262681112246584478243786816826710503470043473522753556216606088754545955796999418221431288122653650365335086027006928571167615575544217944940100584705199470648749557314945464144454727523381062863262345212210638653162895132278917105460458809320706795664948346627328113926150983995956267288416583291669485729938431079874570 :=
  replay_one_prime 76611193 1452 3 3 3 1482 24 190930770454560378103108706209635638085406208883163261510506033083791473090082734818335405408530802944509972354085915580762262262681112246584478243786816826710503470043473522753556216606088754545955796999418221431288122653650365335086027006928571167615575544217944940100584705199470648749557314945464144454727523381062863262345212210638653162895132278917105460458809320706795664948346627328113926150983995956267288416583291669485729938431079874570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76611193.2 (shared_lucas (76611193) 1451 (runP 76611193 1452) 3 1482 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 76611193 1452) 2 (runQ 76611193 1452 3) 3 1482 1479 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain735 : intervalExcluded (runQ 116063459 497 3) 190930770454560378103108706209635638085406208883163261510506033083791473090082734818335405408530802944509972354085915580762262262681112246584478243786816826710503470043473522753556216606088754545955796999418221431288122653650365335086027006928571167615575544217944940100584705199470648749557314945464144454727523381062863262345212210638653162895132278917105460458809320706795664948346627328113926150983995956267288416583291669485729938431079874570 :=
  intervalExcluded_join _ 80382676781423574964592991300186924039378512317988833369336204013312708061445153996390695894207881820577722237872962595760739417296270536257404915728283662088395141427516824470289049351787223322228116989809292908100909807591164127931881808123160355222996711864996700001812242988115864403046582006908295703541685617156647285525893985781826464154533800180079912437337409574636235218198949686569427803020340527119735179767354057976854307885149061130 _ _ midreplayChain734 rw735 (by decide +kernel)
private theorem smallPrime353 : IsPrimeNat 353 :=
  primeNatOfCompact 353 3 9 [2,2,2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4943 : IsPrimeNat 4943 :=
  primeNatOfCompact 4943 7 13 [2,7,353]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime353 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime683 : IsPrimeNat 683 :=
  primeNatOfCompact 683 5 10 [2,11,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94529933 : IsPrimeNat 94529933 :=
  primeNatOfCompact 94529933 2 27 [2,2,7,683,4943]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime683 (PrimeFactors.cons smallPrime4943 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw736 : intervalExcluded (runQ 94529933 1453 3) 471175874749998269483717166229575378695008631532716843050586984163178122997688441866034198026292435643985609373387355450609227312768094892742636372341191995593033081196818308081108844434965458879687382268452744519428912643230898141769041038197861460281192226085315564408383131256831154209077171307190692858880668219533036980057322254267826652920414393029261187229009587311580093844972630620765256988478564008740020641926164769055200472755569950730 :=
  replay_one_prime 94529933 1453 3 3 3 1483 24 471175874749998269483717166229575378695008631532716843050586984163178122997688441866034198026292435643985609373387355450609227312768094892742636372341191995593033081196818308081108844434965458879687382268452744519428912643230898141769041038197861460281192226085315564408383131256831154209077171307190692858880668219533036980057322254267826652920414393029261187229009587311580093844972630620765256988478564008740020641926164769055200472755569950730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94529933.2 (shared_lucas (94529933) 1452 (runP 94529933 1453) 3 1483 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 94529933 1453) 2 (runQ 94529933 1453 3) 3 1483 1480 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain736 : intervalExcluded (runQ 116063459 497 3) 471175874749998269483717166229575378695008631532716843050586984163178122997688441866034198026292435643985609373387355450609227312768094892742636372341191995593033081196818308081108844434965458879687382268452744519428912643230898141769041038197861460281192226085315564408383131256831154209077171307190692858880668219533036980057322254267826652920414393029261187229009587311580093844972630620765256988478564008740020641926164769055200472755569950730 :=
  intervalExcluded_join _ 190930770454560378103108706209635638085406208883163261510506033083791473090082734818335405408530802944509972354085915580762262262681112246584478243786816826710503470043473522753556216606088754545955796999418221431288122653650365335086027006928571167615575544217944940100584705199470648749557314945464144454727523381062863262345212210638653162895132278917105460458809320706795664948346627328113926150983995956267288416583291669485729938431079874570 _ _ midreplayChain735 rw736 (by decide +kernel)
private theorem smallPrime523 : IsPrimeNat 523 :=
  primeNatOfCompact 523 2 10 [2,3,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5231 : IsPrimeNat 5231 :=
  primeNatOfCompact 5231 7 13 [2,5,523]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime523 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116661763 : IsPrimeNat 116661763 :=
  primeNatOfCompact 116661763 5 27 [2,3,3,3,7,59,5231]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime5231 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw737 : intervalExcluded (runQ 116661763 1452 5) 1162979946921193361364585848287998393481403319196769960475393032539850409328887994722572359382469802359669535281035144048514916061038112876662080453717192325257894126926821662116682232001070164241168665681644701003335413389794883135952297064158775205863276362144623590396959830107619524989101883902739692116538979480897233489791705559381258241409832413218118343310564775279622044451463977552301011139487001751454922045559856638985823283511652515910 :=
  replay_one_prime 116661763 1452 5 3 3 1484 96 1162979946921193361364585848287998393481403319196769960475393032539850409328887994722572359382469802359669535281035144048514916061038112876662080453717192325257894126926821662116682232001070164241168665681644701003335413389794883135952297064158775205863276362144623590396959830107619524989101883902739692116538979480897233489791705559381258241409832413218118343310564775279622044451463977552301011139487001751454922045559856638985823283511652515910
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116661763.2 (shared_lucas (116661763) 1451 (runP 116661763 1452) 3 1484 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 116661763 1452) 4 (runQ 116661763 1452 5) 3 1484 1479 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain737 : intervalExcluded (runQ 116063459 497 3) 1162979946921193361364585848287998393481403319196769960475393032539850409328887994722572359382469802359669535281035144048514916061038112876662080453717192325257894126926821662116682232001070164241168665681644701003335413389794883135952297064158775205863276362144623590396959830107619524989101883902739692116538979480897233489791705559381258241409832413218118343310564775279622044451463977552301011139487001751454922045559856638985823283511652515910 :=
  intervalExcluded_join _ 471175874749998269483717166229575378695008631532716843050586984163178122997688441866034198026292435643985609373387355450609227312768094892742636372341191995593033081196818308081108844434965458879687382268452744519428912643230898141769041038197861460281192226085315564408383131256831154209077171307190692858880668219533036980057322254267826652920414393029261187229009587311580093844972630620765256988478564008740020641926164769055200472755569950730 _ _ midreplayChain736 rw737 (by decide +kernel)
private theorem smallPrime599 : IsPrimeNat 599 :=
  primeNatOfCompact 599 7 10 [2,13,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2948279 : IsPrimeNat 2948279 :=
  primeNatOfCompact 2948279 11 22 [2,23,107,599]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime599 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70758697 : IsPrimeNat 70758697 :=
  primeNatOfCompact 70758697 5 27 [2,2,2,3,2948279]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2948279 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw738 : intervalExcluded (runQ 70758697 1454 5) 2821522444548443998234733914298841757117536192139956911571113889146297764727891484565070275446438705261731443817854033427566845378238603662848144073193796511840774337870910288326456945432838261745833158405528154411676652114994662920266630786877456487016819573907988714758256836552573866382862343858223207010765655505412673478710376999513506730827346901921227806730615920244026023089044892765355136970202841606968279338634376416253413108922282147910 :=
  replay_one_prime 70758697 1454 5 3 3 1486 96 2821522444548443998234733914298841757117536192139956911571113889146297764727891484565070275446438705261731443817854033427566845378238603662848144073193796511840774337870910288326456945432838261745833158405528154411676652114994662920266630786877456487016819573907988714758256836552573866382862343858223207010765655505412673478710376999513506730827346901921227806730615920244026023089044892765355136970202841606968279338634376416253413108922282147910
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70758697.2 (shared_lucas (70758697) 1453 (runP 70758697 1454) 3 1486 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 70758697 1454) 4 (runQ 70758697 1454 5) 3 1486 1481 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain738 : intervalExcluded (runQ 116063459 497 3) 2821522444548443998234733914298841757117536192139956911571113889146297764727891484565070275446438705261731443817854033427566845378238603662848144073193796511840774337870910288326456945432838261745833158405528154411676652114994662920266630786877456487016819573907988714758256836552573866382862343858223207010765655505412673478710376999513506730827346901921227806730615920244026023089044892765355136970202841606968279338634376416253413108922282147910 :=
  intervalExcluded_join _ 1162979946921193361364585848287998393481403319196769960475393032539850409328887994722572359382469802359669535281035144048514916061038112876662080453717192325257894126926821662116682232001070164241168665681644701003335413389794883135952297064158775205863276362144623590396959830107619524989101883902739692116538979480897233489791705559381258241409832413218118343310564775279622044451463977552301011139487001751454922045559856638985823283511652515910 _ _ midreplayChain737 rw738 (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2609 : IsPrimeNat 2609 :=
  primeNatOfCompact 2609 3 12 [2,2,2,2,163]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime163 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime20873 : IsPrimeNat 20873 :=
  primeNatOfCompact 20873 3 15 [2,2,2,2609]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2609 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87958823 : IsPrimeNat 87958823 :=
  primeNatOfCompact 87958823 5 27 [2,7,7,43,20873]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime20873 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw739 : intervalExcluded (runQ 87958823 1457 3) 7014764369970348678584097522878607875419479703548878555875901968298280738352099679112696163428632611944954405825451171496033497431216332074278065929126767048381913368691048533575619479834335531999109869638295152761598642117883861025547027531875125338492715062978285132848588234316066473287257936272924645855259188480521875310131285169467708673215145544743076221284754703997062064958126997782388588215603461974557232136750572920035774169034648453130 :=
  replay_one_prime 87958823 1457 3 3 3 1487 24 7014764369970348678584097522878607875419479703548878555875901968298280738352099679112696163428632611944954405825451171496033497431216332074278065929126767048381913368691048533575619479834335531999109869638295152761598642117883861025547027531875125338492715062978285132848588234316066473287257936272924645855259188480521875310131285169467708673215145544743076221284754703997062064958126997782388588215603461974557232136750572920035774169034648453130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87958823.2 (shared_lucas (87958823) 1456 (runP 87958823 1457) 3 1487 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 87958823 1457) 2 (runQ 87958823 1457 3) 3 1487 1484 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain739 : intervalExcluded (runQ 116063459 497 3) 7014764369970348678584097522878607875419479703548878555875901968298280738352099679112696163428632611944954405825451171496033497431216332074278065929126767048381913368691048533575619479834335531999109869638295152761598642117883861025547027531875125338492715062978285132848588234316066473287257936272924645855259188480521875310131285169467708673215145544743076221284754703997062064958126997782388588215603461974557232136750572920035774169034648453130 :=
  intervalExcluded_join _ 2821522444548443998234733914298841757117536192139956911571113889146297764727891484565070275446438705261731443817854033427566845378238603662848144073193796511840774337870910288326456945432838261745833158405528154411676652114994662920266630786877456487016819573907988714758256836552573866382862343858223207010765655505412673478710376999513506730827346901921227806730615920244026023089044892765355136970202841606968279338634376416253413108922282147910 _ _ midreplayChain738 rw739 (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127207 : IsPrimeNat 127207 :=
  primeNatOfCompact 127207 3 17 [2,3,3,37,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime191 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109143607 : IsPrimeNat 109143607 :=
  primeNatOfCompact 109143607 5 27 [2,3,11,13,127207]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime127207 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw740 : intervalExcluded (runQ 109143607 1460 1) 17408525022979135085251244357527073473047465696729827919440144968708233207767488998844430166412355252764207845353536694310988724859771824820723215827676587166455047690223456163493768380429172919029322890362535167234261124368341395368942618364894642872158279453027292147225960600928383794911409360359520324364517423127797121927199323868654131368262744302143270540738097473279210913779468934049990450497243591392543270919877470115970673273922031452155 :=
  replay_one_prime 109143607 1460 1 3 2 1488 6 17408525022979135085251244357527073473047465696729827919440144968708233207767488998844430166412355252764207845353536694310988724859771824820723215827676587166455047690223456163493768380429172919029322890362535167234261124368341395368942618364894642872158279453027292147225960600928383794911409360359520324364517423127797121927199323868654131368262744302143270540738097473279210913779468934049990450497243591392543270919877470115970673273922031452155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109143607.2 (shared_lucas (109143607) 1459 (runP 109143607 1460) 3 1488 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 109143607 1460) 0 (runQ 109143607 1460 1) 2 1488 1487 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain740 : intervalExcluded (runQ 116063459 497 3) 17408525022979135085251244357527073473047465696729827919440144968708233207767488998844430166412355252764207845353536694310988724859771824820723215827676587166455047690223456163493768380429172919029322890362535167234261124368341395368942618364894642872158279453027292147225960600928383794911409360359520324364517423127797121927199323868654131368262744302143270540738097473279210913779468934049990450497243591392543270919877470115970673273922031452155 :=
  intervalExcluded_join _ 7014764369970348678584097522878607875419479703548878555875901968298280738352099679112696163428632611944954405825451171496033497431216332074278065929126767048381913368691048533575619479834335531999109869638295152761598642117883861025547027531875125338492715062978285132848588234316066473287257936272924645855259188480521875310131285169467708673215145544743076221284754703997062064958126997782388588215603461974557232136750572920035774169034648453130 _ _ midreplayChain739 rw740 (by decide +kernel)
private theorem smallPrime26251 : IsPrimeNat 26251 :=
  primeNatOfCompact 26251 2 15 [2,3,5,5,5,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime945037 : IsPrimeNat 945037 :=
  primeNatOfCompact 945037 5 20 [2,2,3,3,26251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime26251 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3780149 : IsPrimeNat 3780149 :=
  primeNatOfCompact 3780149 2 22 [2,2,945037]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime945037 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68042683 : IsPrimeNat 68042683 :=
  primeNatOfCompact 68042683 5 27 [2,3,3,3780149]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3780149 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw741 : intervalExcluded (runQ 68042683 1458 5) 43411530265300358058348883235085068216383127317973349287128299565172304838567279223394510981438725430696820132305274470904026810189905991602714819762303829562421151931904058362190747622440794608581953320768727588798593267111600180150418910989170607614185788624257192816509550267638104511590643699000184498677674651887272446680446347052069360226698689599319941038293922332892601531720927514807583970583311876907434453654599892339748887312256372572230 :=
  replay_one_prime 68042683 1458 5 3 3 1490 96 43411530265300358058348883235085068216383127317973349287128299565172304838567279223394510981438725430696820132305274470904026810189905991602714819762303829562421151931904058362190747622440794608581953320768727588798593267111600180150418910989170607614185788624257192816509550267638104511590643699000184498677674651887272446680446347052069360226698689599319941038293922332892601531720927514807583970583311876907434453654599892339748887312256372572230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68042683.2 (shared_lucas (68042683) 1457 (runP 68042683 1458) 3 1490 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 68042683 1458) 4 (runQ 68042683 1458 5) 3 1490 1485 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain741 : intervalExcluded (runQ 116063459 497 3) 43411530265300358058348883235085068216383127317973349287128299565172304838567279223394510981438725430696820132305274470904026810189905991602714819762303829562421151931904058362190747622440794608581953320768727588798593267111600180150418910989170607614185788624257192816509550267638104511590643699000184498677674651887272446680446347052069360226698689599319941038293922332892601531720927514807583970583311876907434453654599892339748887312256372572230 :=
  intervalExcluded_join _ 17408525022979135085251244357527073473047465696729827919440144968708233207767488998844430166412355252764207845353536694310988724859771824820723215827676587166455047690223456163493768380429172919029322890362535167234261124368341395368942618364894642872158279453027292147225960600928383794911409360359520324364517423127797121927199323868654131368262744302143270540738097473279210913779468934049990450497243591392543270919877470115970673273922031452155 _ _ midreplayChain740 rw741 (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1423 : IsPrimeNat 1423 :=
  primeNatOfCompact 1423 3 11 [2,3,3,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime79 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8539 : IsPrimeNat 8539 :=
  primeNatOfCompact 8539 2 14 [2,3,1423]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1423 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4931 : IsPrimeNat 4931 :=
  primeNatOfCompact 4931 6 13 [2,5,17,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84211619 : IsPrimeNat 84211619 :=
  primeNatOfCompact 84211619 2 27 [2,4931,8539]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4931 (PrimeFactors.cons smallPrime8539 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw742 : intervalExcluded (runQ 84211619 1461 3) 107454764736671029664519722835399397675928372069915689312885265476676038903912246488784530893945907977069379274571561660324196543087452357240675526198071897234021379316586281800515457161092252803586759896706626774922905492893844437355841480343006119685324948954187502555519133688472810133376203614573934949988681122132959343447746248568435730995043322331578063546355813086122513073392451682235784842325193659288942750203848479377450529221890550005770 :=
  replay_one_prime 84211619 1461 3 3 3 1491 24 107454764736671029664519722835399397675928372069915689312885265476676038903912246488784530893945907977069379274571561660324196543087452357240675526198071897234021379316586281800515457161092252803586759896706626774922905492893844437355841480343006119685324948954187502555519133688472810133376203614573934949988681122132959343447746248568435730995043322331578063546355813086122513073392451682235784842325193659288942750203848479377450529221890550005770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime84211619.2 (shared_lucas (84211619) 1460 (runP 84211619 1461) 3 1491 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 84211619 1461) 2 (runQ 84211619 1461 3) 3 1491 1488 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain742 : intervalExcluded (runQ 116063459 497 3) 107454764736671029664519722835399397675928372069915689312885265476676038903912246488784530893945907977069379274571561660324196543087452357240675526198071897234021379316586281800515457161092252803586759896706626774922905492893844437355841480343006119685324948954187502555519133688472810133376203614573934949988681122132959343447746248568435730995043322331578063546355813086122513073392451682235784842325193659288942750203848479377450529221890550005770 :=
  intervalExcluded_join _ 43411530265300358058348883235085068216383127317973349287128299565172304838567279223394510981438725430696820132305274470904026810189905991602714819762303829562421151931904058362190747622440794608581953320768727588798593267111600180150418910989170607614185788624257192816509550267638104511590643699000184498677674651887272446680446347052069360226698689599319941038293922332892601531720927514807583970583311876907434453654599892339748887312256372572230 _ _ midreplayChain741 rw742 (by decide +kernel)
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime66821 : IsPrimeNat 66821 :=
  primeNatOfCompact 66821 2 17 [2,2,5,13,257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime257 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1202779 : IsPrimeNat 1202779 :=
  primeNatOfCompact 1202779 2 21 [2,3,3,66821]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime66821 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101033437 : IsPrimeNat 101033437 :=
  primeNatOfCompact 101033437 5 27 [2,2,3,7,1202779]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1202779 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw743 : intervalExcluded (runQ 101033437 1464 1) 257839104206564988741883339218256483465277056270308409377688529127222302803796397956749486282837943657371949482803117156552473145342186170907776624353338855785778760145566686168487628972230375355193118423671096591711092788116190466529134341573977984768152671537905450449311071808485128134715620778938543827587011831849703624621900058630279786356717754566817802039709903238424486266729360548517970828054437169497213018771845782913339957631180037160955 :=
  replay_one_prime 101033437 1464 1 3 2 1492 6 257839104206564988741883339218256483465277056270308409377688529127222302803796397956749486282837943657371949482803117156552473145342186170907776624353338855785778760145566686168487628972230375355193118423671096591711092788116190466529134341573977984768152671537905450449311071808485128134715620778938543827587011831849703624621900058630279786356717754566817802039709903238424486266729360548517970828054437169497213018771845782913339957631180037160955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101033437.2 (shared_lucas (101033437) 1463 (runP 101033437 1464) 3 1492 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 101033437 1464) 0 (runQ 101033437 1464 1) 2 1492 1491 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain743 : intervalExcluded (runQ 116063459 497 3) 257839104206564988741883339218256483465277056270308409377688529127222302803796397956749486282837943657371949482803117156552473145342186170907776624353338855785778760145566686168487628972230375355193118423671096591711092788116190466529134341573977984768152671537905450449311071808485128134715620778938543827587011831849703624621900058630279786356717754566817802039709903238424486266729360548517970828054437169497213018771845782913339957631180037160955 :=
  intervalExcluded_join _ 107454764736671029664519722835399397675928372069915689312885265476676038903912246488784530893945907977069379274571561660324196543087452357240675526198071897234021379316586281800515457161092252803586759896706626774922905492893844437355841480343006119685324948954187502555519133688472810133376203614573934949988681122132959343447746248568435730995043322331578063546355813086122513073392451682235784842325193659288942750203848479377450529221890550005770 _ _ midreplayChain742 rw743 (by decide +kernel)
private theorem smallPrime5279 : IsPrimeNat 5279 :=
  primeNatOfCompact 5279 7 13 [2,7,13,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2381 : IsPrimeNat 2381 :=
  primeNatOfCompact 2381 3 12 [2,2,5,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125692991 : IsPrimeNat 125692991 :=
  primeNatOfCompact 125692991 7 27 [2,5,2381,5279]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2381 (PrimeFactors.cons smallPrime5279 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw744 : intervalExcluded (runQ 125692991 1463 3) 641541437504176667192835256696458999249777434500033260615178713407348316999586095724134012556721654566389927524576380778385191391345760083371916350323796301619080574819361478803805121110902954225874953403563323909530526224043100409693719199778365268790401554492101579048057179427129157929580428113645888912479535461068761048726232335782365386896950709779520593571750677161624419577127463551707626666781788659840972657271323810257279341580278887874570 :=
  replay_one_prime 125692991 1463 3 3 3 1493 24 641541437504176667192835256696458999249777434500033260615178713407348316999586095724134012556721654566389927524576380778385191391345760083371916350323796301619080574819361478803805121110902954225874953403563323909530526224043100409693719199778365268790401554492101579048057179427129157929580428113645888912479535461068761048726232335782365386896950709779520593571750677161624419577127463551707626666781788659840972657271323810257279341580278887874570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125692991.2 (shared_lucas (125692991) 1462 (runP 125692991 1463) 3 1493 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 125692991 1463) 2 (runQ 125692991 1463 3) 3 1493 1490 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain744 : intervalExcluded (runQ 116063459 497 3) 641541437504176667192835256696458999249777434500033260615178713407348316999586095724134012556721654566389927524576380778385191391345760083371916350323796301619080574819361478803805121110902954225874953403563323909530526224043100409693719199778365268790401554492101579048057179427129157929580428113645888912479535461068761048726232335782365386896950709779520593571750677161624419577127463551707626666781788659840972657271323810257279341580278887874570 :=
  intervalExcluded_join _ 257839104206564988741883339218256483465277056270308409377688529127222302803796397956749486282837943657371949482803117156552473145342186170907776624353338855785778760145566686168487628972230375355193118423671096591711092788116190466529134341573977984768152671537905450449311071808485128134715620778938543827587011831849703624621900058630279786356717754566817802039709903238424486266729360548517970828054437169497213018771845782913339957631180037160955 _ _ midreplayChain743 rw744 (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10459 : IsPrimeNat 10459 :=
  primeNatOfCompact 10459 2 14 [2,3,3,7,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1255081 : IsPrimeNat 1255081 :=
  primeNatOfCompact 1255081 17 21 [2,2,2,3,5,10459]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime10459 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72794699 : IsPrimeNat 72794699 :=
  primeNatOfCompact 72794699 2 27 [2,29,1255081]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime1255081 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw745 : intervalExcluded (runQ 72794699 1465 3) 1486186794270616146961627079677226145926586285512837758677267510443607316947098600361050282580315819549312190073775959115236130020659809430273595948560069011761337849004560587526089624072251607763342834117183755820840571382085228836679714983897136044877836513521573603868748064438592585822300002736795093879861133308485806622103548042303940968265511986622597213025408089685020669900892118761977034000654932435325275773039601805615772552639934743183370 :=
  replay_one_prime 72794699 1465 3 3 3 1495 24 1486186794270616146961627079677226145926586285512837758677267510443607316947098600361050282580315819549312190073775959115236130020659809430273595948560069011761337849004560587526089624072251607763342834117183755820840571382085228836679714983897136044877836513521573603868748064438592585822300002736795093879861133308485806622103548042303940968265511986622597213025408089685020669900892118761977034000654932435325275773039601805615772552639934743183370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72794699.2 (shared_lucas (72794699) 1464 (runP 72794699 1465) 3 1495 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 72794699 1465) 2 (runQ 72794699 1465 3) 3 1495 1492 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain745 : intervalExcluded (runQ 116063459 497 3) 1486186794270616146961627079677226145926586285512837758677267510443607316947098600361050282580315819549312190073775959115236130020659809430273595948560069011761337849004560587526089624072251607763342834117183755820840571382085228836679714983897136044877836513521573603868748064438592585822300002736795093879861133308485806622103548042303940968265511986622597213025408089685020669900892118761977034000654932435325275773039601805615772552639934743183370 :=
  intervalExcluded_join _ 641541437504176667192835256696458999249777434500033260615178713407348316999586095724134012556721654566389927524576380778385191391345760083371916350323796301619080574819361478803805121110902954225874953403563323909530526224043100409693719199778365268790401554492101579048057179427129157929580428113645888912479535461068761048726232335782365386896950709779520593571750677161624419577127463551707626666781788659840972657271323810257279341580278887874570 _ _ midreplayChain744 rw745 (by decide +kernel)
private theorem smallPrime455999 : IsPrimeNat 455999 :=
  primeNatOfCompact 455999 11 19 [2,23,23,431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime431 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90287803 : IsPrimeNat 90287803 :=
  primeNatOfCompact 90287803 2 27 [2,3,3,11,455999]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime455999 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw746 : intervalExcluded (runQ 90287803 1468 1) 3686656922705509624141462122931855184946059740116099649685059335467074602283284387259413952290836078414222107103695538674663494543406761084569761518079486656035554312199780163336339568862823676986973142872229360007441113352310141990313258402572769522245823482257758186378421953462928749413042168194121285880759192960281482490712149005371225953317996354166384904427919390011832545524771718419605975330028754173403718309677254906264016997324532052131835 :=
  replay_one_prime 90287803 1468 1 3 2 1496 6 3686656922705509624141462122931855184946059740116099649685059335467074602283284387259413952290836078414222107103695538674663494543406761084569761518079486656035554312199780163336339568862823676986973142872229360007441113352310141990313258402572769522245823482257758186378421953462928749413042168194121285880759192960281482490712149005371225953317996354166384904427919390011832545524771718419605975330028754173403718309677254906264016997324532052131835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90287803.2 (shared_lucas (90287803) 1467 (runP 90287803 1468) 3 1496 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 90287803 1468) 0 (runQ 90287803 1468 1) 2 1496 1495 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain746 : intervalExcluded (runQ 116063459 497 3) 3686656922705509624141462122931855184946059740116099649685059335467074602283284387259413952290836078414222107103695538674663494543406761084569761518079486656035554312199780163336339568862823676986973142872229360007441113352310141990313258402572769522245823482257758186378421953462928749413042168194121285880759192960281482490712149005371225953317996354166384904427919390011832545524771718419605975330028754173403718309677254906264016997324532052131835 :=
  intervalExcluded_join _ 1486186794270616146961627079677226145926586285512837758677267510443607316947098600361050282580315819549312190073775959115236130020659809430273595948560069011761337849004560587526089624072251607763342834117183755820840571382085228836679714983897136044877836513521573603868748064438592585822300002736795093879861133308485806622103548042303940968265511986622597213025408089685020669900892118761977034000654932435325275773039601805615772552639934743183370 _ _ midreplayChain745 rw746 (by decide +kernel)
private theorem smallPrime937 : IsPrimeNat 937 :=
  primeNatOfCompact 937 5 10 [2,2,2,3,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9371 : IsPrimeNat 9371 :=
  primeNatOfCompact 9371 2 14 [2,5,937]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime937 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112245839 : IsPrimeNat 112245839 :=
  primeNatOfCompact 112245839 17 27 [2,53,113,9371]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime113 (PrimeFactors.cons smallPrime9371 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw747 : intervalExcluded (runQ 112245839 1465 5) 9166507227875244182967506046751568981266952420438307986882914204353477193566855796093162876566857377913474092269188690727019949476378638124799267418806184671389450191914233643479938792970871592311705546587732438554702101042909516270139867335581978300615236390499471603914525280063917224236537812562085680641596065213585686171448758645747726602423880766538244799121906354421900464228456125297022162569010111062696959131664446329931650754088076669091910 :=
  replay_one_prime 112245839 1465 5 3 3 1497 96 9166507227875244182967506046751568981266952420438307986882914204353477193566855796093162876566857377913474092269188690727019949476378638124799267418806184671389450191914233643479938792970871592311705546587732438554702101042909516270139867335581978300615236390499471603914525280063917224236537812562085680641596065213585686171448758645747726602423880766538244799121906354421900464228456125297022162569010111062696959131664446329931650754088076669091910
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112245839.2 (shared_lucas (112245839) 1464 (runP 112245839 1465) 3 1497 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 112245839 1465) 4 (runQ 112245839 1465 5) 3 1497 1492 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain747 : intervalExcluded (runQ 116063459 497 3) 9166507227875244182967506046751568981266952420438307986882914204353477193566855796093162876566857377913474092269188690727019949476378638124799267418806184671389450191914233643479938792970871592311705546587732438554702101042909516270139867335581978300615236390499471603914525280063917224236537812562085680641596065213585686171448758645747726602423880766538244799121906354421900464228456125297022162569010111062696959131664446329931650754088076669091910 :=
  intervalExcluded_join _ 3686656922705509624141462122931855184946059740116099649685059335467074602283284387259413952290836078414222107103695538674663494543406761084569761518079486656035554312199780163336339568862823676986973142872229360007441113352310141990313258402572769522245823482257758186378421953462928749413042168194121285880759192960281482490712149005371225953317996354166384904427919390011832545524771718419605975330028754173403718309677254906264016997324532052131835 _ _ midreplayChain746 rw747 (by decide +kernel)
private theorem smallPrime1511 : IsPrimeNat 1511 :=
  primeNatOfCompact 1511 11 11 [2,5,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime151 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3023 : IsPrimeNat 3023 :=
  primeNatOfCompact 3023 5 12 [2,1511]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1511 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6047 : IsPrimeNat 6047 :=
  primeNatOfCompact 6047 5 13 [2,3023]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3023 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84659 : IsPrimeNat 84659 :=
  primeNatOfCompact 84659 2 17 [2,7,6047]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime6047 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65187431 : IsPrimeNat 65187431 :=
  primeNatOfCompact 65187431 11 26 [2,5,7,11,84659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime84659 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw748 : intervalExcluded (runQ 65187431 1467 5) 21294011885041680940541436931651450424209658354911675314812476025065381503031504128888844586496022617268708423484112269061410919370112903789130985379831363392970227021541381629379672949872537437532252248941008629629340039492767019402941786101751319452112714120453885536608174725903996482030156550757552572542562730756803098238286414314399070821765469995584921119574619815255305148576971371003854734532765329615537719747640569920302265039801233639997510 :=
  replay_one_prime 65187431 1467 5 3 3 1498 96 21294011885041680940541436931651450424209658354911675314812476025065381503031504128888844586496022617268708423484112269061410919370112903789130985379831363392970227021541381629379672949872537437532252248941008629629340039492767019402941786101751319452112714120453885536608174725903996482030156550757552572542562730756803098238286414314399070821765469995584921119574619815255305148576971371003854734532765329615537719747640569920302265039801233639997510
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime65187431.2 (shared_lucas (65187431) 1466 (runP 65187431 1467) 3 1498 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 65187431 1467) 4 (runQ 65187431 1467 5) 3 1498 1493 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain748 : intervalExcluded (runQ 116063459 497 3) 21294011885041680940541436931651450424209658354911675314812476025065381503031504128888844586496022617268708423484112269061410919370112903789130985379831363392970227021541381629379672949872537437532252248941008629629340039492767019402941786101751319452112714120453885536608174725903996482030156550757552572542562730756803098238286414314399070821765469995584921119574619815255305148576971371003854734532765329615537719747640569920302265039801233639997510 :=
  intervalExcluded_join _ 9166507227875244182967506046751568981266952420438307986882914204353477193566855796093162876566857377913474092269188690727019949476378638124799267418806184671389450191914233643479938792970871592311705546587732438554702101042909516270139867335581978300615236390499471603914525280063917224236537812562085680641596065213585686171448758645747726602423880766538244799121906354421900464228456125297022162569010111062696959131664446329931650754088076669091910 _ _ midreplayChain747 rw748 (by decide +kernel)
private theorem smallPrime42433 : IsPrimeNat 42433 :=
  primeNatOfCompact 42433 10 16 [2,2,2,2,2,2,3,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime169733 : IsPrimeNat 169733 :=
  primeNatOfCompact 169733 2 18 [2,2,42433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime42433 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3394661 : IsPrimeNat 3394661 :=
  primeNatOfCompact 3394661 2 22 [2,2,5,169733]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime169733 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6789323 : IsPrimeNat 6789323 :=
  primeNatOfCompact 6789323 2 23 [2,3394661]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3394661 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13578647 : IsPrimeNat 13578647 :=
  primeNatOfCompact 13578647 5 24 [2,6789323]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime6789323 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81471883 : IsPrimeNat 81471883 :=
  primeNatOfCompact 81471883 2 27 [2,3,13578647]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13578647 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw749 : intervalExcluded (runQ 81471883 1472 1) 53226924831528497563007872065011611386910143857681290940346773710239688051684284036376548299815261461660300502997642203259575921555929154327260919748174503090405675240751792282385543837439466974047419170490358148188166061177348558222986362297140060435826997006035315898058121913483826985492725337649918572693459367048189503700711165240190131539302115615518126800186754877883186904363837502133674986543019822360955567810811935159714622346681416249507835 :=
  replay_one_prime 81471883 1472 1 3 2 1500 6 53226924831528497563007872065011611386910143857681290940346773710239688051684284036376548299815261461660300502997642203259575921555929154327260919748174503090405675240751792282385543837439466974047419170490358148188166061177348558222986362297140060435826997006035315898058121913483826985492725337649918572693459367048189503700711165240190131539302115615518126800186754877883186904363837502133674986543019822360955567810811935159714622346681416249507835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81471883.2 (shared_lucas (81471883) 1471 (runP 81471883 1472) 3 1500 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 81471883 1472) 0 (runQ 81471883 1472 1) 2 1500 1499 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain749 : intervalExcluded (runQ 116063459 497 3) 53226924831528497563007872065011611386910143857681290940346773710239688051684284036376548299815261461660300502997642203259575921555929154327260919748174503090405675240751792282385543837439466974047419170490358148188166061177348558222986362297140060435826997006035315898058121913483826985492725337649918572693459367048189503700711165240190131539302115615518126800186754877883186904363837502133674986543019822360955567810811935159714622346681416249507835 :=
  intervalExcluded_join _ 21294011885041680940541436931651450424209658354911675314812476025065381503031504128888844586496022617268708423484112269061410919370112903789130985379831363392970227021541381629379672949872537437532252248941008629629340039492767019402941786101751319452112714120453885536608174725903996482030156550757552572542562730756803098238286414314399070821765469995584921119574619815255305148576971371003854734532765329615537719747640569920302265039801233639997510 _ _ midreplayChain748 rw749 (by decide +kernel)
private theorem smallPrime1289 : IsPrimeNat 1289 :=
  primeNatOfCompact 1289 6 11 [2,2,2,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2579 : IsPrimeNat 2579 :=
  primeNatOfCompact 2579 2 12 [2,1289]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1289 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98651909 : IsPrimeNat 98651909 :=
  primeNatOfCompact 98651909 2 27 [2,2,73,131,2579]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime131 (PrimeFactors.cons smallPrime2579 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw750 : intervalExcluded (runQ 98651909 1469 5) 128901838314692927190416707595703110740298546997493200564656504833849441625478210328998335109242040975704930107835549249561917875199390232410361755705418371022427932515913469284337050944718906004228019565770200681687140412457540052857137285548647309461834955953642766173981350589869449138534644158692982237584100968262525355743593679025663369025440647620960797799223197657484810241081404738154354689654545387167476019394704507897284450629775711157616710 :=
  replay_one_prime 98651909 1469 5 3 3 1501 96 128901838314692927190416707595703110740298546997493200564656504833849441625478210328998335109242040975704930107835549249561917875199390232410361755705418371022427932515913469284337050944718906004228019565770200681687140412457540052857137285548647309461834955953642766173981350589869449138534644158692982237584100968262525355743593679025663369025440647620960797799223197657484810241081404738154354689654545387167476019394704507897284450629775711157616710
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98651909.2 (shared_lucas (98651909) 1468 (runP 98651909 1469) 3 1501 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 98651909 1469) 4 (runQ 98651909 1469 5) 3 1501 1496 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain750 : intervalExcluded (runQ 116063459 497 3) 128901838314692927190416707595703110740298546997493200564656504833849441625478210328998335109242040975704930107835549249561917875199390232410361755705418371022427932515913469284337050944718906004228019565770200681687140412457540052857137285548647309461834955953642766173981350589869449138534644158692982237584100968262525355743593679025663369025440647620960797799223197657484810241081404738154354689654545387167476019394704507897284450629775711157616710 :=
  intervalExcluded_join _ 53226924831528497563007872065011611386910143857681290940346773710239688051684284036376548299815261461660300502997642203259575921555929154327260919748174503090405675240751792282385543837439466974047419170490358148188166061177348558222986362297140060435826997006035315898058121913483826985492725337649918572693459367048189503700711165240190131539302115615518126800186754877883186904363837502133674986543019822360955567810811935159714622346681416249507835 _ _ midreplayChain749 rw750 (by decide +kernel)
private theorem smallPrime70237 : IsPrimeNat 70237 :=
  primeNatOfCompact 70237 2 17 [2,2,3,3,1951]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1951 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime280949 : IsPrimeNat 280949 :=
  primeNatOfCompact 280949 2 19 [2,2,70237]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime70237 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123055663 : IsPrimeNat 123055663 :=
  primeNatOfCompact 123055663 6 27 [2,3,73,280949]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime280949 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw751 : intervalExcluded (runQ 123055663 1470 5) 321577176488968719233349152918396789327408930702257066986423558607305772084005366061154239858935862654995091210822185060280876342376957393596532509435256652530562933261940020104714472772486568445116652549375889938998808873106673496878607244289801090802860666415513720199641518269490885314488125828706308008558355680851285213453675350065698168906985119976678883531637516973378391220903025749353223619273283876979723800442953859278872626212186480401449030 :=
  replay_one_prime 123055663 1470 5 3 3 1502 96 321577176488968719233349152918396789327408930702257066986423558607305772084005366061154239858935862654995091210822185060280876342376957393596532509435256652530562933261940020104714472772486568445116652549375889938998808873106673496878607244289801090802860666415513720199641518269490885314488125828706308008558355680851285213453675350065698168906985119976678883531637516973378391220903025749353223619273283876979723800442953859278872626212186480401449030
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123055663.2 (shared_lucas (123055663) 1469 (runP 123055663 1470) 3 1502 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 123055663 1470) 4 (runQ 123055663 1470 5) 3 1502 1497 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain751 : intervalExcluded (runQ 116063459 497 3) 321577176488968719233349152918396789327408930702257066986423558607305772084005366061154239858935862654995091210822185060280876342376957393596532509435256652530562933261940020104714472772486568445116652549375889938998808873106673496878607244289801090802860666415513720199641518269490885314488125828706308008558355680851285213453675350065698168906985119976678883531637516973378391220903025749353223619273283876979723800442953859278872626212186480401449030 :=
  intervalExcluded_join _ 128901838314692927190416707595703110740298546997493200564656504833849441625478210328998335109242040975704930107835549249561917875199390232410361755705418371022427932515913469284337050944718906004228019565770200681687140412457540052857137285548647309461834955953642766173981350589869449138534644158692982237584100968262525355743593679025663369025440647620960797799223197657484810241081404738154354689654545387167476019394704507897284450629775711157616710 _ _ midreplayChain750 rw751 (by decide +kernel)
private theorem smallPrime757 : IsPrimeNat 757 :=
  primeNatOfCompact 757 2 10 [2,2,3,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76364647 : IsPrimeNat 76364647 :=
  primeNatOfCompact 76364647 3 27 [2,3,17,23,43,757]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime757 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw752 : intervalExcluded (runQ 76364647 1472 5) 798244533153644319101245058193295521000799464799123402347556775035398961078533187875013080523761574379203756824982162483559097730797403197804533888279405511793409950091694948503732778200123893901662113534904603472088743222333747124937775324060735863878947249457522668150669151055444634896920419326032632167341435085962782706610083242097309003231433388685955271257938362922104584264834966029357605427646729912668806934251359568916995966570236354714665030 :=
  replay_one_prime 76364647 1472 5 3 3 1504 96 798244533153644319101245058193295521000799464799123402347556775035398961078533187875013080523761574379203756824982162483559097730797403197804533888279405511793409950091694948503732778200123893901662113534904603472088743222333747124937775324060735863878947249457522668150669151055444634896920419326032632167341435085962782706610083242097309003231433388685955271257938362922104584264834966029357605427646729912668806934251359568916995966570236354714665030
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76364647.2 (shared_lucas (76364647) 1471 (runP 76364647 1472) 3 1504 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 76364647 1472) 4 (runQ 76364647 1472 5) 3 1504 1499 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain752 : intervalExcluded (runQ 116063459 497 3) 798244533153644319101245058193295521000799464799123402347556775035398961078533187875013080523761574379203756824982162483559097730797403197804533888279405511793409950091694948503732778200123893901662113534904603472088743222333747124937775324060735863878947249457522668150669151055444634896920419326032632167341435085962782706610083242097309003231433388685955271257938362922104584264834966029357605427646729912668806934251359568916995966570236354714665030 :=
  intervalExcluded_join _ 321577176488968719233349152918396789327408930702257066986423558607305772084005366061154239858935862654995091210822185060280876342376957393596532509435256652530562933261940020104714472772486568445116652549375889938998808873106673496878607244289801090802860666415513720199641518269490885314488125828706308008558355680851285213453675350065698168906985119976678883531637516973378391220903025749353223619273283876979723800442953859278872626212186480401449030 _ _ midreplayChain751 rw752 (by decide +kernel)
private theorem smallPrime311 : IsPrimeNat 311 :=
  primeNatOfCompact 311 17 9 [2,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime18661 : IsPrimeNat 18661 :=
  primeNatOfCompact 18661 10 15 [2,2,3,5,311]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime311 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime559831 : IsPrimeNat 559831 :=
  primeNatOfCompact 559831 29 20 [2,3,5,18661]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime18661 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3358987 : IsPrimeNat 3358987 :=
  primeNatOfCompact 3358987 2 22 [2,3,559831]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime559831 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94051637 : IsPrimeNat 94051637 :=
  primeNatOfCompact 94051637 3 27 [2,2,7,3358987]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime3358987 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw753 : intervalExcluded (runQ 94051637 1475 3) 1966255538885710313758733578935805364880245382999843688291975150294874151321234599001643564715819179208970142582849754478108665331078688443424644343989521794581018926682453204069856262159623832852016949645236613098881478738011946220204260025352246974242522423972636681059448786613649786790023181704481807419533279784925488744339224134055624588921483525285499510541524595220718813387880129660010681352858476671367794864639176212842515667710164485873336330 :=
  replay_one_prime 94051637 1475 3 3 3 1505 24 1966255538885710313758733578935805364880245382999843688291975150294874151321234599001643564715819179208970142582849754478108665331078688443424644343989521794581018926682453204069856262159623832852016949645236613098881478738011946220204260025352246974242522423972636681059448786613649786790023181704481807419533279784925488744339224134055624588921483525285499510541524595220718813387880129660010681352858476671367794864639176212842515667710164485873336330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94051637.2 (shared_lucas (94051637) 1474 (runP 94051637 1475) 3 1505 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 94051637 1475) 2 (runQ 94051637 1475 3) 3 1505 1502 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain753 : intervalExcluded (runQ 116063459 497 3) 1966255538885710313758733578935805364880245382999843688291975150294874151321234599001643564715819179208970142582849754478108665331078688443424644343989521794581018926682453204069856262159623832852016949645236613098881478738011946220204260025352246974242522423972636681059448786613649786790023181704481807419533279784925488744339224134055624588921483525285499510541524595220718813387880129660010681352858476671367794864639176212842515667710164485873336330 :=
  intervalExcluded_join _ 798244533153644319101245058193295521000799464799123402347556775035398961078533187875013080523761574379203756824982162483559097730797403197804533888279405511793409950091694948503732778200123893901662113534904603472088743222333747124937775324060735863878947249457522668150669151055444634896920419326032632167341435085962782706610083242097309003231433388685955271257938362922104584264834966029357605427646729912668806934251359568916995966570236354714665030 _ _ midreplayChain752 rw753 (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5381 : IsPrimeNat 5381 :=
  primeNatOfCompact 5381 3 13 [2,2,5,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime269 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3637 : IsPrimeNat 3637 :=
  primeNatOfCompact 3637 2 12 [2,2,3,3,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117424183 : IsPrimeNat 117424183 :=
  primeNatOfCompact 117424183 5 27 [2,3,3637,5381]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3637 (PrimeFactors.cons smallPrime5381 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw754 : intervalExcluded (runQ 117424183 1476 3) 4909769943140474290049687271710176706824990338834373169398249761026016087454476594364872378435320467507522601955022691021156844122178107313128012522706873401669127242797995486748096612322178808221629363330359664762097779428186323416091595015970788220616515999485824507854921189696021194441148635460950534536725471775792509208100849298250155792797440710247491423721596959938052143309345829403497188020932402011459360446684215748122842560317489116096757770 :=
  replay_one_prime 117424183 1476 3 3 3 1506 24 4909769943140474290049687271710176706824990338834373169398249761026016087454476594364872378435320467507522601955022691021156844122178107313128012522706873401669127242797995486748096612322178808221629363330359664762097779428186323416091595015970788220616515999485824507854921189696021194441148635460950534536725471775792509208100849298250155792797440710247491423721596959938052143309345829403497188020932402011459360446684215748122842560317489116096757770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117424183.2 (shared_lucas (117424183) 1475 (runP 117424183 1476) 3 1506 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 117424183 1476) 2 (runQ 117424183 1476 3) 3 1506 1503 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain754 : intervalExcluded (runQ 116063459 497 3) 4909769943140474290049687271710176706824990338834373169398249761026016087454476594364872378435320467507522601955022691021156844122178107313128012522706873401669127242797995486748096612322178808221629363330359664762097779428186323416091595015970788220616515999485824507854921189696021194441148635460950534536725471775792509208100849298250155792797440710247491423721596959938052143309345829403497188020932402011459360446684215748122842560317489116096757770 :=
  intervalExcluded_join _ 1966255538885710313758733578935805364880245382999843688291975150294874151321234599001643564715819179208970142582849754478108665331078688443424644343989521794581018926682453204069856262159623832852016949645236613098881478738011946220204260025352246974242522423972636681059448786613649786790023181704481807419533279784925488744339224134055624588921483525285499510541524595220718813387880129660010681352858476671367794864639176212842515667710164485873336330 _ _ midreplayChain753 rw754 (by decide +kernel)
private theorem smallPrime49069 : IsPrimeNat 49069 :=
  primeNatOfCompact 49069 2 16 [2,2,3,3,29,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1962761 : IsPrimeNat 1962761 :=
  primeNatOfCompact 1962761 3 21 [2,2,2,5,49069]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime49069 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70659397 : IsPrimeNat 70659397 :=
  primeNatOfCompact 70659397 2 27 [2,2,3,3,1962761]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1962761 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw755 : intervalExcluded (runQ 70659397 1480 1) 11817715047369082384977343301000143892598327956784250856492113927486040862701427732596972132808300577602132944557525240567260556476551321267337769722031329179178681600616423412623343439380895647879243857985100929515071952408121942521090811442024723826555079842949238821541572735368947668928854785186577174386393514535860739955460572430884332011068762683384885539730416078475280404575468437199719958767086568663332509596199867421867059095926429720101519355 :=
  replay_one_prime 70659397 1480 1 3 2 1508 6 11817715047369082384977343301000143892598327956784250856492113927486040862701427732596972132808300577602132944557525240567260556476551321267337769722031329179178681600616423412623343439380895647879243857985100929515071952408121942521090811442024723826555079842949238821541572735368947668928854785186577174386393514535860739955460572430884332011068762683384885539730416078475280404575468437199719958767086568663332509596199867421867059095926429720101519355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70659397.2 (shared_lucas (70659397) 1479 (runP 70659397 1480) 3 1508 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 70659397 1480) 0 (runQ 70659397 1480 1) 2 1508 1507 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain755 : intervalExcluded (runQ 116063459 497 3) 11817715047369082384977343301000143892598327956784250856492113927486040862701427732596972132808300577602132944557525240567260556476551321267337769722031329179178681600616423412623343439380895647879243857985100929515071952408121942521090811442024723826555079842949238821541572735368947668928854785186577174386393514535860739955460572430884332011068762683384885539730416078475280404575468437199719958767086568663332509596199867421867059095926429720101519355 :=
  intervalExcluded_join _ 4909769943140474290049687271710176706824990338834373169398249761026016087454476594364872378435320467507522601955022691021156844122178107313128012522706873401669127242797995486748096612322178808221629363330359664762097779428186323416091595015970788220616515999485824507854921189696021194441148635460950534536725471775792509208100849298250155792797440710247491423721596959938052143309345829403497188020932402011459360446684215748122842560317489116096757770 _ _ midreplayChain754 rw755 (by decide +kernel)
private theorem smallPrime241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2411 : IsPrimeNat 2411 :=
  primeNatOfCompact 2411 6 12 [2,5,241]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime241 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime221813 : IsPrimeNat 221813 :=
  primeNatOfCompact 221813 2 18 [2,2,23,2411]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime2411 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85619819 : IsPrimeNat 85619819 :=
  primeNatOfCompact 85619819 2 27 [2,193,221813]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime193 (PrimeFactors.cons smallPrime221813 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw756 : intervalExcluded (runQ 85619819 1477 5) 28639661992850498285397155385645163064672750585814010849355246249801252724845644904287342105653425181420387064071671774535531520920327182274717415306105788495497556745450529701411773453278401383168005041920922316441851841366832350652078136421947836536296321059288469560196296568384929682718930380483111648985468946963537364016638926968728774085734511929258841743227317194165789561266660099951118737124954948774487883287268804076668082572386643773688381510 :=
  replay_one_prime 85619819 1477 5 3 3 1509 96 28639661992850498285397155385645163064672750585814010849355246249801252724845644904287342105653425181420387064071671774535531520920327182274717415306105788495497556745450529701411773453278401383168005041920922316441851841366832350652078136421947836536296321059288469560196296568384929682718930380483111648985468946963537364016638926968728774085734511929258841743227317194165789561266660099951118737124954948774487883287268804076668082572386643773688381510
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85619819.2 (shared_lucas (85619819) 1476 (runP 85619819 1477) 3 1509 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 85619819 1477) 4 (runQ 85619819 1477 5) 3 1509 1504 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain756 : intervalExcluded (runQ 116063459 497 3) 28639661992850498285397155385645163064672750585814010849355246249801252724845644904287342105653425181420387064071671774535531520920327182274717415306105788495497556745450529701411773453278401383168005041920922316441851841366832350652078136421947836536296321059288469560196296568384929682718930380483111648985468946963537364016638926968728774085734511929258841743227317194165789561266660099951118737124954948774487883287268804076668082572386643773688381510 :=
  intervalExcluded_join _ 11817715047369082384977343301000143892598327956784250856492113927486040862701427732596972132808300577602132944557525240567260556476551321267337769722031329179178681600616423412623343439380895647879243857985100929515071952408121942521090811442024723826555079842949238821541572735368947668928854785186577174386393514535860739955460572430884332011068762683384885539730416078475280404575468437199719958767086568663332509596199867421867059095926429720101519355 _ _ midreplayChain755 rw756 (by decide +kernel)
private theorem smallPrime2029 : IsPrimeNat 2029 :=
  primeNatOfCompact 2029 2 11 [2,2,3,13,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime727 : IsPrimeNat 727 :=
  primeNatOfCompact 727 5 10 [2,3,11,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106205977 : IsPrimeNat 106205977 :=
  primeNatOfCompact 106205977 5 27 [2,2,2,3,3,727,2029]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime727 (PrimeFactors.cons smallPrime2029 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw757 : intervalExcluded (runQ 106205977 1478 5) 71051383159323291382744682530881227828988605108910575074782013917495623331465904903510918589168221549012021524079454053456241162893355043255661297099909060366494774189221628980690923415946405397038022951628466099859660728822924636087131778660551810378707919006635761154211456317773079362138432398559277605587621910656542479291898094177131766648273704060623864977519757562096139921312540813528844711044343866589567032819500704587663671989705951696430039110 :=
  replay_one_prime 106205977 1478 5 3 3 1510 96 71051383159323291382744682530881227828988605108910575074782013917495623331465904903510918589168221549012021524079454053456241162893355043255661297099909060366494774189221628980690923415946405397038022951628466099859660728822924636087131778660551810378707919006635761154211456317773079362138432398559277605587621910656542479291898094177131766648273704060623864977519757562096139921312540813528844711044343866589567032819500704587663671989705951696430039110
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106205977.2 (shared_lucas (106205977) 1477 (runP 106205977 1478) 3 1510 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 106205977 1478) 4 (runQ 106205977 1478 5) 3 1510 1505 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain757 : intervalExcluded (runQ 116063459 497 3) 71051383159323291382744682530881227828988605108910575074782013917495623331465904903510918589168221549012021524079454053456241162893355043255661297099909060366494774189221628980690923415946405397038022951628466099859660728822924636087131778660551810378707919006635761154211456317773079362138432398559277605587621910656542479291898094177131766648273704060623864977519757562096139921312540813528844711044343866589567032819500704587663671989705951696430039110 :=
  intervalExcluded_join _ 28639661992850498285397155385645163064672750585814010849355246249801252724845644904287342105653425181420387064071671774535531520920327182274717415306105788495497556745450529701411773453278401383168005041920922316441851841366832350652078136421947836536296321059288469560196296568384929682718930380483111648985468946963537364016638926968728774085734511929258841743227317194165789561266660099951118737124954948774487883287268804076668082572386643773688381510 _ _ midreplayChain756 rw757 (by decide +kernel)
private theorem smallPrime647 : IsPrimeNat 647 :=
  primeNatOfCompact 647 5 10 [2,17,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime139753 : IsPrimeNat 139753 :=
  primeNatOfCompact 139753 5 18 [2,2,2,3,3,3,647]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime647 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime132206339 : IsPrimeNat 132206339 :=
  primeNatOfCompact 132206339 2 27 [2,11,43,139753]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime139753 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw758 : intervalExcluded (runQ 132206339 1483 1) 176891047259616774132079633317154298671825250553756751543683483709756644095013424538532832162562293949535221218062801974434262599876711603453685494811093242030705529090677915936001392376469517864371012908864321096505786274905237120694007220841626993742380007900606774488345624307588629502928584868863095468147248182163732039020085647199230762486570168905362364769888693692866190102059493238214460004387240263491217128093629532007516274475886974991922626555 :=
  replay_one_prime 132206339 1483 1 3 2 1511 6 176891047259616774132079633317154298671825250553756751543683483709756644095013424538532832162562293949535221218062801974434262599876711603453685494811093242030705529090677915936001392376469517864371012908864321096505786274905237120694007220841626993742380007900606774488345624307588629502928584868863095468147248182163732039020085647199230762486570168905362364769888693692866190102059493238214460004387240263491217128093629532007516274475886974991922626555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime132206339.2 (shared_lucas (132206339) 1482 (runP 132206339 1483) 3 1511 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 132206339 1483) 0 (runQ 132206339 1483 1) 2 1511 1510 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain758 : intervalExcluded (runQ 116063459 497 3) 176891047259616774132079633317154298671825250553756751543683483709756644095013424538532832162562293949535221218062801974434262599876711603453685494811093242030705529090677915936001392376469517864371012908864321096505786274905237120694007220841626993742380007900606774488345624307588629502928584868863095468147248182163732039020085647199230762486570168905362364769888693692866190102059493238214460004387240263491217128093629532007516274475886974991922626555 :=
  intervalExcluded_join _ 71051383159323291382744682530881227828988605108910575074782013917495623331465904903510918589168221549012021524079454053456241162893355043255661297099909060366494774189221628980690923415946405397038022951628466099859660728822924636087131778660551810378707919006635761154211456317773079362138432398559277605587621910656542479291898094177131766648273704060623864977519757562096139921312540813528844711044343866589567032819500704587663671989705951696430039110 _ _ midreplayChain757 rw758 (by decide +kernel)
private theorem smallPrime1697 : IsPrimeNat 1697 :=
  primeNatOfCompact 1697 3 11 [2,2,2,2,2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81581579 : IsPrimeNat 81581579 :=
  primeNatOfCompact 81581579 2 27 [2,13,43,43,1697]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime1697 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw759 : intervalExcluded (runQ 81581579 1481 5) 436622057779034615536291676294113415311654814138559579139223757712940670144786966683975865670520280461445336992014178873485477110097945846223712950287059787688217387132940382306123960857003860087044542544500363536001202694019000697860052986223652682146397844435098553658797045389899559272869633818008053702151050751229013195082822762795063047287872048967218229531384006805040258296243559404919571603605421314873246613136259890297823542029713320943697264710 :=
  replay_one_prime 81581579 1481 5 3 3 1513 96 436622057779034615536291676294113415311654814138559579139223757712940670144786966683975865670520280461445336992014178873485477110097945846223712950287059787688217387132940382306123960857003860087044542544500363536001202694019000697860052986223652682146397844435098553658797045389899559272869633818008053702151050751229013195082822762795063047287872048967218229531384006805040258296243559404919571603605421314873246613136259890297823542029713320943697264710
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81581579.2 (shared_lucas (81581579) 1480 (runP 81581579 1481) 3 1513 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 81581579 1481) 4 (runQ 81581579 1481 5) 3 1513 1508 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain759 : intervalExcluded (runQ 116063459 497 3) 436622057779034615536291676294113415311654814138559579139223757712940670144786966683975865670520280461445336992014178873485477110097945846223712950287059787688217387132940382306123960857003860087044542544500363536001202694019000697860052986223652682146397844435098553658797045389899559272869633818008053702151050751229013195082822762795063047287872048967218229531384006805040258296243559404919571603605421314873246613136259890297823542029713320943697264710 :=
  intervalExcluded_join _ 176891047259616774132079633317154298671825250553756751543683483709756644095013424538532832162562293949535221218062801974434262599876711603453685494811093242030705529090677915936001392376469517864371012908864321096505786274905237120694007220841626993742380007900606774488345624307588629502928584868863095468147248182163732039020085647199230762486570168905362364769888693692866190102059493238214460004387240263491217128093629532007516274475886974991922626555 _ _ midreplayChain758 rw759 (by decide +kernel)
private theorem smallPrime2017 : IsPrimeNat 2017 :=
  primeNatOfCompact 2017 5 11 [2,2,2,2,2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime383 : IsPrimeNat 383 :=
  primeNatOfCompact 383 5 9 [2,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92701321 : IsPrimeNat 92701321 :=
  primeNatOfCompact 92701321 7 27 [2,2,2,3,5,383,2017]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime383 (PrimeFactors.cons smallPrime2017 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw760 : intervalExcluded (runQ 92701321 1484 3) 992269137959559105001911322009805623478114537759901656804413782051792327212666797615857674923790841461072292029304331859092739610282414841012112599988234391116094674323280162400943908212331853301545048048552357261129808417273222029486553207138278239997394401270074331102610048244853147593841362538855007129203590094204278559271532965057516152313531617676530030703144600550087940863291878539836013382587530419098823978302926567036005169035854187200218398730 :=
  replay_one_prime 92701321 1484 3 3 3 1514 24 992269137959559105001911322009805623478114537759901656804413782051792327212666797615857674923790841461072292029304331859092739610282414841012112599988234391116094674323280162400943908212331853301545048048552357261129808417273222029486553207138278239997394401270074331102610048244853147593841362538855007129203590094204278559271532965057516152313531617676530030703144600550087940863291878539836013382587530419098823978302926567036005169035854187200218398730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92701321.2 (shared_lucas (92701321) 1483 (runP 92701321 1484) 3 1514 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 92701321 1484) 2 (runQ 92701321 1484 3) 3 1514 1511 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain760 : intervalExcluded (runQ 116063459 497 3) 992269137959559105001911322009805623478114537759901656804413782051792327212666797615857674923790841461072292029304331859092739610282414841012112599988234391116094674323280162400943908212331853301545048048552357261129808417273222029486553207138278239997394401270074331102610048244853147593841362538855007129203590094204278559271532965057516152313531617676530030703144600550087940863291878539836013382587530419098823978302926567036005169035854187200218398730 :=
  intervalExcluded_join _ 436622057779034615536291676294113415311654814138559579139223757712940670144786966683975865670520280461445336992014178873485477110097945846223712950287059787688217387132940382306123960857003860087044542544500363536001202694019000697860052986223652682146397844435098553658797045389899559272869633818008053702151050751229013195082822762795063047287872048967218229531384006805040258296243559404919571603605421314873246613136259890297823542029713320943697264710 _ _ midreplayChain759 rw760 (by decide +kernel)
private theorem smallPrime21211 : IsPrimeNat 21211 :=
  primeNatOfCompact 21211 2 15 [2,3,5,7,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113478851 : IsPrimeNat 113478851 :=
  primeNatOfCompact 113478851 6 27 [2,5,5,107,21211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime21211 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw761 : intervalExcluded (runQ 113478851 1487 1) 2429341037295709123761143589864566285644086159061093722432740903785002498135047306160762656874831314503611980403643091746072054214136521779736066866388828530772264426510708199732181076888535013289829787372490920929476671018362160965840436683667470343668706935685651680802213193399487842307717114347997458733491660792304853782829458447163877672864673842697536479575896687756541192721996064205647048483303843294463581603309947153064201581598810462841617776635 :=
  replay_one_prime 113478851 1487 1 3 2 1515 6 2429341037295709123761143589864566285644086159061093722432740903785002498135047306160762656874831314503611980403643091746072054214136521779736066866388828530772264426510708199732181076888535013289829787372490920929476671018362160965840436683667470343668706935685651680802213193399487842307717114347997458733491660792304853782829458447163877672864673842697536479575896687756541192721996064205647048483303843294463581603309947153064201581598810462841617776635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113478851.2 (shared_lucas (113478851) 1486 (runP 113478851 1487) 3 1515 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 113478851 1487) 0 (runQ 113478851 1487 1) 2 1515 1514 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain761 : intervalExcluded (runQ 116063459 497 3) 2429341037295709123761143589864566285644086159061093722432740903785002498135047306160762656874831314503611980403643091746072054214136521779736066866388828530772264426510708199732181076888535013289829787372490920929476671018362160965840436683667470343668706935685651680802213193399487842307717114347997458733491660792304853782829458447163877672864673842697536479575896687756541192721996064205647048483303843294463581603309947153064201581598810462841617776635 :=
  intervalExcluded_join _ 992269137959559105001911322009805623478114537759901656804413782051792327212666797615857674923790841461072292029304331859092739610282414841012112599988234391116094674323280162400943908212331853301545048048552357261129808417273222029486553207138278239997394401270074331102610048244853147593841362538855007129203590094204278559271532965057516152313531617676530030703144600550087940863291878539836013382587530419098823978302926567036005169035854187200218398730 _ _ midreplayChain760 rw761 (by decide +kernel)
private theorem smallPrime77929 : IsPrimeNat 77929 :=
  primeNatOfCompact 77929 14 17 [2,2,2,3,17,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime191 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68577521 : IsPrimeNat 68577521 :=
  primeNatOfCompact 68577521 3 27 [2,2,2,2,5,11,77929]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime77929 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw762 : intervalExcluded (runQ 68577521 1489 1) 5872395941030748562817980013490009045285427399994435792554842149992336045098259497683251321529490595276790568208429343392670867468796835781032273581521691041247293204496441307535122722598808284836038085368436835947537957562570755293964082499332895237362527293295503231307799269727552630757678675165972451879783582627538685554506244554027365382904989075215116676723564153763053047876127411793413692070314933411047154544636747173203242895377065038860527861755 :=
  replay_one_prime 68577521 1489 1 3 2 1517 6 5872395941030748562817980013490009045285427399994435792554842149992336045098259497683251321529490595276790568208429343392670867468796835781032273581521691041247293204496441307535122722598808284836038085368436835947537957562570755293964082499332895237362527293295503231307799269727552630757678675165972451879783582627538685554506244554027365382904989075215116676723564153763053047876127411793413692070314933411047154544636747173203242895377065038860527861755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68577521.2 (shared_lucas (68577521) 1488 (runP 68577521 1489) 3 1517 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 68577521 1489) 0 (runQ 68577521 1489 1) 2 1517 1516 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain762 : intervalExcluded (runQ 116063459 497 3) 5872395941030748562817980013490009045285427399994435792554842149992336045098259497683251321529490595276790568208429343392670867468796835781032273581521691041247293204496441307535122722598808284836038085368436835947537957562570755293964082499332895237362527293295503231307799269727552630757678675165972451879783582627538685554506244554027365382904989075215116676723564153763053047876127411793413692070314933411047154544636747173203242895377065038860527861755 :=
  intervalExcluded_join _ 2429341037295709123761143589864566285644086159061093722432740903785002498135047306160762656874831314503611980403643091746072054214136521779736066866388828530772264426510708199732181076888535013289829787372490920929476671018362160965840436683667470343668706935685651680802213193399487842307717114347997458733491660792304853782829458447163877672864673842697536479575896687756541192721996064205647048483303843294463581603309947153064201581598810462841617776635 _ _ midreplayChain761 rw762 (by decide +kernel)
private theorem smallPrime1871 : IsPrimeNat 1871 :=
  primeNatOfCompact 1871 14 11 [2,5,11,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85104307 : IsPrimeNat 85104307 :=
  primeNatOfCompact 85104307 3 27 [2,3,3,7,19,19,1871]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime1871 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw763 : intervalExcluded (runQ 85104307 1486 5) 14575218809412335629042938317584208715352889938244873622112283722518573234200405741015374680155075222799282420591278323633141625373737228936506917122005956486337827924531682078270239528393708431275304625866766359098571271905789457386754896666403383449201623752614199883857305385689559861653766358182536096582430534620635206390944480770689363062509032430284360401324566919706708903745168776934415562439346493137257447140534897285355968372310764159181353123910 :=
  replay_one_prime 85104307 1486 5 3 3 1518 96 14575218809412335629042938317584208715352889938244873622112283722518573234200405741015374680155075222799282420591278323633141625373737228936506917122005956486337827924531682078270239528393708431275304625866766359098571271905789457386754896666403383449201623752614199883857305385689559861653766358182536096582430534620635206390944480770689363062509032430284360401324566919706708903745168776934415562439346493137257447140534897285355968372310764159181353123910
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85104307.2 (shared_lucas (85104307) 1485 (runP 85104307 1486) 3 1518 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 85104307 1486) 4 (runQ 85104307 1486 5) 3 1518 1513 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain763 : intervalExcluded (runQ 116063459 497 3) 14575218809412335629042938317584208715352889938244873622112283722518573234200405741015374680155075222799282420591278323633141625373737228936506917122005956486337827924531682078270239528393708431275304625866766359098571271905789457386754896666403383449201623752614199883857305385689559861653766358182536096582430534620635206390944480770689363062509032430284360401324566919706708903745168776934415562439346493137257447140534897285355968372310764159181353123910 :=
  intervalExcluded_join _ 5872395941030748562817980013490009045285427399994435792554842149992336045098259497683251321529490595276790568208429343392670867468796835781032273581521691041247293204496441307535122722598808284836038085368436835947537957562570755293964082499332895237362527293295503231307799269727552630757678675165972451879783582627538685554506244554027365382904989075215116676723564153763053047876127411793413692070314933411047154544636747173203242895377065038860527861755 _ _ midreplayChain762 rw763 (by decide +kernel)
private theorem smallPrime5021 : IsPrimeNat 5021 :=
  primeNatOfCompact 5021 3 13 [2,2,5,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime251 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime443 : IsPrimeNat 443 :=
  primeNatOfCompact 443 2 9 [2,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102317939 : IsPrimeNat 102317939 :=
  primeNatOfCompact 102317939 2 27 [2,23,443,5021]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime443 (PrimeFactors.cons smallPrime5021 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw764 : intervalExcluded (runQ 102317939 1491 1) 35046554084580090235384725973019055186025904803503135189855754235125803974737725750694636514371746125299825024221882435386449788101814823363864524956826474444020047327915595398758081505359681202856450283200205659567845617637400641726419014846436966748322651586151351758268094637263325788236275876302544339980801110643002855043777456195773199534511276077974689111721280035614858822695190984002258276266082413071804370695856181469507003099244367415682122383355 :=
  replay_one_prime 102317939 1491 1 3 2 1519 6 35046554084580090235384725973019055186025904803503135189855754235125803974737725750694636514371746125299825024221882435386449788101814823363864524956826474444020047327915595398758081505359681202856450283200205659567845617637400641726419014846436966748322651586151351758268094637263325788236275876302544339980801110643002855043777456195773199534511276077974689111721280035614858822695190984002258276266082413071804370695856181469507003099244367415682122383355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102317939.2 (shared_lucas (102317939) 1490 (runP 102317939 1491) 3 1519 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 102317939 1491) 0 (runQ 102317939 1491 1) 2 1519 1518 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain764 : intervalExcluded (runQ 116063459 497 3) 35046554084580090235384725973019055186025904803503135189855754235125803974737725750694636514371746125299825024221882435386449788101814823363864524956826474444020047327915595398758081505359681202856450283200205659567845617637400641726419014846436966748322651586151351758268094637263325788236275876302544339980801110643002855043777456195773199534511276077974689111721280035614858822695190984002258276266082413071804370695856181469507003099244367415682122383355 :=
  intervalExcluded_join _ 14575218809412335629042938317584208715352889938244873622112283722518573234200405741015374680155075222799282420591278323633141625373737228936506917122005956486337827924531682078270239528393708431275304625866766359098571271905789457386754896666403383449201623752614199883857305385689559861653766358182536096582430534620635206390944480770689363062509032430284360401324566919706708903745168776934415562439346493137257447140534897285355968372310764159181353123910 _ _ midreplayChain763 rw764 (by decide +kernel)
private theorem smallPrime4441 : IsPrimeNat 4441 :=
  primeNatOfCompact 4441 21 13 [2,2,2,3,5,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2399 : IsPrimeNat 2399 :=
  primeNatOfCompact 2399 11 12 [2,11,109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime109 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127847509 : IsPrimeNat 127847509 :=
  primeNatOfCompact 127847509 2 27 [2,2,3,2399,4441]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2399 (PrimeFactors.cons smallPrime4441 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw765 : intervalExcluded (runQ 127847509 1490 3) 87582191012415522708860679304693332712007491444858175020771289153450097148507206845741181280496090565311025420139323421184452469520420335017598040734549926829939821147807033798502966602546702798994433484229795556445895156498571326377559863443906619821356662267490536909218745181143157683844069107413753207608971283523240304854753450907298277175954964827435661462707694978977068407686609746585055255955702112020439092870660919452813251140519399171551469240330 :=
  replay_one_prime 127847509 1490 3 3 3 1520 24 87582191012415522708860679304693332712007491444858175020771289153450097148507206845741181280496090565311025420139323421184452469520420335017598040734549926829939821147807033798502966602546702798994433484229795556445895156498571326377559863443906619821356662267490536909218745181143157683844069107413753207608971283523240304854753450907298277175954964827435661462707694978977068407686609746585055255955702112020439092870660919452813251140519399171551469240330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime127847509.2 (shared_lucas (127847509) 1489 (runP 127847509 1490) 3 1520 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 127847509 1490) 2 (runQ 127847509 1490 3) 3 1520 1517 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain765 : intervalExcluded (runQ 116063459 497 3) 87582191012415522708860679304693332712007491444858175020771289153450097148507206845741181280496090565311025420139323421184452469520420335017598040734549926829939821147807033798502966602546702798994433484229795556445895156498571326377559863443906619821356662267490536909218745181143157683844069107413753207608971283523240304854753450907298277175954964827435661462707694978977068407686609746585055255955702112020439092870660919452813251140519399171551469240330 :=
  intervalExcluded_join _ 35046554084580090235384725973019055186025904803503135189855754235125803974737725750694636514371746125299825024221882435386449788101814823363864524956826474444020047327915595398758081505359681202856450283200205659567845617637400641726419014846436966748322651586151351758268094637263325788236275876302544339980801110643002855043777456195773199534511276077974689111721280035614858822695190984002258276266082413071804370695856181469507003099244367415682122383355 _ _ midreplayChain764 rw765 (by decide +kernel)
private theorem smallPrime709 : IsPrimeNat 709 :=
  primeNatOfCompact 709 2 10 [2,2,3,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2837 : IsPrimeNat 2837 :=
  primeNatOfCompact 2837 2 12 [2,2,709]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime709 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime295049 : IsPrimeNat 295049 :=
  primeNatOfCompact 295049 3 19 [2,2,2,13,2837]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime2837 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77892937 : IsPrimeNat 77892937 :=
  primeNatOfCompact 77892937 5 27 [2,2,2,3,11,295049]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime295049 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw766 : intervalExcluded (runQ 77892937 1494 1) 213442847348775439283165203785321513593399420074500686621212517091388045732906739915637669617395871550381668788128233314860910480089166895509701579817553775691292106519100062303870536011312488245032511997955375377743810568377937091149228684837803804894716744102755026367105844435775047269751090506031704115058933868544435859189469376428907270904283257959782754934021227880558145686659359432160251919923645267187020592581480493211645040150251365693719094231035 :=
  replay_one_prime 77892937 1494 1 3 2 1522 6 213442847348775439283165203785321513593399420074500686621212517091388045732906739915637669617395871550381668788128233314860910480089166895509701579817553775691292106519100062303870536011312488245032511997955375377743810568377937091149228684837803804894716744102755026367105844435775047269751090506031704115058933868544435859189469376428907270904283257959782754934021227880558145686659359432160251919923645267187020592581480493211645040150251365693719094231035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77892937.2 (shared_lucas (77892937) 1493 (runP 77892937 1494) 3 1522 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 77892937 1494) 0 (runQ 77892937 1494 1) 2 1522 1521 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain766 : intervalExcluded (runQ 116063459 497 3) 213442847348775439283165203785321513593399420074500686621212517091388045732906739915637669617395871550381668788128233314860910480089166895509701579817553775691292106519100062303870536011312488245032511997955375377743810568377937091149228684837803804894716744102755026367105844435775047269751090506031704115058933868544435859189469376428907270904283257959782754934021227880558145686659359432160251919923645267187020592581480493211645040150251365693719094231035 :=
  intervalExcluded_join _ 87582191012415522708860679304693332712007491444858175020771289153450097148507206845741181280496090565311025420139323421184452469520420335017598040734549926829939821147807033798502966602546702798994433484229795556445895156498571326377559863443906619821356662267490536909218745181143157683844069107413753207608971283523240304854753450907298277175954964827435661462707694978977068407686609746585055255955702112020439092870660919452813251140519399171551469240330 _ _ midreplayChain765 rw766 (by decide +kernel)
private theorem smallPrime593 : IsPrimeNat 593 :=
  primeNatOfCompact 593 3 10 [2,2,2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime36767 : IsPrimeNat 36767 :=
  primeNatOfCompact 36767 5 16 [2,31,593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime593 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90079151 : IsPrimeNat 90079151 :=
  primeNatOfCompact 90079151 7 27 [2,5,5,7,7,36767]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime36767 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw767 : intervalExcluded (runQ 90079151 1491 5) 493671216331213508107405685568737720251282320095424790562355663393851090020380458725762334594047081320439475799912131600136903276183681666665608733519034697872954284628967037059592756088115032478747300237841434838012764918706609311756523809983848457260912595817523982595020362216222256070381483088960845981907578548325335016440398172923313414688287800485202469869577346235081806443852210216513920611129143852757149809340394011630765663133117074742752145571910 :=
  replay_one_prime 90079151 1491 5 3 3 1523 96 493671216331213508107405685568737720251282320095424790562355663393851090020380458725762334594047081320439475799912131600136903276183681666665608733519034697872954284628967037059592756088115032478747300237841434838012764918706609311756523809983848457260912595817523982595020362216222256070381483088960845981907578548325335016440398172923313414688287800485202469869577346235081806443852210216513920611129143852757149809340394011630765663133117074742752145571910
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90079151.2 (shared_lucas (90079151) 1490 (runP 90079151 1491) 3 1523 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (shared_lucas (runP 90079151 1491) 4 (runQ 90079151 1491 5) 3 1523 1518 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain767 : intervalExcluded (runQ 116063459 497 3) 493671216331213508107405685568737720251282320095424790562355663393851090020380458725762334594047081320439475799912131600136903276183681666665608733519034697872954284628967037059592756088115032478747300237841434838012764918706609311756523809983848457260912595817523982595020362216222256070381483088960845981907578548325335016440398172923313414688287800485202469869577346235081806443852210216513920611129143852757149809340394011630765663133117074742752145571910 :=
  intervalExcluded_join _ 213442847348775439283165203785321513593399420074500686621212517091388045732906739915637669617395871550381668788128233314860910480089166895509701579817553775691292106519100062303870536011312488245032511997955375377743810568377937091149228684837803804894716744102755026367105844435775047269751090506031704115058933868544435859189469376428907270904283257959782754934021227880558145686659359432160251919923645267187020592581480493211645040150251365693719094231035 _ _ midreplayChain766 rw767 (by decide +kernel)
#print axioms midreplayChain767
end Erdos287
