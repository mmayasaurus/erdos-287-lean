module

public import CompactPrime
public import MidReplay96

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
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6211 : IsPrimeNat 6211 :=
  primeNatOfCompact 6211 2 13 [2,3,3,3,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2968859 : IsPrimeNat 2968859 :=
  primeNatOfCompact 2968859 2 22 [2,239,6211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime239 (PrimeFactors.cons smallPrime6211 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime130629797 : IsPrimeNat 130629797 :=
  primeNatOfCompact 130629797 2 27 [2,2,11,2968859]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime2968859 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw96 : intervalExcluded (runQ 130629797 623 3) 90940962479330747086405466109434982087961347439039979900191346898971737905824368841210621618970875324507124303468291318867581394645113376845982590164957418182659583916742327163015897965959598571530 :=
  replay_one_prime 130629797 623 3 3 3 653 24 90940962479330747086405466109434982087961347439039979900191346898971737905824368841210621618970875324507124303468291318867581394645113376845982590164957418182659583916742327163015897965959598571530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime130629797.2 (lucasChecks_of_half (130629797) (runP 130629797 623) 3 653 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 130629797 623) (runQ 130629797 623 3) 3 653 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain96 : intervalExcluded (runQ 116063459 497 3) 90940962479330747086405466109434982087961347439039979900191346898971737905824368841210621618970875324507124303468291318867581394645113376845982590164957418182659583916742327163015897965959598571530 :=
  intervalExcluded_join _ 36406440668009828398086940732925210023795717241969582338389972033639218544442075122269832726877467787308834735858527452728383597018556295161621057713834220208318525169858209156620306162494618992635 _ _ midreplayChain95 rw96 (by decide +kernel)
private theorem smallPrime2347 : IsPrimeNat 2347 :=
  primeNatOfCompact 2347 3 12 [2,3,17,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79882493 : IsPrimeNat 79882493 :=
  primeNatOfCompact 79882493 2 27 [2,2,67,127,2347]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime127 (PrimeFactors.cons smallPrime2347 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw97 : intervalExcluded (runQ 79882493 625 3) 222448199890210379759360876650483570470424836412160362496687519687952406768567505411875533818768458020762692775888969865011742724660852280436616351381885093284631742438123257051477384693615710699530 :=
  replay_one_prime 79882493 625 3 3 3 655 24 222448199890210379759360876650483570470424836412160362496687519687952406768567505411875533818768458020762692775888969865011742724660852280436616351381885093284631742438123257051477384693615710699530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79882493.2 (lucasChecks_of_half (79882493) (runP 79882493 625) 3 655 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79882493 625) (runQ 79882493 625 3) 3 655 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain97 : intervalExcluded (runQ 116063459 497 3) 222448199890210379759360876650483570470424836412160362496687519687952406768567505411875533818768458020762692775888969865011742724660852280436616351381885093284631742438123257051477384693615710699530 :=
  intervalExcluded_join _ 90940962479330747086405466109434982087961347439039979900191346898971737905824368841210621618970875324507124303468291318867581394645113376845982590164957418182659583916742327163015897965959598571530 _ _ midreplayChain96 rw97 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1359209 : IsPrimeNat 1359209 :=
  primeNatOfCompact 1359209 3 21 [2,2,2,23,83,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97863049 : IsPrimeNat 97863049 :=
  primeNatOfCompact 97863049 13 27 [2,2,2,3,3,1359209]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1359209 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw98 : intervalExcluded (runQ 97863049 626 3) 545037048000428654992000354328681993703980641080398774005991352245617850040314927125024516899023036923505690301847947496059432292351679487572585582412572892447998265581857485916678309492999030046730 :=
  replay_one_prime 97863049 626 3 3 3 656 24 545037048000428654992000354328681993703980641080398774005991352245617850040314927125024516899023036923505690301847947496059432292351679487572585582412572892447998265581857485916678309492999030046730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97863049.2 (lucasChecks_of_half (97863049) (runP 97863049 626) 3 656 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97863049 626) (runQ 97863049 626 3) 3 656 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain98 : intervalExcluded (runQ 116063459 497 3) 545037048000428654992000354328681993703980641080398774005991352245617850040314927125024516899023036923505690301847947496059432292351679487572585582412572892447998265581857485916678309492999030046730 :=
  intervalExcluded_join _ 222448199890210379759360876650483570470424836412160362496687519687952406768567505411875533818768458020762692775888969865011742724660852280436616351381885093284631742438123257051477384693615710699530 _ _ midreplayChain97 rw98 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1979 : IsPrimeNat 1979 :=
  primeNatOfCompact 1979 2 11 [2,23,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47497 : IsPrimeNat 47497 :=
  primeNatOfCompact 47497 5 16 [2,2,2,3,1979]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1979 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121592321 : IsPrimeNat 121592321 :=
  primeNatOfCompact 121592321 3 27 [2,2,2,2,2,2,2,2,2,5,47497]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47497 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw99 : intervalExcluded (runQ 121592321 627 3) 1354389023733779828490435843985339972094562332470013979166803936907243437008218200111005905643833633100839855102182285882631854774305902877439294517314323970724343177087655775037904822720372943093770 :=
  replay_one_prime 121592321 627 3 3 3 657 24 1354389023733779828490435843985339972094562332470013979166803936907243437008218200111005905643833633100839855102182285882631854774305902877439294517314323970724343177087655775037904822720372943093770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121592321.2 (lucasChecks_of_half (121592321) (runP 121592321 627) 3 657 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121592321 627) (runQ 121592321 627 3) 3 657 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain99 : intervalExcluded (runQ 116063459 497 3) 1354389023733779828490435843985339972094562332470013979166803936907243437008218200111005905643833633100839855102182285882631854774305902877439294517314323970724343177087655775037904822720372943093770 :=
  intervalExcluded_join _ 545037048000428654992000354328681993703980641080398774005991352245617850040314927125024516899023036923505690301847947496059432292351679487572585582412572892447998265581857485916678309492999030046730 _ _ midreplayChain98 rw99 (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime38917 : IsPrimeNat 38917 :=
  primeNatOfCompact 38917 5 16 [2,2,3,3,23,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74876309 : IsPrimeNat 74876309 :=
  primeNatOfCompact 74876309 2 27 [2,2,13,37,38917]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime38917 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw100 : intervalExcluded (runQ 74876309 629 3) 3336120248820608734856434817094152096022702829261249152022130546296036702108824174544230058469318339820196808321348760570966664624291662114917067666483088903552153545935093512932371715105294028636170 :=
  replay_one_prime 74876309 629 3 3 3 659 24 3336120248820608734856434817094152096022702829261249152022130546296036702108824174544230058469318339820196808321348760570966664624291662114917067666483088903552153545935093512932371715105294028636170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74876309.2 (lucasChecks_of_half (74876309) (runP 74876309 629) 3 659 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74876309 629) (runQ 74876309 629 3) 3 659 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain100 : intervalExcluded (runQ 116063459 497 3) 3336120248820608734856434817094152096022702829261249152022130546296036702108824174544230058469318339820196808321348760570966664624291662114917067666483088903552153545935093512932371715105294028636170 :=
  intervalExcluded_join _ 1354389023733779828490435843985339972094562332470013979166803936907243437008218200111005905643833633100839855102182285882631854774305902877439294517314323970724343177087655775037904822720372943093770 _ _ midreplayChain99 rw100 (by decide +kernel)
private theorem smallPrime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2,2,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92577787 : IsPrimeNat 92577787 :=
  primeNatOfCompact 92577787 2 27 [2,3,7,67,167,197]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime167 (PrimeFactors.cons smallPrime197 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw101 : intervalExcluded (runQ 92577787 630 3) 8249622181608906941870719030136124142849865361062209713083892022540484060238951555462130282943570290011699118845552419226566049394558391524100415075007461802507247368907401754147225767921936247029770 :=
  replay_one_prime 92577787 630 3 3 3 660 24 8249622181608906941870719030136124142849865361062209713083892022540484060238951555462130282943570290011699118845552419226566049394558391524100415075007461802507247368907401754147225767921936247029770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92577787.2 (lucasChecks_of_half (92577787) (runP 92577787 630) 3 660 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92577787 630) (runQ 92577787 630 3) 3 660 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain101 : intervalExcluded (runQ 116063459 497 3) 8249622181608906941870719030136124142849865361062209713083892022540484060238951555462130282943570290011699118845552419226566049394558391524100415075007461802507247368907401754147225767921936247029770 :=
  intervalExcluded_join _ 3336120248820608734856434817094152096022702829261249152022130546296036702108824174544230058469318339820196808321348760570966664624291662114917067666483088903552153545935093512932371715105294028636170 _ _ midreplayChain100 rw101 (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime150193 : IsPrimeNat 150193 :=
  primeNatOfCompact 150193 5 18 [2,2,2,2,3,3,7,149]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime149 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime383 : IsPrimeNat 383 :=
  primeNatOfCompact 383 5 9 [2,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115047839 : IsPrimeNat 115047839 :=
  primeNatOfCompact 115047839 7 27 [2,383,150193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime383 (PrimeFactors.cons smallPrime150193 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw102 : intervalExcluded (runQ 115047839 633 1) 20503864594658549935187473033749164007789564277036822495122113966768766705223515443971602721268684480661635784000431563421114729683724267553806814876286282134903561512681921483378029169017278106173435 :=
  replay_one_prime 115047839 633 1 3 2 661 6 20503864594658549935187473033749164007789564277036822495122113966768766705223515443971602721268684480661635784000431563421114729683724267553806814876286282134903561512681921483378029169017278106173435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115047839.2 (lucasChecks_of_half (115047839) (runP 115047839 633) 3 661 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115047839 633) (runQ 115047839 633 1) 2 661 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain102 : intervalExcluded (runQ 116063459 497 3) 20503864594658549935187473033749164007789564277036822495122113966768766705223515443971602721268684480661635784000431563421114729683724267553806814876286282134903561512681921483378029169017278106173435 :=
  intervalExcluded_join _ 8249622181608906941870719030136124142849865361062209713083892022540484060238951555462130282943570290011699118845552419226566049394558391524100415075007461802507247368907401754147225767921936247029770 _ _ midreplayChain101 rw102 (by decide +kernel)
private theorem smallPrime4889 : IsPrimeNat 4889 :=
  primeNatOfCompact 4889 3 13 [2,2,2,13,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime379 : IsPrimeNat 379 :=
  primeNatOfCompact 379 2 9 [2,3,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70411379 : IsPrimeNat 70411379 :=
  primeNatOfCompact 70411379 2 27 [2,19,379,4889]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime379 (PrimeFactors.cons smallPrime4889 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw103 : intervalExcluded (runQ 70411379 633 3) 50194958670686010367458031083281527013667069837106656324410189670589085566190399304687080109159832330246015588253388157098948927993102400966557730303375155926279460081619093428234583774936637489807370 :=
  replay_one_prime 70411379 633 3 3 3 663 24 50194958670686010367458031083281527013667069837106656324410189670589085566190399304687080109159832330246015588253388157098948927993102400966557730303375155926279460081619093428234583774936637489807370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70411379.2 (lucasChecks_of_half (70411379) (runP 70411379 633) 3 663 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70411379 633) (runQ 70411379 633 3) 3 663 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain103 : intervalExcluded (runQ 116063459 497 3) 50194958670686010367458031083281527013667069837106656324410189670589085566190399304687080109159832330246015588253388157098948927993102400966557730303375155926279460081619093428234583774936637489807370 :=
  intervalExcluded_join _ 20503864594658549935187473033749164007789564277036822495122113966768766705223515443971602721268684480661635784000431563421114729683724267553806814876286282134903561512681921483378029169017278106173435 _ _ midreplayChain102 rw103 (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1433 : IsPrimeNat 1433 :=
  primeNatOfCompact 1433 3 11 [2,2,2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4875067 : IsPrimeNat 4875067 :=
  primeNatOfCompact 4875067 5 23 [2,3,3,3,3,3,7,1433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1433 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87751207 : IsPrimeNat 87751207 :=
  primeNatOfCompact 87751207 3 27 [2,3,3,4875067]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4875067 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw104 : intervalExcluded (runQ 87751207 636 1) 125112397206929093882934908841977701253440608636834182162550110165947031358652581731093550571832062624329811089484551428113299325177279182656354663052449124916136797760214125690489675124621725935861755 :=
  replay_one_prime 87751207 636 1 3 2 664 6 125112397206929093882934908841977701253440608636834182162550110165947031358652581731093550571832062624329811089484551428113299325177279182656354663052449124916136797760214125690489675124621725935861755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87751207.2 (lucasChecks_of_half (87751207) (runP 87751207 636) 3 664 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87751207 636) (runQ 87751207 636 1) 2 664 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain104 : intervalExcluded (runQ 116063459 497 3) 125112397206929093882934908841977701253440608636834182162550110165947031358652581731093550571832062624329811089484551428113299325177279182656354663052449124916136797760214125690489675124621725935861755 :=
  intervalExcluded_join _ 50194958670686010367458031083281527013667069837106656324410189670589085566190399304687080109159832330246015588253388157098948927993102400966557730303375155926279460081619093428234583774936637489807370 _ _ midreplayChain103 rw104 (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7829 : IsPrimeNat 7829 :=
  primeNatOfCompact 7829 2 13 [2,2,19,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime103 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1096061 : IsPrimeNat 1096061 :=
  primeNatOfCompact 1096061 2 21 [2,2,5,7,7829]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7829 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2192123 : IsPrimeNat 2192123 :=
  primeNatOfCompact 2192123 2 22 [2,1096061]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1096061 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109606151 : IsPrimeNat 109606151 :=
  primeNatOfCompact 109606151 7 27 [2,5,5,2192123]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2192123 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw105 : intervalExcluded (runQ 109606151 637 1) 312544722039769743803663918644561619812648289151868908927257807859336347979765338834782776243803949104512022223820083887781781302303430740579761832975832678982431596455704392824244357018365176693391355 :=
  replay_one_prime 109606151 637 1 3 2 665 6 312544722039769743803663918644561619812648289151868908927257807859336347979765338834782776243803949104512022223820083887781781302303430740579761832975832678982431596455704392824244357018365176693391355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109606151.2 (lucasChecks_of_half (109606151) (runP 109606151 637) 3 665 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109606151 637) (runQ 109606151 637 1) 2 665 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain105 : intervalExcluded (runQ 116063459 497 3) 312544722039769743803663918644561619812648289151868908927257807859336347979765338834782776243803949104512022223820083887781781302303430740579761832975832678982431596455704392824244357018365176693391355 :=
  intervalExcluded_join _ 125112397206929093882934908841977701253440608636834182162550110165947031358652581731093550571832062624329811089484551428113299325177279182656354663052449124916136797760214125690489675124621725935861755 _ _ midreplayChain104 rw105 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8761 : IsPrimeNat 8761 :=
  primeNatOfCompact 8761 23 14 [2,2,2,3,5,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime557 : IsPrimeNat 557 :=
  primeNatOfCompact 557 2 10 [2,2,139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime139 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68318279 : IsPrimeNat 68318279 :=
  primeNatOfCompact 68318279 7 27 [2,7,557,8761]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime557 (PrimeFactors.cons smallPrime8761 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw106 : intervalExcluded (runQ 68318279 637 3) 779245227589113623848983906612776232788338075922401599213824765081387936927835182280754466483136342091744558866632984378728176528258861092279567071333226078526895736173646818434207180469507783928053770 :=
  replay_one_prime 68318279 637 3 3 3 667 24 779245227589113623848983906612776232788338075922401599213824765081387936927835182280754466483136342091744558866632984378728176528258861092279567071333226078526895736173646818434207180469507783928053770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68318279.2 (lucasChecks_of_half (68318279) (runP 68318279 637) 3 667 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68318279 637) (runQ 68318279 637 3) 3 667 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain106 : intervalExcluded (runQ 116063459 497 3) 779245227589113623848983906612776232788338075922401599213824765081387936927835182280754466483136342091744558866632984378728176528258861092279567071333226078526895736173646818434207180469507783928053770 :=
  intervalExcluded_join _ 312544722039769743803663918644561619812648289151868908927257807859336347979765338834782776243803949104512022223820083887781781302303430740579761832975832678982431596455704392824244357018365176693391355 _ _ midreplayChain105 rw106 (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime363313 : IsPrimeNat 363313 :=
  primeNatOfCompact 363313 5 19 [2,2,2,2,3,3,3,29,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85015243 : IsPrimeNat 85015243 :=
  primeNatOfCompact 85015243 2 27 [2,3,3,13,363313]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime363313 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw107 : intervalExcluded (runQ 85015243 640 1) 1939384988901105043531086669316552260782948852991317919491265913264943639320556698612025492954797398367157110792401774604795883646214900778264417887464423658561455362377218971378392097961368679706787835 :=
  replay_one_prime 85015243 640 1 3 2 668 6 1939384988901105043531086669316552260782948852991317919491265913264943639320556698612025492954797398367157110792401774604795883646214900778264417887464423658561455362377218971378392097961368679706787835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85015243.2 (lucasChecks_of_half (85015243) (runP 85015243 640) 3 668 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85015243 640) (runQ 85015243 640 1) 2 668 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain107 : intervalExcluded (runQ 116063459 497 3) 1939384988901105043531086669316552260782948852991317919491265913264943639320556698612025492954797398367157110792401774604795883646214900778264417887464423658561455362377218971378392097961368679706787835 :=
  intervalExcluded_join _ 779245227589113623848983906612776232788338075922401599213824765081387936927835182280754466483136342091744558866632984378728176528258861092279567071333226078526895736173646818434207180469507783928053770 _ _ midreplayChain106 rw107 (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69031 : IsPrimeNat 69031 :=
  primeNatOfCompact 69031 3 17 [2,3,3,5,13,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime105479369 : IsPrimeNat 105479369 :=
  primeNatOfCompact 105479369 3 27 [2,2,2,191,69031]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 (PrimeFactors.cons smallPrime69031 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw108 : intervalExcluded (runQ 105479369 641 1) 4812433574467594320570878183899835320659117353173900276361770313175367501945407820532127981067723939872979304905253971450604315294380020121543138185750064078596676112428812256075580675045564586854973435 :=
  replay_one_prime 105479369 641 1 3 2 669 6 4812433574467594320570878183899835320659117353173900276361770313175367501945407820532127981067723939872979304905253971450604315294380020121543138185750064078596676112428812256075580675045564586854973435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime105479369.2 (lucasChecks_of_half (105479369) (runP 105479369 641) 3 669 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105479369 641) (runQ 105479369 641 1) 2 669 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain108 : intervalExcluded (runQ 116063459 497 3) 4812433574467594320570878183899835320659117353173900276361770313175367501945407820532127981067723939872979304905253971450604315294380020121543138185750064078596676112428812256075580675045564586854973435 :=
  intervalExcluded_join _ 1939384988901105043531086669316552260782948852991317919491265913264943639320556698612025492954797398367157110792401774604795883646214900778264417887464423658561455362377218971378392097961368679706787835 _ _ midreplayChain107 rw108 (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5779 : IsPrimeNat 5779 :=
  primeNatOfCompact 5779 2 13 [2,3,3,3,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime624133 : IsPrimeNat 624133 :=
  primeNatOfCompact 624133 2 20 [2,2,3,3,3,5779]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5779 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131067931 : IsPrimeNat 131067931 :=
  primeNatOfCompact 131067931 2 27 [2,3,5,7,624133]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime624133 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw109 : intervalExcluded (runQ 131067931 640 3) 11959793041242065339707819875501699801020085127105745056610367899434769251314407805916346228915225074551210110097450223987664854258012202652995158688394402167860668971828373512383611978221171973942149130 :=
  replay_one_prime 131067931 640 3 3 3 670 24 11959793041242065339707819875501699801020085127105745056610367899434769251314407805916346228915225074551210110097450223987664854258012202652995158688394402167860668971828373512383611978221171973942149130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime131067931.2 (lucasChecks_of_half (131067931) (runP 131067931 640) 3 670 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 131067931 640) (runQ 131067931 640 3) 3 670 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain109 : intervalExcluded (runQ 116063459 497 3) 11959793041242065339707819875501699801020085127105745056610367899434769251314407805916346228915225074551210110097450223987664854258012202652995158688394402167860668971828373512383611978221171973942149130 :=
  intervalExcluded_join _ 4812433574467594320570878183899835320659117353173900276361770313175367501945407820532127981067723939872979304905253971450604315294380020121543138185750064078596676112428812256075580675045564586854973435 _ _ midreplayChain108 rw109 (by decide +kernel)
private theorem smallPrime3037 : IsPrimeNat 3037 :=
  primeNatOfCompact 3037 2 12 [2,2,3,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81798559 : IsPrimeNat 81798559 :=
  primeNatOfCompact 81798559 3 27 [2,3,67,67,3037]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime3037 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw110 : intervalExcluded (runQ 81798559 642 3) 29856085443565246024123022033440001300517353660052260571721438667819393265772309000965577035631989773576468791964154157477872107502800586100072977109465232071069431459067513581998883160324892921660702730 :=
  replay_one_prime 81798559 642 3 3 3 672 24 29856085443565246024123022033440001300517353660052260571721438667819393265772309000965577035631989773576468791964154157477872107502800586100072977109465232071069431459067513581998883160324892921660702730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81798559.2 (lucasChecks_of_half (81798559) (runP 81798559 642) 3 672 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81798559 642) (runQ 81798559 642 3) 3 672 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain110 : intervalExcluded (runQ 116063459 497 3) 29856085443565246024123022033440001300517353660052260571721438667819393265772309000965577035631989773576468791964154157477872107502800586100072977109465232071069431459067513581998883160324892921660702730 :=
  intervalExcluded_join _ 11959793041242065339707819875501699801020085127105745056610367899434769251314407805916346228915225074551210110097450223987664854258012202652995158688394402167860668971828373512383611978221171973942149130 _ _ midreplayChain109 rw110 (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3931 : IsPrimeNat 3931 :=
  primeNatOfCompact 3931 2 12 [2,3,5,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime131 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3221 : IsPrimeNat 3221 :=
  primeNatOfCompact 3221 10 12 [2,2,5,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101294009 : IsPrimeNat 101294009 :=
  primeNatOfCompact 101294009 3 27 [2,2,2,3221,3931]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3221 (PrimeFactors.cons smallPrime3931 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw111 : intervalExcluded (runQ 101294009 645 1) 73943664157342112172287328703735961722617057992366751175220496339331494380913963530692225738047539268083262738196553289036570792359255377435831529599023014637556038850016119535372673468047234096892477435 :=
  replay_one_prime 101294009 645 1 3 2 673 6 73943664157342112172287328703735961722617057992366751175220496339331494380913963530692225738047539268083262738196553289036570792359255377435831529599023014637556038850016119535372673468047234096892477435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101294009.2 (lucasChecks_of_half (101294009) (runP 101294009 645) 3 673 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101294009 645) (runQ 101294009 645 1) 2 673 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain111 : intervalExcluded (runQ 116063459 497 3) 73943664157342112172287328703735961722617057992366751175220496339331494380913963530692225738047539268083262738196553289036570792359255377435831529599023014637556038850016119535372673468047234096892477435 :=
  intervalExcluded_join _ 29856085443565246024123022033440001300517353660052260571721438667819393265772309000965577035631989773576468791964154157477872107502800586100072977109465232071069431459067513581998883160324892921660702730 _ _ midreplayChain110 rw111 (by decide +kernel)
private theorem smallPrime842161 : IsPrimeNat 842161 :=
  primeNatOfCompact 842161 13 20 [2,2,2,2,3,5,11,11,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126324151 : IsPrimeNat 126324151 :=
  primeNatOfCompact 126324151 3 27 [2,3,5,5,842161]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime842161 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw112 : intervalExcluded (runQ 126324151 644 3) 184430860002892623920353720555326739862336722184694937344971338588537036484166147418642653558300842761189944860660315366998702031749582002362370215905423444214747968414426220145368467832116161483710136330 :=
  replay_one_prime 126324151 644 3 3 3 674 24 184430860002892623920353720555326739862336722184694937344971338588537036484166147418642653558300842761189944860660315366998702031749582002362370215905423444214747968414426220145368467832116161483710136330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126324151.2 (lucasChecks_of_half (126324151) (runP 126324151 644) 3 674 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126324151 644) (runQ 126324151 644 3) 3 674 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain112 : intervalExcluded (runQ 116063459 497 3) 184430860002892623920353720555326739862336722184694937344971338588537036484166147418642653558300842761189944860660315366998702031749582002362370215905423444214747968414426220145368467832116161483710136330 :=
  intervalExcluded_join _ 73943664157342112172287328703735961722617057992366751175220496339331494380913963530692225738047539268083262738196553289036570792359255377435831529599023014637556038850016119535372673468047234096892477435 _ _ midreplayChain111 rw112 (by decide +kernel)
private theorem smallPrime716501 : IsPrimeNat 716501 :=
  primeNatOfCompact 716501 3 20 [2,2,5,5,5,1433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1433 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4299007 : IsPrimeNat 4299007 :=
  primeNatOfCompact 4299007 3 23 [2,3,716501]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime716501 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77382127 : IsPrimeNat 77382127 :=
  primeNatOfCompact 77382127 3 27 [2,3,3,4299007]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4299007 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw113 : intervalExcluded (runQ 77382127 648 1) 451905739907582909987435403035000150067054169328548460947443531491240299772016779551524648212848474833713498991356413789446965511955166410062608916903336938286742732665177172634830888024894859152782786555 :=
  replay_one_prime 77382127 648 1 3 2 676 6 451905739907582909987435403035000150067054169328548460947443531491240299772016779551524648212848474833713498991356413789446965511955166410062608916903336938286742732665177172634830888024894859152782786555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77382127.2 (lucasChecks_of_half (77382127) (runP 77382127 648) 3 676 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77382127 648) (runQ 77382127 648 1) 2 676 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain113 : intervalExcluded (runQ 116063459 497 3) 451905739907582909987435403035000150067054169328548460947443531491240299772016779551524648212848474833713498991356413789446965511955166410062608916903336938286742732665177172634830888024894859152782786555 :=
  intervalExcluded_join _ 184430860002892623920353720555326739862336722184694937344971338588537036484166147418642653558300842761189944860660315366998702031749582002362370215905423444214747968414426220145368467832116161483710136330 _ _ midreplayChain112 rw113 (by decide +kernel)
private theorem smallPrime95575397 : IsPrimeNat 95575397 :=
  primeNatOfCompact 95575397 2 27 [2,2,7,19,23,73,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw114 : intervalExcluded (runQ 95575397 647 3) 1116306107694506250324817348505427984364355320811516142191100837984391245102619451034176153059952293197540994197742556660988864760732753594193621534563826049948715845232302191691151062592060103149821624330 :=
  replay_one_prime 95575397 647 3 3 3 677 24 1116306107694506250324817348505427984364355320811516142191100837984391245102619451034176153059952293197540994197742556660988864760732753594193621534563826049948715845232302191691151062592060103149821624330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95575397.2 (lucasChecks_of_half (95575397) (runP 95575397 647) 3 677 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95575397 647) (runQ 95575397 647 3) 3 677 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain114 : intervalExcluded (runQ 116063459 497 3) 1116306107694506250324817348505427984364355320811516142191100837984391245102619451034176153059952293197540994197742556660988864760732753594193621534563826049948715845232302191691151062592060103149821624330 :=
  intervalExcluded_join _ 451905739907582909987435403035000150067054169328548460947443531491240299772016779551524648212848474833713498991356413789446965511955166410062608916903336938286742732665177172634830888024894859152782786555 _ _ midreplayChain113 rw114 (by decide +kernel)
private theorem smallPrime811 : IsPrimeNat 811 :=
  primeNatOfCompact 811 3 10 [2,3,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime523907 : IsPrimeNat 523907 :=
  primeNatOfCompact 523907 2 19 [2,17,19,811]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime811 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19908467 : IsPrimeNat 19908467 :=
  primeNatOfCompact 19908467 2 25 [2,19,523907]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime523907 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119450803 : IsPrimeNat 119450803 :=
  primeNatOfCompact 119450803 2 27 [2,3,19908467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19908467 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw115 : intervalExcluded (runQ 119450803 648 3) 2790334440523710307785976407867899781593241776401058838022701062935860694226103205816691965746419207950299372177103050493802681661430719146844124116622634095230432922644772657050389702716585958738084495370 :=
  replay_one_prime 119450803 648 3 3 3 678 24 2790334440523710307785976407867899781593241776401058838022701062935860694226103205816691965746419207950299372177103050493802681661430719146844124116622634095230432922644772657050389702716585958738084495370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119450803.2 (lucasChecks_of_half (119450803) (runP 119450803 648) 3 678 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119450803 648) (runQ 119450803 648 3) 3 678 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain115 : intervalExcluded (runQ 116063459 497 3) 2790334440523710307785976407867899781593241776401058838022701062935860694226103205816691965746419207950299372177103050493802681661430719146844124116622634095230432922644772657050389702716585958738084495370 :=
  intervalExcluded_join _ 1116306107694506250324817348505427984364355320811516142191100837984391245102619451034176153059952293197540994197742556660988864760732753594193621534563826049948715845232302191691151062592060103149821624330 _ _ midreplayChain114 rw115 (by decide +kernel)
private theorem smallPrime8893 : IsPrimeNat 8893 :=
  primeNatOfCompact 8893 5 14 [2,2,3,3,13,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6189529 : IsPrimeNat 6189529 :=
  primeNatOfCompact 6189529 7 23 [2,2,2,3,29,8893]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime8893 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74274349 : IsPrimeNat 74274349 :=
  primeNatOfCompact 74274349 2 27 [2,2,3,6189529]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6189529 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw116 : intervalExcluded (runQ 74274349 650 3) 6940104841728951865661146841306599982423901017786953114240096608514857177421632717491160242408603506888241185739472736113505162953387766618318429328176093586861677616938509734603222562365795183070040555530 :=
  replay_one_prime 74274349 650 3 3 3 680 24 6940104841728951865661146841306599982423901017786953114240096608514857177421632717491160242408603506888241185739472736113505162953387766618318429328176093586861677616938509734603222562365795183070040555530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74274349.2 (lucasChecks_of_half (74274349) (runP 74274349 650) 3 680 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74274349 650) (runQ 74274349 650 3) 3 680 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain116 : intervalExcluded (runQ 116063459 497 3) 6940104841728951865661146841306599982423901017786953114240096608514857177421632717491160242408603506888241185739472736113505162953387766618318429328176093586861677616938509734603222562365795183070040555530 :=
  intervalExcluded_join _ 2790334440523710307785976407867899781593241776401058838022701062935860694226103205816691965746419207950299372177103050493802681661430719146844124116622634095230432922644772657050389702716585958738084495370 _ _ midreplayChain115 rw116 (by decide +kernel)
private theorem smallPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13499 : IsPrimeNat 13499 :=
  primeNatOfCompact 13499 6 14 [2,17,397]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime397 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92603141 : IsPrimeNat 92603141 :=
  primeNatOfCompact 92603141 2 27 [2,2,5,7,7,7,13499]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13499 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw117 : intervalExcluded (runQ 92603141 651 3) 17305449751256892561873069777217965314054735847504196292541447225391988822295499917153015455749281361226505526559097355346048488670039875538491348984442154242330624260547899390766381486484412671592874639370 :=
  replay_one_prime 92603141 651 3 3 3 681 24 17305449751256892561873069777217965314054735847504196292541447225391988822295499917153015455749281361226505526559097355346048488670039875538491348984442154242330624260547899390766381486484412671592874639370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92603141.2 (lucasChecks_of_half (92603141) (runP 92603141 651) 3 681 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92603141 651) (runQ 92603141 651 3) 3 681 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain117 : intervalExcluded (runQ 116063459 497 3) 17305449751256892561873069777217965314054735847504196292541447225391988822295499917153015455749281361226505526559097355346048488670039875538491348984442154242330624260547899390766381486484412671592874639370 :=
  intervalExcluded_join _ 6940104841728951865661146841306599982423901017786953114240096608514857177421632717491160242408603506888241185739472736113505162953387766618318429328176093586861677616938509734603222562365795183070040555530 _ _ midreplayChain116 rw117 (by decide +kernel)
private theorem smallPrime17977 : IsPrimeNat 17977 :=
  primeNatOfCompact 17977 5 15 [2,2,2,3,7,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime107 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115520203 : IsPrimeNat 115520203 :=
  primeNatOfCompact 115520203 7 27 [2,3,3,3,7,17,17977]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime17977 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw118 : intervalExcluded (runQ 115520203 654 1) 43176269113193379345453672697719489414005121882746111151159232695812538439172534685751091909728947530041173169465792050970250710156930993092367243750978198457249844423640408241550007788485729834113968373755 :=
  replay_one_prime 115520203 654 1 3 2 682 6 43176269113193379345453672697719489414005121882746111151159232695812538439172534685751091909728947530041173169465792050970250710156930993092367243750978198457249844423640408241550007788485729834113968373755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115520203.2 (lucasChecks_of_half (115520203) (runP 115520203 654) 3 682 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115520203 654) (runQ 115520203 654 1) 2 682 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain118 : intervalExcluded (runQ 116063459 497 3) 43176269113193379345453672697719489414005121882746111151159232695812538439172534685751091909728947530041173169465792050970250710156930993092367243750978198457249844423640408241550007788485729834113968373755 :=
  intervalExcluded_join _ 17305449751256892561873069777217965314054735847504196292541447225391988822295499917153015455749281361226505526559097355346048488670039875538491348984442154242330624260547899390766381486484412671592874639370 _ _ midreplayChain117 rw118 (by decide +kernel)
private theorem smallPrime105673 : IsPrimeNat 105673 :=
  primeNatOfCompact 105673 5 17 [2,2,2,3,7,17,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71012257 : IsPrimeNat 71012257 :=
  primeNatOfCompact 71012257 5 27 [2,2,2,2,2,3,7,105673]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime105673 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw119 : intervalExcluded (runQ 71012257 654 3) 106164782919131481954817824799159665471713588122897973467608441793262527541261294371027750937186037401364296760856951673883625110461292870572272365263281534581210161669178145250796251853122186352552323317770 :=
  replay_one_prime 71012257 654 3 3 3 684 24 106164782919131481954817824799159665471713588122897973467608441793262527541261294371027750937186037401364296760856951673883625110461292870572272365263281534581210161669178145250796251853122186352552323317770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71012257.2 (lucasChecks_of_half (71012257) (runP 71012257 654) 3 684 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71012257 654) (runQ 71012257 654 3) 3 684 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain119 : intervalExcluded (runQ 116063459 497 3) 106164782919131481954817824799159665471713588122897973467608441793262527541261294371027750937186037401364296760856951673883625110461292870572272365263281534581210161669178145250796251853122186352552323317770 :=
  intervalExcluded_join _ 43176269113193379345453672697719489414005121882746111151159232695812538439172534685751091909728947530041173169465792050970250710156930993092367243750978198457249844423640408241550007788485729834113968373755 _ _ midreplayChain118 rw119 (by decide +kernel)
private theorem smallPrime2081 : IsPrimeNat 2081 :=
  primeNatOfCompact 2081 3 12 [2,2,2,2,2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12487 : IsPrimeNat 12487 :=
  primeNatOfCompact 12487 3 14 [2,3,2081]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2081 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88457909 : IsPrimeNat 88457909 :=
  primeNatOfCompact 88457909 2 27 [2,2,7,11,23,12487]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime12487 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw120 : intervalExcluded (runQ 88457909 657 1) 264492782040860551433942375825683415886000712587935058965443725912843848192429240002738823774500427792922549658459073992981109912090246413867139775874863941512661443525374738543621195534302302946239698698235 :=
  replay_one_prime 88457909 657 1 3 2 685 6 264492782040860551433942375825683415886000712587935058965443725912843848192429240002738823774500427792922549658459073992981109912090246413867139775874863941512661443525374738543621195534302302946239698698235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88457909.2 (lucasChecks_of_half (88457909) (runP 88457909 657) 3 685 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88457909 657) (runQ 88457909 657 1) 2 685 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain120 : intervalExcluded (runQ 116063459 497 3) 264492782040860551433942375825683415886000712587935058965443725912843848192429240002738823774500427792922549658459073992981109912090246413867139775874863941512661443525374738543621195534302302946239698698235 :=
  intervalExcluded_join _ 106164782919131481954817824799159665471713588122897973467608441793262527541261294371027750937186037401364296760856951673883625110461292870572272365263281534581210161669178145250796251853122186352552323317770 _ _ midreplayChain119 rw120 (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1931 : IsPrimeNat 1931 :=
  primeNatOfCompact 1931 2 11 [2,5,193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime193 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3863 : IsPrimeNat 3863 :=
  primeNatOfCompact 3863 5 12 [2,1931]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1931 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7727 : IsPrimeNat 7727 :=
  primeNatOfCompact 7727 5 13 [2,3863]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3863 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2383 : IsPrimeNat 2383 :=
  primeNatOfCompact 2383 5 12 [2,3,397]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime397 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110480647 : IsPrimeNat 110480647 :=
  primeNatOfCompact 110480647 3 27 [2,3,2383,7727]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2383 (PrimeFactors.cons smallPrime7727 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw121 : intervalExcluded (runQ 110480647 658 1) 660683346849273910808783224616775940391162467319369028008233237368105862829503757255235753371149421231263002320260306351248399549345973036587861792620260994306094098892556052432917160760452276191393312931835 :=
  replay_one_prime 110480647 658 1 3 2 686 6 660683346849273910808783224616775940391162467319369028008233237368105862829503757255235753371149421231263002320260306351248399549345973036587861792620260994306094098892556052432917160760452276191393312931835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110480647.2 (lucasChecks_of_half (110480647) (runP 110480647 658) 3 686 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110480647 658) (runQ 110480647 658 1) 2 686 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain121 : intervalExcluded (runQ 116063459 497 3) 660683346849273910808783224616775940391162467319369028008233237368105862829503757255235753371149421231263002320260306351248399549345973036587861792620260994306094098892556052432917160760452276191393312931835 :=
  intervalExcluded_join _ 264492782040860551433942375825683415886000712587935058965443725912843848192429240002738823774500427792922549658459073992981109912090246413867139775874863941512661443525374738543621195534302302946239698698235 _ _ midreplayChain120 rw121 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4271 : IsPrimeNat 4271 :=
  primeNatOfCompact 4271 7 13 [2,5,7,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67985779 : IsPrimeNat 67985779 :=
  primeNatOfCompact 67985779 7 27 [2,3,7,379,4271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime379 (PrimeFactors.cons smallPrime4271 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw122 : intervalExcluded (runQ 67985779 658 3) 1626242178247746228738564413646255665970194582813018651406433383981271827234355610550474220940775972385699528592431375245956699216851433442652495904214785957262338326476797715560688865870511434973585101291530 :=
  replay_one_prime 67985779 658 3 3 3 688 24 1626242178247746228738564413646255665970194582813018651406433383981271827234355610550474220940775972385699528592431375245956699216851433442652495904214785957262338326476797715560688865870511434973585101291530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67985779.2 (lucasChecks_of_half (67985779) (runP 67985779 658) 3 688 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67985779 658) (runQ 67985779 658 3) 3 688 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain122 : intervalExcluded (runQ 116063459 497 3) 1626242178247746228738564413646255665970194582813018651406433383981271827234355610550474220940775972385699528592431375245956699216851433442652495904214785957262338326476797715560688865870511434973585101291530 :=
  intervalExcluded_join _ 660683346849273910808783224616775940391162467319369028008233237368105862829503757255235753371149421231263002320260306351248399549345973036587861792620260994306094098892556052432917160760452276191393312931835 _ _ midreplayChain121 rw122 (by decide +kernel)
private theorem smallPrime2551 : IsPrimeNat 2551 :=
  primeNatOfCompact 2551 6 12 [2,3,5,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83366681 : IsPrimeNat 83366681 :=
  primeNatOfCompact 83366681 3 27 [2,2,2,5,19,43,2551]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime2551 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw123 : intervalExcluded (runQ 83366681 659 3) 3988316818513618820789004473138402751827842328416976984520551960436231771215966692837971858082061261145317510063850425969847861371837874394477186762851702159134456415582589678193631783531632817101209138626570 :=
  replay_one_prime 83366681 659 3 3 3 689 24 3988316818513618820789004473138402751827842328416976984520551960436231771215966692837971858082061261145317510063850425969847861371837874394477186762851702159134456415582589678193631783531632817101209138626570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83366681.2 (lucasChecks_of_half (83366681) (runP 83366681 659) 3 689 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83366681 659) (runQ 83366681 659 3) 3 689 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain123 : intervalExcluded (runQ 116063459 497 3) 3988316818513618820789004473138402751827842328416976984520551960436231771215966692837971858082061261145317510063850425969847861371837874394477186762851702159134456415582589678193631783531632817101209138626570 :=
  intervalExcluded_join _ 1626242178247746228738564413646255665970194582813018651406433383981271827234355610550474220940775972385699528592431375245956699216851433442652495904214785957262338326476797715560688865870511434973585101291530 _ _ midreplayChain122 rw123 (by decide +kernel)
private theorem smallPrime41201 : IsPrimeNat 41201 :=
  primeNatOfCompact 41201 3 16 [2,2,2,2,5,5,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2472061 : IsPrimeNat 2472061 :=
  primeNatOfCompact 2472061 2 22 [2,2,3,5,41201]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41201 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103826563 : IsPrimeNat 103826563 :=
  primeNatOfCompact 103826563 2 27 [2,3,7,2472061]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime2472061 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw124 : intervalExcluded (runQ 103826563 662 1) 9934262044601819061373818699525441849652784825761552175811655808032130377764616836307621120610143822330260709638842411743253760555452399300969472048335193142272502476216845646670780538130081901128489642229755 :=
  replay_one_prime 103826563 662 1 3 2 690 6 9934262044601819061373818699525441849652784825761552175811655808032130377764616836307621120610143822330260709638842411743253760555452399300969472048335193142272502476216845646670780538130081901128489642229755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103826563.2 (lucasChecks_of_half (103826563) (runP 103826563 662) 3 690 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103826563 662) (runQ 103826563 662 1) 2 690 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain124 : intervalExcluded (runQ 116063459 497 3) 9934262044601819061373818699525441849652784825761552175811655808032130377764616836307621120610143822330260709638842411743253760555452399300969472048335193142272502476216845646670780538130081901128489642229755 :=
  intervalExcluded_join _ 3988316818513618820789004473138402751827842328416976984520551960436231771215966692837971858082061261145317510063850425969847861371837874394477186762851702159134456415582589678193631783531632817101209138626570 _ _ midreplayChain123 rw124 (by decide +kernel)
private theorem smallPrime32077 : IsPrimeNat 32077 :=
  primeNatOfCompact 32077 2 15 [2,2,3,3,3,3,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime577387 : IsPrimeNat 577387 :=
  primeNatOfCompact 577387 2 20 [2,3,3,32077]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime32077 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9238193 : IsPrimeNat 9238193 :=
  primeNatOfCompact 9238193 3 24 [2,2,2,2,577387]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime577387 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129334703 : IsPrimeNat 129334703 :=
  primeNatOfCompact 129334703 5 27 [2,7,9238193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime9238193 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw125 : intervalExcluded (runQ 129334703 661 3) 24749828828731410892654158521629368826715636894631234195388020074786846153531337109418632961405842357477807231155459139808325107999049358770130805147392461590074032457922551000922728024373383486615627885445130 :=
  replay_one_prime 129334703 661 3 3 3 691 24 24749828828731410892654158521629368826715636894631234195388020074786846153531337109418632961405842357477807231155459139808325107999049358770130805147392461590074032457922551000922728024373383486615627885445130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129334703.2 (lucasChecks_of_half (129334703) (runP 129334703 661) 3 691 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129334703 661) (runQ 129334703 661 3) 3 691 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain125 : intervalExcluded (runQ 116063459 497 3) 24749828828731410892654158521629368826715636894631234195388020074786846153531337109418632961405842357477807231155459139808325107999049358770130805147392461590074032457922551000922728024373383486615627885445130 :=
  intervalExcluded_join _ 9934262044601819061373818699525441849652784825761552175811655808032130377764616836307621120610143822330260709638842411743253760555452399300969472048335193142272502476216845646670780538130081901128489642229755 _ _ midreplayChain124 rw125 (by decide +kernel)
private theorem smallPrime883 : IsPrimeNat 883 :=
  primeNatOfCompact 883 2 10 [2,3,3,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10597 : IsPrimeNat 10597 :=
  primeNatOfCompact 10597 5 14 [2,2,3,883]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime883 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1144477 : IsPrimeNat 1144477 :=
  primeNatOfCompact 1144477 2 21 [2,2,3,3,3,10597]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime10597 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80113391 : IsPrimeNat 80113391 :=
  primeNatOfCompact 80113391 7 27 [2,5,7,1144477]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1144477 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw126 : intervalExcluded (runQ 80113391 665 1) 61322836582822834636264997783905703387214831717783211390919290980000869451247034312195845074081753865209133994986161752796943119968198138049639107731754404873627233094531183206238587674439779747472140203458555 :=
  replay_one_prime 80113391 665 1 3 2 693 6 61322836582822834636264997783905703387214831717783211390919290980000869451247034312195845074081753865209133994986161752796943119968198138049639107731754404873627233094531183206238587674439779747472140203458555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80113391.2 (lucasChecks_of_half (80113391) (runP 80113391 665) 3 693 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80113391 665) (runQ 80113391 665 1) 2 693 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain126 : intervalExcluded (runQ 116063459 497 3) 61322836582822834636264997783905703387214831717783211390919290980000869451247034312195845074081753865209133994986161752796943119968198138049639107731754404873627233094531183206238587674439779747472140203458555 :=
  intervalExcluded_join _ 24749828828731410892654158521629368826715636894631234195388020074786846153531337109418632961405842357477807231155459139808325107999049358770130805147392461590074032457922551000922728024373383486615627885445130 _ _ midreplayChain125 rw126 (by decide +kernel)
private theorem smallPrime419 : IsPrimeNat 419 :=
  primeNatOfCompact 419 2 9 [2,11,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97090681 : IsPrimeNat 97090681 :=
  primeNatOfCompact 97090681 11 27 [2,2,2,3,5,419,1931]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime419 (PrimeFactors.cons smallPrime1931 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw127 : intervalExcluded (runQ 97090681 664 3) 148636223991017479641708236549440169912385676067062791145897473676665160649951039036693908103655053933431354241226838847832788958739171471749871947722407618320142933440272674345527776393576062937395275675729930 :=
  replay_one_prime 97090681 664 3 3 3 694 24 148636223991017479641708236549440169912385676067062791145897473676665160649951039036693908103655053933431354241226838847832788958739171471749871947722407618320142933440272674345527776393576062937395275675729930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97090681.2 (lucasChecks_of_half (97090681) (runP 97090681 664) 3 694 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97090681 664) (runQ 97090681 664 3) 3 694 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain127 : intervalExcluded (runQ 116063459 497 3) 148636223991017479641708236549440169912385676067062791145897473676665160649951039036693908103655053933431354241226838847832788958739171471749871947722407618320142933440272674345527776393576062937395275675729930 :=
  intervalExcluded_join _ 61322836582822834636264997783905703387214831717783211390919290980000869451247034312195845074081753865209133994986161752796943119968198138049639107731754404873627233094531183206238587674439779747472140203458555 _ _ midreplayChain126 rw127 (by decide +kernel)
private theorem smallPrime281 : IsPrimeNat 281 :=
  primeNatOfCompact 281 3 9 [2,2,2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8622767 : IsPrimeNat 8622767 :=
  primeNatOfCompact 8622767 5 24 [2,67,229,281]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime229 (PrimeFactors.cons smallPrime281 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime120718739 : IsPrimeNat 120718739 :=
  primeNatOfCompact 120718739 2 27 [2,7,8622767]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime8622767 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw128 : intervalExcluded (runQ 120718739 665 3) 369616884856687275049707193261156103493989073914896107916950506208370542151095012800445046116323345220347625887250822736871876837533270777540815991197403790536827179627479367729427368126225626502444526558248970 :=
  replay_one_prime 120718739 665 3 3 3 695 24 369616884856687275049707193261156103493989073914896107916950506208370542151095012800445046116323345220347625887250822736871876837533270777540815991197403790536827179627479367729427368126225626502444526558248970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120718739.2 (lucasChecks_of_half (120718739) (runP 120718739 665) 3 695 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120718739 665) (runQ 120718739 665 3) 3 695 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain128 : intervalExcluded (runQ 116063459 497 3) 369616884856687275049707193261156103493989073914896107916950506208370542151095012800445046116323345220347625887250822736871876837533270777540815991197403790536827179627479367729427368126225626502444526558248970 :=
  intervalExcluded_join _ 148636223991017479641708236549440169912385676067062791145897473676665160649951039036693908103655053933431354241226838847832788958739171471749871947722407618320142933440272674345527776393576062937395275675729930 _ _ midreplayChain127 rw128 (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2617 : IsPrimeNat 2617 :=
  primeNatOfCompact 2617 5 12 [2,2,2,3,109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime109 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73277 : IsPrimeNat 73277 :=
  primeNatOfCompact 73277 3 17 [2,2,7,2617]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime2617 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9379457 : IsPrimeNat 9379457 :=
  primeNatOfCompact 9379457 3 24 [2,2,2,2,2,2,2,73277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73277 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75035657 : IsPrimeNat 75035657 :=
  primeNatOfCompact 75035657 3 27 [2,2,2,9379457]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime9379457 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw129 : intervalExcluded (runQ 75035657 667 3) 918977319453771979075907574017214371506364582288282237417714665486280884022607544132971896856332160098080344488690307073261240852669649975441707429220360233127392429730563358900632015419982106169864387213393930 :=
  replay_one_prime 75035657 667 3 3 3 697 24 918977319453771979075907574017214371506364582288282237417714665486280884022607544132971896856332160098080344488690307073261240852669649975441707429220360233127392429730563358900632015419982106169864387213393930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75035657.2 (lucasChecks_of_half (75035657) (runP 75035657 667) 3 697 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75035657 667) (runQ 75035657 667 3) 3 697 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain129 : intervalExcluded (runQ 116063459 497 3) 918977319453771979075907574017214371506364582288282237417714665486280884022607544132971896856332160098080344488690307073261240852669649975441707429220360233127392429730563358900632015419982106169864387213393930 :=
  intervalExcluded_join _ 369616884856687275049707193261156103493989073914896107916950506208370542151095012800445046116323345220347625887250822736871876837533270777540815991197403790536827179627479367729427368126225626502444526558248970 _ _ midreplayChain128 rw129 (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92951917 : IsPrimeNat 92951917 :=
  primeNatOfCompact 92951917 2 27 [2,2,3,101,271,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime271 (PrimeFactors.cons smallPrime283 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw130 : intervalExcluded (runQ 92951917 670 1) 2276802974424532548198771619197509440917316566565148636068468299436987547676327870783402102281115440086503834843323857663518339795555026137408502395045979249565524069569848843990871122641356945117077402854359035 :=
  replay_one_prime 92951917 670 1 3 2 698 6 2276802974424532548198771619197509440917316566565148636068468299436987547676327870783402102281115440086503834843323857663518339795555026137408502395045979249565524069569848843990871122641356945117077402854359035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92951917.2 (lucasChecks_of_half (92951917) (runP 92951917 670) 3 698 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92951917 670) (runQ 92951917 670 1) 2 698 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain130 : intervalExcluded (runQ 116063459 497 3) 2276802974424532548198771619197509440917316566565148636068468299436987547676327870783402102281115440086503834843323857663518339795555026137408502395045979249565524069569848843990871122641356945117077402854359035 :=
  intervalExcluded_join _ 918977319453771979075907574017214371506364582288282237417714665486280884022607544132971896856332160098080344488690307073261240852669649975441707429220360233127392429730563358900632015419982106169864387213393930 _ _ midreplayChain129 rw130 (by decide +kernel)
private theorem smallPrime991 : IsPrimeNat 991 :=
  primeNatOfCompact 991 6 10 [2,3,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2311013 : IsPrimeNat 2311013 :=
  primeNatOfCompact 2311013 2 22 [2,2,11,53,991]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime991 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115550651 : IsPrimeNat 115550651 :=
  primeNatOfCompact 115550651 2 27 [2,5,5,2311013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2311013 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw131 : intervalExcluded (runQ 115550651 671 1) 5660691557194911565192505669325707687699264264548470986552619298272392695524358529549551794899538739112761158656739801436282010489694153946272413180733477013062307760580458472841234598277508026685443509835530235 :=
  replay_one_prime 115550651 671 1 3 2 699 6 5660691557194911565192505669325707687699264264548470986552619298272392695524358529549551794899538739112761158656739801436282010489694153946272413180733477013062307760580458472841234598277508026685443509835530235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115550651.2 (lucasChecks_of_half (115550651) (runP 115550651 671) 3 699 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115550651 671) (runQ 115550651 671 1) 2 699 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain131 : intervalExcluded (runQ 116063459 497 3) 5660691557194911565192505669325707687699264264548470986552619298272392695524358529549551794899538739112761158656739801436282010489694153946272413180733477013062307760580458472841234598277508026685443509835530235 :=
  intervalExcluded_join _ 2276802974424532548198771619197509440917316566565148636068468299436987547676327870783402102281115440086503834843323857663518339795555026137408502395045979249565524069569848843990871122641356945117077402854359035 _ _ midreplayChain130 rw131 (by decide +kernel)
private theorem smallPrime1993 : IsPrimeNat 1993 :=
  primeNatOfCompact 1993 5 11 [2,2,2,3,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11959 : IsPrimeNat 11959 :=
  primeNatOfCompact 11959 3 14 [2,3,1993]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1993 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime431 : IsPrimeNat 431 :=
  primeNatOfCompact 431 7 9 [2,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72160607 : IsPrimeNat 72160607 :=
  primeNatOfCompact 72160607 5 27 [2,7,431,11959]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime431 (PrimeFactors.cons smallPrime11959 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw132 : intervalExcluded (runQ 72160607 671 3) 14140255732768135970280644492413438586302567617147435969409669392628516069594584794781401762864675489691234596495476211993010119869136778575638235823579337739364983995608871324784366753281420583359372046599454730 :=
  replay_one_prime 72160607 671 3 3 3 701 24 14140255732768135970280644492413438586302567617147435969409669392628516069594584794781401762864675489691234596495476211993010119869136778575638235823579337739364983995608871324784366753281420583359372046599454730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72160607.2 (lucasChecks_of_half (72160607) (runP 72160607 671) 3 701 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72160607 671) (runQ 72160607 671 3) 3 701 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain132 : intervalExcluded (runQ 116063459 497 3) 14140255732768135970280644492413438586302567617147435969409669392628516069594584794781401762864675489691234596495476211993010119869136778575638235823579337739364983995608871324784366753281420583359372046599454730 :=
  intervalExcluded_join _ 5660691557194911565192505669325707687699264264548470986552619298272392695524358529549551794899538739112761158656739801436282010489694153946272413180733477013062307760580458472841234598277508026685443509835530235 _ _ midreplayChain131 rw132 (by decide +kernel)
private theorem smallPrime6073 : IsPrimeNat 6073 :=
  primeNatOfCompact 6073 10 13 [2,2,2,3,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1237 : IsPrimeNat 1237 :=
  primeNatOfCompact 1237 2 11 [2,2,3,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90147613 : IsPrimeNat 90147613 :=
  primeNatOfCompact 90147613 5 27 [2,2,3,1237,6073]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1237 (PrimeFactors.cons smallPrime6073 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw133 : intervalExcluded (runQ 90147613 672 3) 35329810945703750529156137533395973170715456050887687840891435818011356789337808562936235437050648352092462467703059809611962798235512430185165346822173112078299713941911332080492571314564468196308684354051112970 :=
  replay_one_prime 90147613 672 3 3 3 702 24 35329810945703750529156137533395973170715456050887687840891435818011356789337808562936235437050648352092462467703059809611962798235512430185165346822173112078299713941911332080492571314564468196308684354051112970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90147613.2 (lucasChecks_of_half (90147613) (runP 90147613 672) 3 702 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90147613 672) (runQ 90147613 672 3) 3 702 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain133 : intervalExcluded (runQ 116063459 497 3) 35329810945703750529156137533395973170715456050887687840891435818011356789337808562936235437050648352092462467703059809611962798235512430185165346822173112078299713941911332080492571314564468196308684354051112970 :=
  intervalExcluded_join _ 14140255732768135970280644492413438586302567617147435969409669392628516069594584794781401762864675489691234596495476211993010119869136778575638235823579337739364983995608871324784366753281420583359372046599454730 _ _ midreplayChain132 rw133 (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15823 : IsPrimeNat 15823 :=
  primeNatOfCompact 15823 3 14 [2,3,3,3,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime293 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112659761 : IsPrimeNat 112659761 :=
  primeNatOfCompact 112659761 3 27 [2,2,2,2,5,89,15823]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime15823 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw134 : intervalExcluded (runQ 112659761 675 1) 88305123671287192294672383309706045256577464290685339610654697783378888826984800162465749205757818307219752374650162664198091004142373733116813946442888783031170421762894566168489138954223642196454773828605706235 :=
  replay_one_prime 112659761 675 1 3 2 703 6 88305123671287192294672383309706045256577464290685339610654697783378888826984800162465749205757818307219752374650162664198091004142373733116813946442888783031170421762894566168489138954223642196454773828605706235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112659761.2 (lucasChecks_of_half (112659761) (runP 112659761 675) 3 703 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112659761 675) (runQ 112659761 675 1) 2 703 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain134 : intervalExcluded (runQ 116063459 497 3) 88305123671287192294672383309706045256577464290685339610654697783378888826984800162465749205757818307219752374650162664198091004142373733116813946442888783031170421762894566168489138954223642196454773828605706235 :=
  intervalExcluded_join _ 35329810945703750529156137533395973170715456050887687840891435818011356789337808562936235437050648352092462467703059809611962798235512430185165346822173112078299713941911332080492571314564468196308684354051112970 _ _ midreplayChain133 rw134 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47059 : IsPrimeNat 47059 :=
  primeNatOfCompact 47059 2 16 [2,3,11,23,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69647321 : IsPrimeNat 69647321 :=
  primeNatOfCompact 69647321 3 27 [2,2,2,5,37,47059]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime47059 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw135 : intervalExcluded (runQ 69647321 675 3) 218364223026492575816338686186495259815982674304427084941438239219306631930679272044118900143553822021781520064746884800354570315579356966409863817310412481314292132049728162980658307832143130992285016291603906570 :=
  replay_one_prime 69647321 675 3 3 3 705 24 218364223026492575816338686186495259815982674304427084941438239219306631930679272044118900143553822021781520064746884800354570315579356966409863817310412481314292132049728162980658307832143130992285016291603906570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69647321.2 (lucasChecks_of_half (69647321) (runP 69647321 675) 3 705 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69647321 675) (runQ 69647321 675 3) 3 705 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain135 : intervalExcluded (runQ 116063459 497 3) 218364223026492575816338686186495259815982674304427084941438239219306631930679272044118900143553822021781520064746884800354570315579356966409863817310412481314292132049728162980658307832143130992285016291603906570 :=
  intervalExcluded_join _ 88305123671287192294672383309706045256577464290685339610654697783378888826984800162465749205757818307219752374650162664198091004142373733116813946442888783031170421762894566168489138954223642196454773828605706235 _ _ midreplayChain134 rw135 (by decide +kernel)
private theorem smallPrime308051 : IsPrimeNat 308051 :=
  primeNatOfCompact 308051 2 19 [2,5,5,61,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86870383 : IsPrimeNat 86870383 :=
  primeNatOfCompact 86870383 3 27 [2,3,47,308051]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime308051 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw136 : intervalExcluded (runQ 86870383 678 1) 544726872920462488652560787707474136669202952923051827490572750438650414428952344416343070913216475337105787323729126082643726069946311547740450915193064271337957159473412066029537842338836651021192025761130741755 :=
  replay_one_prime 86870383 678 1 3 2 706 6 544726872920462488652560787707474136669202952923051827490572750438650414428952344416343070913216475337105787323729126082643726069946311547740450915193064271337957159473412066029537842338836651021192025761130741755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86870383.2 (lucasChecks_of_half (86870383) (runP 86870383 678) 3 706 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86870383 678) (runQ 86870383 678 1) 2 706 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain136 : intervalExcluded (runQ 116063459 497 3) 544726872920462488652560787707474136669202952923051827490572750438650414428952344416343070913216475337105787323729126082643726069946311547740450915193064271337957159473412066029537842338836651021192025761130741755 :=
  intervalExcluded_join _ 218364223026492575816338686186495259815982674304427084941438239219306631930679272044118900143553822021781520064746884800354570315579356966409863817310412481314292132049728162980658307832143130992285016291603906570 _ _ midreplayChain135 rw136 (by decide +kernel)
private theorem smallPrime821 : IsPrimeNat 821 :=
  primeNatOfCompact 821 2 10 [2,2,5,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime267647 : IsPrimeNat 267647 :=
  primeNatOfCompact 267647 5 19 [2,163,821]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime163 (PrimeFactors.cons smallPrime821 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108129389 : IsPrimeNat 108129389 :=
  primeNatOfCompact 108129389 2 27 [2,2,101,267647]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime267647 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw137 : intervalExcluded (runQ 108129389 677 3) 1356065943459009602741611747243427927130087832502484952135851289270377714273445782133980872911076482831549569930612038508457585702751326201953530883922011871353290111821784150416410224517526026004230228781731676170 :=
  replay_one_prime 108129389 677 3 3 3 707 24 1356065943459009602741611747243427927130087832502484952135851289270377714273445782133980872911076482831549569930612038508457585702751326201953530883922011871353290111821784150416410224517526026004230228781731676170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108129389.2 (lucasChecks_of_half (108129389) (runP 108129389 677) 3 707 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108129389 677) (runQ 108129389 677 3) 3 707 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain137 : intervalExcluded (runQ 116063459 497 3) 1356065943459009602741611747243427927130087832502484952135851289270377714273445782133980872911076482831549569930612038508457585702751326201953530883922011871353290111821784150416410224517526026004230228781731676170 :=
  intervalExcluded_join _ 544726872920462488652560787707474136669202952923051827490572750438650414428952344416343070913216475337105787323729126082643726069946311547740450915193064271337957159473412066029537842338836651021192025761130741755 _ _ midreplayChain136 rw137 (by decide +kernel)
private theorem smallPrime2129 : IsPrimeNat 2129 :=
  primeNatOfCompact 2129 3 12 [2,2,2,2,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4259 : IsPrimeNat 4259 :=
  primeNatOfCompact 4259 2 13 [2,2129]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2129 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1583 : IsPrimeNat 1583 :=
  primeNatOfCompact 1583 5 11 [2,7,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime113 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67419971 : IsPrimeNat 67419971 :=
  primeNatOfCompact 67419971 2 27 [2,5,1583,4259]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1583 (PrimeFactors.cons smallPrime4259 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw138 : intervalExcluded (runQ 67419971 681 1) 3382093524345876664689596442366329871250845036949959752419778566691853836531417030444713178439192403141575872209333788004335941741407936106889393245036329822534909545955593796588789205535050000696866895337315368955 :=
  replay_one_prime 67419971 681 1 3 2 709 6 3382093524345876664689596442366329871250845036949959752419778566691853836531417030444713178439192403141575872209333788004335941741407936106889393245036329822534909545955593796588789205535050000696866895337315368955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67419971.2 (lucasChecks_of_half (67419971) (runP 67419971 681) 3 709 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67419971 681) (runQ 67419971 681 1) 2 709 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain138 : intervalExcluded (runQ 116063459 497 3) 3382093524345876664689596442366329871250845036949959752419778566691853836531417030444713178439192403141575872209333788004335941741407936106889393245036329822534909545955593796588789205535050000696866895337315368955 :=
  intervalExcluded_join _ 1356065943459009602741611747243427927130087832502484952135851289270377714273445782133980872911076482831549569930612038508457585702751326201953530883922011871353290111821784150416410224517526026004230228781731676170 _ _ midreplayChain137 rw138 (by decide +kernel)
private theorem smallPrime331 : IsPrimeNat 331 :=
  primeNatOfCompact 331 3 9 [2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1987 : IsPrimeNat 1987 :=
  primeNatOfCompact 1987 2 11 [2,3,331]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime331 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime437141 : IsPrimeNat 437141 :=
  primeNatOfCompact 437141 3 19 [2,2,5,11,1987]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1987 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83931073 : IsPrimeNat 83931073 :=
  primeNatOfCompact 83931073 5 27 [2,2,2,2,2,2,3,437141]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime437141 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw139 : intervalExcluded (runQ 83931073 682 1) 8420731551032588002538863190694304071001017669020794130196417958258966111369238932947581488685062876966263716293804559552790203449415800198628666493340707191560629361587705153413394906128757773186784262005677096955 :=
  replay_one_prime 83931073 682 1 3 2 710 6 8420731551032588002538863190694304071001017669020794130196417958258966111369238932947581488685062876966263716293804559552790203449415800198628666493340707191560629361587705153413394906128757773186784262005677096955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83931073.2 (lucasChecks_of_half (83931073) (runP 83931073 682) 3 710 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83931073 682) (runQ 83931073 682 1) 2 710 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain139 : intervalExcluded (runQ 116063459 497 3) 8420731551032588002538863190694304071001017669020794130196417958258966111369238932947581488685062876966263716293804559552790203449415800198628666493340707191560629361587705153413394906128757773186784262005677096955 :=
  intervalExcluded_join _ 3382093524345876664689596442366329871250845036949959752419778566691853836531417030444713178439192403141575872209333788004335941741407936106889393245036329822534909545955593796588789205535050000696866895337315368955 _ _ midreplayChain138 rw139 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime389 : IsPrimeNat 389 :=
  primeNatOfCompact 389 2 9 [2,2,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime51349 : IsPrimeNat 51349 :=
  primeNatOfCompact 51349 10 16 [2,2,3,11,389]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime389 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104341169 : IsPrimeNat 104341169 :=
  primeNatOfCompact 104341169 3 27 [2,2,2,2,127,51349]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime127 (PrimeFactors.cons smallPrime51349 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw140 : intervalExcluded (runQ 104341169 681 3) 20936917460114524909750169719577244256360339484168985778438277546560943615999061060593453112464313030316272251645821689930456317165393011472529304107104650113412537975388086644251002599814727748616913910977276149770 :=
  replay_one_prime 104341169 681 3 3 3 711 24 20936917460114524909750169719577244256360339484168985778438277546560943615999061060593453112464313030316272251645821689930456317165393011472529304107104650113412537975388086644251002599814727748616913910977276149770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104341169.2 (lucasChecks_of_half (104341169) (runP 104341169 681) 3 711 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104341169 681) (runQ 104341169 681 3) 3 711 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain140 : intervalExcluded (runQ 116063459 497 3) 20936917460114524909750169719577244256360339484168985778438277546560943615999061060593453112464313030316272251645821689930456317165393011472529304107104650113412537975388086644251002599814727748616913910977276149770 :=
  intervalExcluded_join _ 8420731551032588002538863190694304071001017669020794130196417958258966111369238932947581488685062876966263716293804559552790203449415800198628666493340707191560629361587705153413394906128757773186784262005677096955 _ _ midreplayChain139 rw140 (by decide +kernel)
private theorem smallPrime5153 : IsPrimeNat 5153 :=
  primeNatOfCompact 5153 5 13 [2,2,2,2,2,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129422749 : IsPrimeNat 129422749 :=
  primeNatOfCompact 129422749 10 27 [2,2,3,7,13,23,5153]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime5153 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw141 : intervalExcluded (runQ 129422749 682 3) 51939487342222889387962365426905387067354322446097802871796209354351642711930874837732750976131723361850628570979917188288838807086032383059907648161359477357609678224740236815808529085469014745513958085998065745930 :=
  replay_one_prime 129422749 682 3 3 3 712 24 51939487342222889387962365426905387067354322446097802871796209354351642711930874837732750976131723361850628570979917188288838807086032383059907648161359477357609678224740236815808529085469014745513958085998065745930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129422749.2 (lucasChecks_of_half (129422749) (runP 129422749 682) 3 712 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129422749 682) (runQ 129422749 682 3) 3 712 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain141 : intervalExcluded (runQ 116063459 497 3) 51939487342222889387962365426905387067354322446097802871796209354351642711930874837732750976131723361850628570979917188288838807086032383059907648161359477357609678224740236815808529085469014745513958085998065745930 :=
  intervalExcluded_join _ 20936917460114524909750169719577244256360339484168985778438277546560943615999061060593453112464313030316272251645821689930456317165393011472529304107104650113412537975388086644251002599814727748616913910977276149770 _ _ midreplayChain140 rw141 (by decide +kernel)
private theorem smallPrime101399 : IsPrimeNat 101399 :=
  primeNatOfCompact 101399 7 17 [2,11,11,419]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime419 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime202799 : IsPrimeNat 202799 :=
  primeNatOfCompact 202799 7 18 [2,101399]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime101399 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime405599 : IsPrimeNat 405599 :=
  primeNatOfCompact 405599 19 19 [2,202799]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime202799 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80308603 : IsPrimeNat 80308603 :=
  primeNatOfCompact 80308603 2 27 [2,3,3,11,405599]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime405599 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw142 : intervalExcluded (runQ 80308603 684 3) 128916676587980777981181116281505355710022587811286788538337774727486661466302187439587422710053084938651317789804742609729750218464785089561095585532781356928209419427751714857076673169378721015997782302926003240970 :=
  replay_one_prime 80308603 684 3 3 3 714 24 128916676587980777981181116281505355710022587811286788538337774727486661466302187439587422710053084938651317789804742609729750218464785089561095585532781356928209419427751714857076673169378721015997782302926003240970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80308603.2 (lucasChecks_of_half (80308603) (runP 80308603 684) 3 714 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80308603 684) (runQ 80308603 684 3) 3 714 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain142 : intervalExcluded (runQ 116063459 497 3) 128916676587980777981181116281505355710022587811286788538337774727486661466302187439587422710053084938651317789804742609729750218464785089561095585532781356928209419427751714857076673169378721015997782302926003240970 :=
  intervalExcluded_join _ 51939487342222889387962365426905387067354322446097802871796209354351642711930874837732750976131723361850628570979917188288838807086032383059907648161359477357609678224740236815808529085469014745513958085998065745930 _ _ midreplayChain141 rw142 (by decide +kernel)
private theorem smallPrime1901 : IsPrimeNat 1901 :=
  primeNatOfCompact 1901 2 11 [2,2,5,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3803 : IsPrimeNat 3803 :=
  primeNatOfCompact 3803 2 12 [2,1901]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1901 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7607 : IsPrimeNat 7607 :=
  primeNatOfCompact 7607 5 13 [2,3803]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3803 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime659 : IsPrimeNat 659 :=
  primeNatOfCompact 659 2 10 [2,7,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1319 : IsPrimeNat 1319 :=
  primeNatOfCompact 1319 13 11 [2,659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime659 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100336331 : IsPrimeNat 100336331 :=
  primeNatOfCompact 100336331 2 27 [2,5,1319,7607]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1319 (PrimeFactors.cons smallPrime7607 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw143 : intervalExcluded (runQ 100336331 687 1) 322133018141321421346534947299995009221952631603113224387919315564748062246029647034514749272199476760307567928781853666652576149711008883819501414877207154988811436429064185009351059723990029218110288393693655203835 :=
  replay_one_prime 100336331 687 1 3 2 715 6 322133018141321421346534947299995009221952631603113224387919315564748062246029647034514749272199476760307567928781853666652576149711008883819501414877207154988811436429064185009351059723990029218110288393693655203835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100336331.2 (lucasChecks_of_half (100336331) (runP 100336331 687) 3 715 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100336331 687) (runQ 100336331 687 1) 2 715 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain143 : intervalExcluded (runQ 116063459 497 3) 322133018141321421346534947299995009221952631603113224387919315564748062246029647034514749272199476760307567928781853666652576149711008883819501414877207154988811436429064185009351059723990029218110288393693655203835 :=
  intervalExcluded_join _ 128916676587980777981181116281505355710022587811286788538337774727486661466302187439587422710053084938651317789804742609729750218464785089561095585532781356928209419427751714857076673169378721015997782302926003240970 _ _ midreplayChain142 rw143 (by decide +kernel)
#print axioms midreplayChain143
end Erdos287
