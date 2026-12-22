module

public import CompactPrime
public import MidReplay336

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1901 : IsPrimeNat 1901 :=
  primeNatOfCompact 1901 2 11 [2,2,5,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3803 : IsPrimeNat 3803 :=
  primeNatOfCompact 3803 2 12 [2,1901]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1901 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87469001 : IsPrimeNat 87469001 :=
  primeNatOfCompact 87469001 3 27 [2,2,2,5,5,5,23,3803]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime3803 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw336 : intervalExcluded (runQ 87469001 939 1) 2032310678979064299963543616386502347562839979846965243727246372160591760267251051719167200716134598842116486890673639842862268239018009420307216685769936509765707847282339190021136117570040602821885766970713963177015267464213281254826458990163370534556854005328337802576966314363077462589435 :=
  replay_one_prime 87469001 939 1 3 2 967 6 2032310678979064299963543616386502347562839979846965243727246372160591760267251051719167200716134598842116486890673639842862268239018009420307216685769936509765707847282339190021136117570040602821885766970713963177015267464213281254826458990163370534556854005328337802576966314363077462589435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87469001.2 (lucasChecks_of_half (87469001) (runP 87469001 939) 3 967 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87469001 939) (runQ 87469001 939 1) 2 967 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain336 : intervalExcluded (runQ 116063459 497 3) 2032310678979064299963543616386502347562839979846965243727246372160591760267251051719167200716134598842116486890673639842862268239018009420307216685769936509765707847282339190021136117570040602821885766970713963177015267464213281254826458990163370534556854005328337802576966314363077462589435 :=
  intervalExcluded_join _ 842732921923878498897362018135580364643961850942581780197780702844986373455204091047611811410149625131242085907507933310030024649363108547548570095633014670647556063730759866874423470417101474284536781176737609193998236331509949660806962929350360736258449124768770276295357038229369200312330 _ _ midreplayChain335 rw336 (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime353963 : IsPrimeNat 353963 :=
  primeNatOfCompact 353963 2 19 [2,7,131,193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime131 (PrimeFactors.cons smallPrime193 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108312679 : IsPrimeNat 108312679 :=
  primeNatOfCompact 108312679 3 27 [2,3,3,17,353963]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime353963 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw337 : intervalExcluded (runQ 108312679 938 3) 5033212033610202984765105787001508539106793252744039355565201890478769999439497825687309614031038422976385307640526088689673071743088798500413000996072722976054876384617060552866708047063897936376646333312249533852796028685647778693407861221788260969563718582517994964046389993671497372139530 :=
  replay_one_prime 108312679 938 3 3 3 968 24 5033212033610202984765105787001508539106793252744039355565201890478769999439497825687309614031038422976385307640526088689673071743088798500413000996072722976054876384617060552866708047063897936376646333312249533852796028685647778693407861221788260969563718582517994964046389993671497372139530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108312679.2 (lucasChecks_of_half (108312679) (runP 108312679 938) 3 968 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108312679 938) (runQ 108312679 938 3) 3 968 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain337 : intervalExcluded (runQ 116063459 497 3) 5033212033610202984765105787001508539106793252744039355565201890478769999439497825687309614031038422976385307640526088689673071743088798500413000996072722976054876384617060552866708047063897936376646333312249533852796028685647778693407861221788260969563718582517994964046389993671497372139530 :=
  intervalExcluded_join _ 2032310678979064299963543616386502347562839979846965243727246372160591760267251051719167200716134598842116486890673639842862268239018009420307216685769936509765707847282339190021136117570040602821885766970713963177015267464213281254826458990163370534556854005328337802576966314363077462589435 _ _ midreplayChain336 rw337 (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15643 : IsPrimeNat 15643 :=
  primeNatOfCompact 15643 5 14 [2,3,3,11,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime79 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime66169891 : IsPrimeNat 66169891 :=
  primeNatOfCompact 66169891 2 26 [2,3,3,5,47,15643]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime15643 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw338 : intervalExcluded (runQ 66169891 940 3) 12299468343641485148374243814220827715590554154555018810215548356475390980846540864175883868358048204685595908142021986964314675768489330786224638793876514028380621271073351385707662498239601163781301091105731790452355933818687534468053203469885775918646997039373026026232756917580578758328330 :=
  replay_one_prime 66169891 940 3 3 3 969 24 12299468343641485148374243814220827715590554154555018810215548356475390980846540864175883868358048204685595908142021986964314675768489330786224638793876514028380621271073351385707662498239601163781301091105731790452355933818687534468053203469885775918646997039373026026232756917580578758328330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime66169891.2 (lucasChecks_of_half (66169891) (runP 66169891 940) 3 969 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 66169891 940) (runQ 66169891 940 3) 3 969 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain338 : intervalExcluded (runQ 116063459 497 3) 12299468343641485148374243814220827715590554154555018810215548356475390980846540864175883868358048204685595908142021986964314675768489330786224638793876514028380621271073351385707662498239601163781301091105731790452355933818687534468053203469885775918646997039373026026232756917580578758328330 :=
  intervalExcluded_join _ 5033212033610202984765105787001508539106793252744039355565201890478769999439497825687309614031038422976385307640526088689673071743088798500413000996072722976054876384617060552866708047063897936376646333312249533852796028685647778693407861221788260969563718582517994964046389993671497372139530 _ _ midreplayChain337 rw338 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2753 : IsPrimeNat 2753 :=
  primeNatOfCompact 2753 3 12 [2,2,2,2,2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81092369 : IsPrimeNat 81092369 :=
  primeNatOfCompact 81092369 3 27 [2,2,2,2,7,263,2753]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime263 (PrimeFactors.cons smallPrime2753 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw339 : intervalExcluded (runQ 81092369 941 3) 30146430962879903107592664146258388383867710176994506947576510798866086838138500912184656781557589965930331436330851787953629711118420774931595052074809952944402396327451385302613452799392025233536585495661421608398693729284353472511646999310065592480611348284032837689452152908873520130293770 :=
  replay_one_prime 81092369 941 3 3 3 971 24 30146430962879903107592664146258388383867710176994506947576510798866086838138500912184656781557589965930331436330851787953629711118420774931595052074809952944402396327451385302613452799392025233536585495661421608398693729284353472511646999310065592480611348284032837689452152908873520130293770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81092369.2 (lucasChecks_of_half (81092369) (runP 81092369 941) 3 971 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81092369 941) (runQ 81092369 941 3) 3 971 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain339 : intervalExcluded (runQ 116063459 497 3) 30146430962879903107592664146258388383867710176994506947576510798866086838138500912184656781557589965930331436330851787953629711118420774931595052074809952944402396327451385302613452799392025233536585495661421608398693729284353472511646999310065592480611348284032837689452152908873520130293770 :=
  intervalExcluded_join _ 12299468343641485148374243814220827715590554154555018810215548356475390980846540864175883868358048204685595908142021986964314675768489330786224638793876514028380621271073351385707662498239601163781301091105731790452355933818687534468053203469885775918646997039373026026232756917580578758328330 _ _ midreplayChain338 rw339 (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3323 : IsPrimeNat 3323 :=
  primeNatOfCompact 3323 2 12 [2,11,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime151 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100906219 : IsPrimeNat 100906219 :=
  primeNatOfCompact 100906219 3 27 [2,3,3,7,241,3323]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime241 (PrimeFactors.cons smallPrime3323 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw340 : intervalExcluded (runQ 100906219 942 3) 75024626911781067184596023607000480374413805327313510346434124225085749071215840922753280167205013685427504594346861095445134214170561514842345778404307746766839751048402722016886554159531700573916365435998915228840110189926593087215659766039744814440266801524416970062455887346052955132395530 :=
  replay_one_prime 100906219 942 3 3 3 972 24 75024626911781067184596023607000480374413805327313510346434124225085749071215840922753280167205013685427504594346861095445134214170561514842345778404307746766839751048402722016886554159531700573916365435998915228840110189926593087215659766039744814440266801524416970062455887346052955132395530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100906219.2 (lucasChecks_of_half (100906219) (runP 100906219 942) 3 972 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100906219 942) (runQ 100906219 942 3) 3 972 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain340 : intervalExcluded (runQ 116063459 497 3) 75024626911781067184596023607000480374413805327313510346434124225085749071215840922753280167205013685427504594346861095445134214170561514842345778404307746766839751048402722016886554159531700573916365435998915228840110189926593087215659766039744814440266801524416970062455887346052955132395530 :=
  intervalExcluded_join _ 30146430962879903107592664146258388383867710176994506947576510798866086838138500912184656781557589965930331436330851787953629711118420774931595052074809952944402396327451385302613452799392025233536585495661421608398693729284353472511646999310065592480611348284032837689452152908873520130293770 _ _ midreplayChain339 rw340 (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2399 : IsPrimeNat 2399 :=
  primeNatOfCompact 2399 11 12 [2,11,109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime109 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4799 : IsPrimeNat 4799 :=
  primeNatOfCompact 4799 7 13 [2,2399]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2399 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime569 : IsPrimeNat 569 :=
  primeNatOfCompact 569 3 10 [2,2,2,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125609027 : IsPrimeNat 125609027 :=
  primeNatOfCompact 125609027 2 27 [2,23,569,4799]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime569 (PrimeFactors.cons smallPrime4799 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw341 : intervalExcluded (runQ 125609027 943 3) 186782747006442381635144527877798309504842586214260323411186841982656191535658976287553132535092194437455493821127891487104822360381451690762352548814116376314628080437977679387483493705409369956572770639483667799505768411151438725696087421039925982562828214976207410007765987940928080649912330 :=
  replay_one_prime 125609027 943 3 3 3 973 24 186782747006442381635144527877798309504842586214260323411186841982656191535658976287553132535092194437455493821127891487104822360381451690762352548814116376314628080437977679387483493705409369956572770639483667799505768411151438725696087421039925982562828214976207410007765987940928080649912330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125609027.2 (lucasChecks_of_half (125609027) (runP 125609027 943) 3 973 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125609027 943) (runQ 125609027 943 3) 3 973 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain341 : intervalExcluded (runQ 116063459 497 3) 186782747006442381635144527877798309504842586214260323411186841982656191535658976287553132535092194437455493821127891487104822360381451690762352548814116376314628080437977679387483493705409369956572770639483667799505768411151438725696087421039925982562828214976207410007765987940928080649912330 :=
  intervalExcluded_join _ 75024626911781067184596023607000480374413805327313510346434124225085749071215840922753280167205013685427504594346861095445134214170561514842345778404307746766839751048402722016886554159531700573916365435998915228840110189926593087215659766039744814440266801524416970062455887346052955132395530 _ _ midreplayChain340 rw341 (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime32971 : IsPrimeNat 32971 :=
  primeNatOfCompact 32971 11 16 [2,3,5,7,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime157 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77481851 : IsPrimeNat 77481851 :=
  primeNatOfCompact 77481851 2 27 [2,5,5,47,32971]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime32971 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw342 : intervalExcluded (runQ 77481851 947 1) 460867290148624896328172486281353483459627373548812616907139663574042703691778139083100292454849305716410187346807548796569350625048435191440394697004876624552467619987579437125224043786023967751268318807871929948945590404847018320745820818753410454551539640264309063943871904063289538788720635 :=
  replay_one_prime 77481851 947 1 3 2 975 6 460867290148624896328172486281353483459627373548812616907139663574042703691778139083100292454849305716410187346807548796569350625048435191440394697004876624552467619987579437125224043786023967751268318807871929948945590404847018320745820818753410454551539640264309063943871904063289538788720635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77481851.2 (lucasChecks_of_half (77481851) (runP 77481851 947) 3 975 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77481851 947) (runQ 77481851 947 1) 2 975 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain342 : intervalExcluded (runQ 116063459 497 3) 460867290148624896328172486281353483459627373548812616907139663574042703691778139083100292454849305716410187346807548796569350625048435191440394697004876624552467619987579437125224043786023967751268318807871929948945590404847018320745820818753410454551539640264309063943871904063289538788720635 :=
  intervalExcluded_join _ 186782747006442381635144527877798309504842586214260323411186841982656191535658976287553132535092194437455493821127891487104822360381451690762352548814116376314628080437977679387483493705409369956572770639483667799505768411151438725696087421039925982562828214976207410007765987940928080649912330 _ _ midreplayChain341 rw342 (by decide +kernel)
private theorem smallPrime967 : IsPrimeNat 967 :=
  primeNatOfCompact 967 5 10 [2,3,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23209 : IsPrimeNat 23209 :=
  primeNatOfCompact 23209 31 15 [2,2,2,3,967]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime967 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime677 : IsPrimeNat 677 :=
  primeNatOfCompact 677 2 10 [2,2,13,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94274959 : IsPrimeNat 94274959 :=
  primeNatOfCompact 94274959 3 27 [2,3,677,23209]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime677 (PrimeFactors.cons smallPrime23209 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw343 : intervalExcluded (runQ 94274959 946 3) 1121507664632398005249454138340155609283612721038169156738480566002912588001841429915131419977793964875543204028582137091357687643086007346086772268874995425180079351051038570160735437095884927497876708020593237329544892484505721306543415105282505491847833190582720750092480419881000382255595530 :=
  replay_one_prime 94274959 946 3 3 3 976 24 1121507664632398005249454138340155609283612721038169156738480566002912588001841429915131419977793964875543204028582137091357687643086007346086772268874995425180079351051038570160735437095884927497876708020593237329544892484505721306543415105282505491847833190582720750092480419881000382255595530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94274959.2 (lucasChecks_of_half (94274959) (runP 94274959 946) 3 976 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94274959 946) (runQ 94274959 946 3) 3 976 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain343 : intervalExcluded (runQ 116063459 497 3) 1121507664632398005249454138340155609283612721038169156738480566002912588001841429915131419977793964875543204028582137091357687643086007346086772268874995425180079351051038570160735437095884927497876708020593237329544892484505721306543415105282505491847833190582720750092480419881000382255595530 :=
  intervalExcluded_join _ 460867290148624896328172486281353483459627373548812616907139663574042703691778139083100292454849305716410187346807548796569350625048435191440394697004876624552467619987579437125224043786023967751268318807871929948945590404847018320745820818753410454551539640264309063943871904063289538788720635 _ _ midreplayChain342 rw343 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117585431 : IsPrimeNat 117585431 :=
  primeNatOfCompact 117585431 13 27 [2,5,17,17,23,29,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw344 : intervalExcluded (runQ 117585431 949 1) 2797624385402362805817763916958284159522810358164269002673356593845379957482070150361497827641185477239817394241916708948945394432378217080079117947630488435276389419751148834124103212771336607555386670546578814997518592750366851112516327593768644015401681630660255403606542009331839617319567355 :=
  replay_one_prime 117585431 949 1 3 2 977 6 2797624385402362805817763916958284159522810358164269002673356593845379957482070150361497827641185477239817394241916708948945394432378217080079117947630488435276389419751148834124103212771336607555386670546578814997518592750366851112516327593768644015401681630660255403606542009331839617319567355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117585431.2 (lucasChecks_of_half (117585431) (runP 117585431 949) 3 977 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117585431 949) (runQ 117585431 949 1) 2 977 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain344 : intervalExcluded (runQ 116063459 497 3) 2797624385402362805817763916958284159522810358164269002673356593845379957482070150361497827641185477239817394241916708948945394432378217080079117947630488435276389419751148834124103212771336607555386670546578814997518592750366851112516327593768644015401681630660255403606542009331839617319567355 :=
  intervalExcluded_join _ 1121507664632398005249454138340155609283612721038169156738480566002912588001841429915131419977793964875543204028582137091357687643086007346086772268874995425180079351051038570160735437095884927497876708020593237329544892484505721306543415105282505491847833190582720750092480419881000382255595530 _ _ midreplayChain343 rw344 (by decide +kernel)
private theorem smallPrime631 : IsPrimeNat 631 :=
  primeNatOfCompact 631 3 10 [2,3,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73322201 : IsPrimeNat 73322201 :=
  primeNatOfCompact 73322201 3 27 [2,2,2,5,5,7,83,631]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime631 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw345 : intervalExcluded (runQ 73322201 951 1) 6978006569843623280952010297594184767997238200919721860171108766650055895576784557974906478996376938583788196818432703922752911407710587573291938932770341141310641301787365300266260186997680342825266510798843157213579384979404160401776161797192404354744566825163195920575398430888024558786314235 :=
  replay_one_prime 73322201 951 1 3 2 979 6 6978006569843623280952010297594184767997238200919721860171108766650055895576784557974906478996376938583788196818432703922752911407710587573291938932770341141310641301787365300266260186997680342825266510798843157213579384979404160401776161797192404354744566825163195920575398430888024558786314235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73322201.2 (lucasChecks_of_half (73322201) (runP 73322201 951) 3 979 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73322201 951) (runQ 73322201 951 1) 2 979 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain345 : intervalExcluded (runQ 116063459 497 3) 6978006569843623280952010297594184767997238200919721860171108766650055895576784557974906478996376938583788196818432703922752911407710587573291938932770341141310641301787365300266260186997680342825266510798843157213579384979404160401776161797192404354744566825163195920575398430888024558786314235 :=
  intervalExcluded_join _ 2797624385402362805817763916958284159522810358164269002673356593845379957482070150361497827641185477239817394241916708948945394432378217080079117947630488435276389419751148834124103212771336607555386670546578814997518592750366851112516327593768644015401681630660255403606542009331839617319567355 _ _ midreplayChain344 rw345 (by decide +kernel)
private theorem smallPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5009 : IsPrimeNat 5009 :=
  primeNatOfCompact 5009 3 13 [2,2,2,2,313]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime313 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88478977 : IsPrimeNat 88478977 :=
  primeNatOfCompact 88478977 7 27 [2,2,2,2,2,2,2,2,3,23,5009]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime5009 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw346 : intervalExcluded (runQ 88478977 952 1) 16840926060008559695910313909551052059154033710545526294620554247380780689697318896333101537207575594526558427758315121675877259198093704267109583333920692318665610749903548402559724822264499618776825060880021736764494412579536344848487670979818661184983914189880291048630264236949941383027752955 :=
  replay_one_prime 88478977 952 1 3 2 980 6 16840926060008559695910313909551052059154033710545526294620554247380780689697318896333101537207575594526558427758315121675877259198093704267109583333920692318665610749903548402559724822264499618776825060880021736764494412579536344848487670979818661184983914189880291048630264236949941383027752955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88478977.2 (lucasChecks_of_half (88478977) (runP 88478977 952) 3 980 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88478977 952) (runQ 88478977 952 1) 2 980 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain346 : intervalExcluded (runQ 116063459 497 3) 16840926060008559695910313909551052059154033710545526294620554247380780689697318896333101537207575594526558427758315121675877259198093704267109583333920692318665610749903548402559724822264499618776825060880021736764494412579536344848487670979818661184983914189880291048630264236949941383027752955 :=
  intervalExcluded_join _ 6978006569843623280952010297594184767997238200919721860171108766650055895576784557974906478996376938583788196818432703922752911407710587573291938932770341141310641301787365300266260186997680342825266510798843157213579384979404160401776161797192404354744566825163195920575398430888024558786314235 _ _ midreplayChain345 rw346 (by decide +kernel)
private theorem smallPrime1277 : IsPrimeNat 1277 :=
  primeNatOfCompact 1277 2 11 [2,2,11,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime355007 : IsPrimeNat 355007 :=
  primeNatOfCompact 355007 5 19 [2,139,1277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime139 (PrimeFactors.cons smallPrime1277 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109342157 : IsPrimeNat 109342157 :=
  primeNatOfCompact 109342157 2 27 [2,2,7,11,355007]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime355007 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw347 : intervalExcluded (runQ 109342157 951 3) 41623970884718690986088091895940770964546609555889451383553607269761406960106523954089584751376410517180624551697130270612370990409793185395574046863180612159569368464032795593687405165022240545180257989833627821097344289726460964973170522368034971354117649615782031364242038809921269588002078730 :=
  replay_one_prime 109342157 951 3 3 3 981 24 41623970884718690986088091895940770964546609555889451383553607269761406960106523954089584751376410517180624551697130270612370990409793185395574046863180612159569368464032795593687405165022240545180257989833627821097344289726460964973170522368034971354117649615782031364242038809921269588002078730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109342157.2 (lucasChecks_of_half (109342157) (runP 109342157 951) 3 981 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109342157 951) (runQ 109342157 951 3) 3 981 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain347 : intervalExcluded (runQ 116063459 497 3) 41623970884718690986088091895940770964546609555889451383553607269761406960106523954089584751376410517180624551697130270612370990409793185395574046863180612159569368464032795593687405165022240545180257989833627821097344289726460964973170522368034971354117649615782031364242038809921269588002078730 :=
  intervalExcluded_join _ 16840926060008559695910313909551052059154033710545526294620554247380780689697318896333101537207575594526558427758315121675877259198093704267109583333920692318665610749903548402559724822264499618776825060880021736764494412579536344848487670979818661184983914189880291048630264236949941383027752955 _ _ midreplayChain346 rw347 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime373 : IsPrimeNat 373 :=
  primeNatOfCompact 373 2 9 [2,2,3,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1355483 : IsPrimeNat 1355483 :=
  primeNatOfCompact 1355483 2 21 [2,23,79,373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime373 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67774151 : IsPrimeNat 67774151 :=
  primeNatOfCompact 67774151 7 27 [2,5,5,1355483]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1355483 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw348 : intervalExcluded (runQ 67774151 955 1) 103200059898599884229958011143217747146056303337015552651887820200785222456758760687319698091087861170669524752142162815652290231371706897121871491296308674385309244384341046336545376343815761712744303268937369026837559006300156092062364196152453064258999172910960714878411478158473293083799715835 :=
  replay_one_prime 67774151 955 1 3 2 983 6 103200059898599884229958011143217747146056303337015552651887820200785222456758760687319698091087861170669524752142162815652290231371706897121871491296308674385309244384341046336545376343815761712744303268937369026837559006300156092062364196152453064258999172910960714878411478158473293083799715835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67774151.2 (lucasChecks_of_half (67774151) (runP 67774151 955) 3 983 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67774151 955) (runQ 67774151 955 1) 2 983 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain348 : intervalExcluded (runQ 116063459 497 3) 103200059898599884229958011143217747146056303337015552651887820200785222456758760687319698091087861170669524752142162815652290231371706897121871491296308674385309244384341046336545376343815761712744303268937369026837559006300156092062364196152453064258999172910960714878411478158473293083799715835 :=
  intervalExcluded_join _ 41623970884718690986088091895940770964546609555889451383553607269761406960106523954089584751376410517180624551697130270612370990409793185395574046863180612159569368464032795593687405165022240545180257989833627821097344289726460964973170522368034971354117649615782031364242038809921269588002078730 _ _ midreplayChain347 rw348 (by decide +kernel)
private theorem smallPrime821 : IsPrimeNat 821 :=
  primeNatOfCompact 821 2 10 [2,2,5,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114941 : IsPrimeNat 114941 :=
  primeNatOfCompact 114941 2 17 [2,2,5,7,821]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime821 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83447167 : IsPrimeNat 83447167 :=
  primeNatOfCompact 83447167 6 27 [2,3,11,11,114941]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime114941 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw349 : intervalExcluded (runQ 83447167 956 1) 254130889305229883455654724729962379416917630911129941081500992836071026237755411551752278800116285124152284365838553055985219995444678149319218463887275148160233622484888655517069929001109679260329794560810139716044285623617274897044316482582113299003404269417194614651777410317009307958834626555 :=
  replay_one_prime 83447167 956 1 3 2 984 6 254130889305229883455654724729962379416917630911129941081500992836071026237755411551752278800116285124152284365838553055985219995444678149319218463887275148160233622484888655517069929001109679260329794560810139716044285623617274897044316482582113299003404269417194614651777410317009307958834626555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83447167.2 (lucasChecks_of_half (83447167) (runP 83447167 956) 3 984 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83447167 956) (runQ 83447167 956 1) 2 984 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain349 : intervalExcluded (runQ 116063459 497 3) 254130889305229883455654724729962379416917630911129941081500992836071026237755411551752278800116285124152284365838553055985219995444678149319218463887275148160233622484888655517069929001109679260329794560810139716044285623617274897044316482582113299003404269417194614651777410317009307958834626555 :=
  intervalExcluded_join _ 103200059898599884229958011143217747146056303337015552651887820200785222456758760687319698091087861170669524752142162815652290231371706897121871491296308674385309244384341046336545376343815761712744303268937369026837559006300156092062364196152453064258999172910960714878411478158473293083799715835 _ _ midreplayChain348 rw349 (by decide +kernel)
private theorem smallPrime461 : IsPrimeNat 461 :=
  primeNatOfCompact 461 2 9 [2,2,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2767 : IsPrimeNat 2767 :=
  primeNatOfCompact 2767 3 12 [2,3,461]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime461 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1657 : IsPrimeNat 1657 :=
  primeNatOfCompact 1657 11 11 [2,2,2,3,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100868219 : IsPrimeNat 100868219 :=
  primeNatOfCompact 100868219 2 27 [2,11,1657,2767]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1657 (PrimeFactors.cons smallPrime2767 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw350 : intervalExcluded (runQ 100868219 957 1) 614370292453539752398052232556835899504814582853484395329225232873543648859994466219261312771928774367365516645128990138017182327200941356104890389489801635995237372743141132527875220420565802327374486661357982118159932642927922442190723327261722131961360979291450092159895435709853500484448419835 :=
  replay_one_prime 100868219 957 1 3 2 985 6 614370292453539752398052232556835899504814582853484395329225232873543648859994466219261312771928774367365516645128990138017182327200941356104890389489801635995237372743141132527875220420565802327374486661357982118159932642927922442190723327261722131961360979291450092159895435709853500484448419835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100868219.2 (lucasChecks_of_half (100868219) (runP 100868219 957) 3 985 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100868219 957) (runQ 100868219 957 1) 2 985 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain350 : intervalExcluded (runQ 116063459 497 3) 614370292453539752398052232556835899504814582853484395329225232873543648859994466219261312771928774367365516645128990138017182327200941356104890389489801635995237372743141132527875220420565802327374486661357982118159932642927922442190723327261722131961360979291450092159895435709853500484448419835 :=
  intervalExcluded_join _ 254130889305229883455654724729962379416917630911129941081500992836071026237755411551752278800116285124152284365838553055985219995444678149319218463887275148160233622484888655517069929001109679260329794560810139716044285623617274897044316482582113299003404269417194614651777410317009307958834626555 _ _ midreplayChain349 rw350 (by decide +kernel)
private theorem smallPrime199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime797 : IsPrimeNat 797 :=
  primeNatOfCompact 797 2 10 [2,2,199]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime199 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125718781 : IsPrimeNat 125718781 :=
  primeNatOfCompact 125718781 7 27 [2,2,3,5,11,239,797]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime239 (PrimeFactors.cons smallPrime797 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw351 : intervalExcluded (runQ 125718781 956 3) 1531461247469284984728935353788172318236010353020381172454572434778550708523376306660697775622401274524124173027399764596072463998406584126205177230407390728473692279763764427968415328744524377869395778536878604280994882935545965777283342461149388875219526606640835986380996996980915302360751800330 :=
  replay_one_prime 125718781 956 3 3 3 986 24 1531461247469284984728935353788172318236010353020381172454572434778550708523376306660697775622401274524124173027399764596072463998406584126205177230407390728473692279763764427968415328744524377869395778536878604280994882935545965777283342461149388875219526606640835986380996996980915302360751800330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125718781.2 (lucasChecks_of_half (125718781) (runP 125718781 956) 3 986 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125718781 956) (runQ 125718781 956 3) 3 986 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain351 : intervalExcluded (runQ 116063459 497 3) 1531461247469284984728935353788172318236010353020381172454572434778550708523376306660697775622401274524124173027399764596072463998406584126205177230407390728473692279763764427968415328744524377869395778536878604280994882935545965777283342461149388875219526606640835986380996996980915302360751800330 :=
  intervalExcluded_join _ 614370292453539752398052232556835899504814582853484395329225232873543648859994466219261312771928774367365516645128990138017182327200941356104890389489801635995237372743141132527875220420565802327374486661357982118159932642927922442190723327261722131961360979291450092159895435709853500484448419835 _ _ midreplayChain350 rw351 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime587 : IsPrimeNat 587 :=
  primeNatOfCompact 587 2 10 [2,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime293 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75057343 : IsPrimeNat 75057343 :=
  primeNatOfCompact 75057343 3 27 [2,3,101,211,587]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime211 (PrimeFactors.cons smallPrime587 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw352 : intervalExcluded (runQ 75057343 960 1) 3657286881981778205868841915484535251195137948981603175158530853254735569621282884284574078529368207780963126885835538905095409195339061972576309843744907314749410047769420406366305524264843948864087320490151286175130867988232257696224956024444871289286083956295036123092597287731147323270328483835 :=
  replay_one_prime 75057343 960 1 3 2 988 6 3657286881981778205868841915484535251195137948981603175158530853254735569621282884284574078529368207780963126885835538905095409195339061972576309843744907314749410047769420406366305524264843948864087320490151286175130867988232257696224956024444871289286083956295036123092597287731147323270328483835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75057343.2 (lucasChecks_of_half (75057343) (runP 75057343 960) 3 988 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75057343 960) (runQ 75057343 960 1) 2 988 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain352 : intervalExcluded (runQ 116063459 497 3) 3657286881981778205868841915484535251195137948981603175158530853254735569621282884284574078529368207780963126885835538905095409195339061972576309843744907314749410047769420406366305524264843948864087320490151286175130867988232257696224956024444871289286083956295036123092597287731147323270328483835 :=
  intervalExcluded_join _ 1531461247469284984728935353788172318236010353020381172454572434778550708523376306660697775622401274524124173027399764596072463998406584126205177230407390728473692279763764427968415328744524377869395778536878604280994882935545965777283342461149388875219526606640835986380996996980915302360751800330 _ _ midreplayChain351 rw352 (by decide +kernel)
private theorem smallPrime1847 : IsPrimeNat 1847 :=
  primeNatOfCompact 1847 5 11 [2,13,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime71 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11083 : IsPrimeNat 11083 :=
  primeNatOfCompact 11083 2 14 [2,3,1847]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1847 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89683637 : IsPrimeNat 89683637 :=
  primeNatOfCompact 89683637 2 27 [2,2,7,17,17,11083]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime11083 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw353 : intervalExcluded (runQ 89683637 959 3) 8739952042494113793227465777963915897792666814262013480518890696586421220823214103608510265502932929186381473216130629960188015945122132177501613048731154477840518193890912430112220563663250285093981266753377881346360880164690670462947115685597262967863254703484185006797371245610566580639492997130 :=
  replay_one_prime 89683637 959 3 3 3 989 24 8739952042494113793227465777963915897792666814262013480518890696586421220823214103608510265502932929186381473216130629960188015945122132177501613048731154477840518193890912430112220563663250285093981266753377881346360880164690670462947115685597262967863254703484185006797371245610566580639492997130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89683637.2 (lucasChecks_of_half (89683637) (runP 89683637 959) 3 989 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89683637 959) (runQ 89683637 959 3) 3 989 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain353 : intervalExcluded (runQ 116063459 497 3) 8739952042494113793227465777963915897792666814262013480518890696586421220823214103608510265502932929186381473216130629960188015945122132177501613048731154477840518193890912430112220563663250285093981266753377881346360880164690670462947115685597262967863254703484185006797371245610566580639492997130 :=
  intervalExcluded_join _ 3657286881981778205868841915484535251195137948981603175158530853254735569621282884284574078529368207780963126885835538905095409195339061972576309843744907314749410047769420406366305524264843948864087320490151286175130867988232257696224956024444871289286083956295036123092597287731147323270328483835 _ _ midreplayChain352 rw353 (by decide +kernel)
private theorem smallPrime2953 : IsPrimeNat 2953 :=
  primeNatOfCompact 2953 13 12 [2,2,2,3,3,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29531 : IsPrimeNat 29531 :=
  primeNatOfCompact 29531 2 15 [2,5,2953]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2953 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime111627181 : IsPrimeNat 111627181 :=
  primeNatOfCompact 111627181 14 27 [2,2,3,3,3,5,7,29531]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime29531 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw354 : intervalExcluded (runQ 111627181 960 3) 21756838621047675214848811195471117019745296880596382597960923143807571580957937505261075184710761677008000633287065865765678759213055427617947668370823863917045737419486098140540100869726317246087766241560622594341189567534225564040823890227915372486917958423896891032446786036520043700047440773130 :=
  replay_one_prime 111627181 960 3 3 3 990 24 21756838621047675214848811195471117019745296880596382597960923143807571580957937505261075184710761677008000633287065865765678759213055427617947668370823863917045737419486098140540100869726317246087766241560622594341189567534225564040823890227915372486917958423896891032446786036520043700047440773130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime111627181.2 (lucasChecks_of_half (111627181) (runP 111627181 960) 3 990 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111627181 960) (runQ 111627181 960 3) 3 990 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain354 : intervalExcluded (runQ 116063459 497 3) 21756838621047675214848811195471117019745296880596382597960923143807571580957937505261075184710761677008000633287065865765678759213055427617947668370823863917045737419486098140540100869726317246087766241560622594341189567534225564040823890227915372486917958423896891032446786036520043700047440773130 :=
  intervalExcluded_join _ 8739952042494113793227465777963915897792666814262013480518890696586421220823214103608510265502932929186381473216130629960188015945122132177501613048731154477840518193890912430112220563663250285093981266753377881346360880164690670462947115685597262967863254703484185006797371245610566580639492997130 _ _ midreplayChain353 rw354 (by decide +kernel)
private theorem smallPrime1951 : IsPrimeNat 1951 :=
  primeNatOfCompact 1951 3 11 [2,3,5,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69615583 : IsPrimeNat 69615583 :=
  primeNatOfCompact 69615583 3 27 [2,3,19,313,1951]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime313 (PrimeFactors.cons smallPrime1951 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw355 : intervalExcluded (runQ 69615583 964 1) 54274057313734366574261164876309069239714701882538754149783797760667518260543317595964922421196764272636058407697254187747604885348971584436508459247951929446209078705389515567858514922984738834508570670577502866368520500662396377964818117857668788763516425227986119298712915679868405289721675120635 :=
  replay_one_prime 69615583 964 1 3 2 992 6 54274057313734366574261164876309069239714701882538754149783797760667518260543317595964922421196764272636058407697254187747604885348971584436508459247951929446209078705389515567858514922984738834508570670577502866368520500662396377964818117857668788763516425227986119298712915679868405289721675120635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69615583.2 (lucasChecks_of_half (69615583) (runP 69615583 964) 3 992 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69615583 964) (runQ 69615583 964 1) 2 992 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain355 : intervalExcluded (runQ 116063459 497 3) 54274057313734366574261164876309069239714701882538754149783797760667518260543317595964922421196764272636058407697254187747604885348971584436508459247951929446209078705389515567858514922984738834508570670577502866368520500662396377964818117857668788763516425227986119298712915679868405289721675120635 :=
  intervalExcluded_join _ 21756838621047675214848811195471117019745296880596382597960923143807571580957937505261075184710761677008000633287065865765678759213055427617947668370823863917045737419486098140540100869726317246087766241560622594341189567534225564040823890227915372486917958423896891032446786036520043700047440773130 _ _ midreplayChain354 rw355 (by decide +kernel)
private theorem smallPrime769 : IsPrimeNat 769 :=
  primeNatOfCompact 769 11 10 [2,2,2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86474051 : IsPrimeNat 86474051 :=
  primeNatOfCompact 86474051 2 27 [2,5,5,13,173,769]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime173 (PrimeFactors.cons smallPrime769 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw356 : intervalExcluded (runQ 86474051 965 1) 134834684933250896299909037861059330500690351355398466915801474119081894871315065579574851672551890422203558050679289755894164097814597676790652999830190800599339536627391799450427390092659092668863369286288191605577665752474574497791534924855777235411345942315890920787921431466275019267225325404155 :=
  replay_one_prime 86474051 965 1 3 2 993 6 134834684933250896299909037861059330500690351355398466915801474119081894871315065579574851672551890422203558050679289755894164097814597676790652999830190800599339536627391799450427390092659092668863369286288191605577665752474574497791534924855777235411345942315890920787921431466275019267225325404155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86474051.2 (lucasChecks_of_half (86474051) (runP 86474051 965) 3 993 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86474051 965) (runQ 86474051 965 1) 2 993 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain356 : intervalExcluded (runQ 116063459 497 3) 134834684933250896299909037861059330500690351355398466915801474119081894871315065579574851672551890422203558050679289755894164097814597676790652999830190800599339536627391799450427390092659092668863369286288191605577665752474574497791534924855777235411345942315890920787921431466275019267225325404155 :=
  intervalExcluded_join _ 54274057313734366574261164876309069239714701882538754149783797760667518260543317595964922421196764272636058407697254187747604885348971584436508459247951929446209078705389515567858514922984738834508570670577502866368520500662396377964818117857668788763516425227986119298712915679868405289721675120635 _ _ midreplayChain355 rw356 (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime643 : IsPrimeNat 643 :=
  primeNatOfCompact 643 11 10 [2,3,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime18005287 : IsPrimeNat 18005287 :=
  primeNatOfCompact 18005287 6 25 [2,3,13,359,643]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime359 (PrimeFactors.cons smallPrime643 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108031723 : IsPrimeNat 108031723 :=
  primeNatOfCompact 108031723 2 27 [2,3,18005287]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime18005287 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw357 : intervalExcluded (runQ 108031723 964 3) 336896980424826733711677231436803488695493896692756575784162792952172999991709184768491182023037466562491627296271918445118199750620021758330515910877685598596417850341687938054390999633013409598076496626323048372157137441333002814642723578356358978618090088029860112666068340661595851992560157327370 :=
  replay_one_prime 108031723 964 3 3 3 994 24 336896980424826733711677231436803488695493896692756575784162792952172999991709184768491182023037466562491627296271918445118199750620021758330515910877685598596417850341687938054390999633013409598076496626323048372157137441333002814642723578356358978618090088029860112666068340661595851992560157327370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108031723.2 (lucasChecks_of_half (108031723) (runP 108031723 964) 3 994 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108031723 964) (runQ 108031723 964 3) 3 994 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain357 : intervalExcluded (runQ 116063459 497 3) 336896980424826733711677231436803488695493896692756575784162792952172999991709184768491182023037466562491627296271918445118199750620021758330515910877685598596417850341687938054390999633013409598076496626323048372157137441333002814642723578356358978618090088029860112666068340661595851992560157327370 :=
  intervalExcluded_join _ 134834684933250896299909037861059330500690351355398466915801474119081894871315065579574851672551890422203558050679289755894164097814597676790652999830190800599339536627391799450427390092659092668863369286288191605577665752474574497791534924855777235411345942315890920787921431466275019267225325404155 _ _ midreplayChain356 rw357 (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53791 : IsPrimeNat 53791 :=
  primeNatOfCompact 53791 6 16 [2,3,5,11,163]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime163 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10865783 : IsPrimeNat 10865783 :=
  primeNatOfCompact 10865783 5 24 [2,101,53791]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime53791 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65194699 : IsPrimeNat 65194699 :=
  primeNatOfCompact 65194699 10 26 [2,3,10865783]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime10865783 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw358 : intervalExcluded (runQ 65194699 966 3) 813238801451143051064211940364062913914744366382876645909616095024837848060110373191665833049654820307335330812066435159310716618434286451501240143115426879459407834539615452523576499816944313725712147589376006356400501219047863460135136648006465224921158361752324659576906423416470083710634132766730 :=
  replay_one_prime 65194699 966 3 3 3 995 24 813238801451143051064211940364062913914744366382876645909616095024837848060110373191665833049654820307335330812066435159310716618434286451501240143115426879459407834539615452523576499816944313725712147589376006356400501219047863460135136648006465224921158361752324659576906423416470083710634132766730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime65194699.2 (lucasChecks_of_half (65194699) (runP 65194699 966) 3 995 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 65194699 966) (runQ 65194699 966 3) 3 995 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain358 : intervalExcluded (runQ 116063459 497 3) 813238801451143051064211940364062913914744366382876645909616095024837848060110373191665833049654820307335330812066435159310716618434286451501240143115426879459407834539615452523576499816944313725712147589376006356400501219047863460135136648006465224921158361752324659576906423416470083710634132766730 :=
  intervalExcluded_join _ 336896980424826733711677231436803488695493896692756575784162792952172999991709184768491182023037466562491627296271918445118199750620021758330515910877685598596417850341687938054390999633013409598076496626323048372157137441333002814642723578356358978618090088029860112666068340661595851992560157327370 _ _ midreplayChain357 rw358 (by decide +kernel)
private theorem smallPrime46957 : IsPrimeNat 46957 :=
  primeNatOfCompact 46957 5 16 [2,2,3,7,13,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime43 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80202557 : IsPrimeNat 80202557 :=
  primeNatOfCompact 80202557 2 27 [2,2,7,61,46957]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime46957 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw359 : intervalExcluded (runQ 80202557 967 3) 2000893702354450114667493711632271102435287819497457853667973885709541320983730337713373012125339348710661871069260233984711604552413781675128401103559146177795077665314785089784767257547395560102587815694320231288484774317287844365680882266655682038512273030494931448098945385351823669823121832017930 :=
  replay_one_prime 80202557 967 3 3 3 997 24 2000893702354450114667493711632271102435287819497457853667973885709541320983730337713373012125339348710661871069260233984711604552413781675128401103559146177795077665314785089784767257547395560102587815694320231288484774317287844365680882266655682038512273030494931448098945385351823669823121832017930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80202557.2 (lucasChecks_of_half (80202557) (runP 80202557 967) 3 997 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80202557 967) (runQ 80202557 967 3) 3 997 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain359 : intervalExcluded (runQ 116063459 497 3) 2000893702354450114667493711632271102435287819497457853667973885709541320983730337713373012125339348710661871069260233984711604552413781675128401103559146177795077665314785089784767257547395560102587815694320231288484774317287844365680882266655682038512273030494931448098945385351823669823121832017930 :=
  intervalExcluded_join _ 813238801451143051064211940364062913914744366382876645909616095024837848060110373191665833049654820307335330812066435159310716618434286451501240143115426879459407834539615452523576499816944313725712147589376006356400501219047863460135136648006465224921158361752324659576906423416470083710634132766730 _ _ midreplayChain358 rw359 (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime383 : IsPrimeNat 383 :=
  primeNatOfCompact 383 5 9 [2,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4597 : IsPrimeNat 4597 :=
  primeNatOfCompact 4597 5 13 [2,2,3,383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime383 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3581 : IsPrimeNat 3581 :=
  primeNatOfCompact 3581 2 12 [2,2,5,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime179 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98771143 : IsPrimeNat 98771143 :=
  primeNatOfCompact 98771143 3 27 [2,3,3581,4597]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3581 (PrimeFactors.cons smallPrime4597 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw360 : intervalExcluded (runQ 98771143 968 3) 4928285715455451849551116402516488656924079402250020477554413213675538107327249675087687261466554656980017464830440891681730539015256399493719055584748955973683009652096572884014136507316883578773125545461134059663160213144215964286635168370654628938786259065282874580554283644741528153594513231708170 :=
  replay_one_prime 98771143 968 3 3 3 998 24 4928285715455451849551116402516488656924079402250020477554413213675538107327249675087687261466554656980017464830440891681730539015256399493719055584748955973683009652096572884014136507316883578773125545461134059663160213144215964286635168370654628938786259065282874580554283644741528153594513231708170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98771143.2 (lucasChecks_of_half (98771143) (runP 98771143 968) 3 998 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98771143 968) (runQ 98771143 968 3) 3 998 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain360 : intervalExcluded (runQ 116063459 497 3) 4928285715455451849551116402516488656924079402250020477554413213675538107327249675087687261466554656980017464830440891681730539015256399493719055584748955973683009652096572884014136507316883578773125545461134059663160213144215964286635168370654628938786259065282874580554283644741528153594513231708170 :=
  intervalExcluded_join _ 2000893702354450114667493711632271102435287819497457853667973885709541320983730337713373012125339348710661871069260233984711604552413781675128401103559146177795077665314785089784767257547395560102587815694320231288484774317287844365680882266655682038512273030494931448098945385351823669823121832017930 _ _ midreplayChain359 rw360 (by decide +kernel)
private theorem smallPrime457 : IsPrimeNat 457 :=
  primeNatOfCompact 457 13 9 [2,2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41131 : IsPrimeNat 41131 :=
  primeNatOfCompact 41131 10 16 [2,3,3,5,457]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime457 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122076809 : IsPrimeNat 122076809 :=
  primeNatOfCompact 122076809 11 27 [2,2,2,7,53,41131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime41131 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw361 : intervalExcluded (runQ 122076809 969 3) 12182290813078543465804549266110497579682506431849430356080801636424210530810808964334687431323653969423237490949557000056591585678673447507283333721870194644780202570788307623743361878552935225648311097225627520072218131087249678318907025341748780651978135754428922851308512216588105835213024825180170 :=
  replay_one_prime 122076809 969 3 3 3 999 24 12182290813078543465804549266110497579682506431849430356080801636424210530810808964334687431323653969423237490949557000056591585678673447507283333721870194644780202570788307623743361878552935225648311097225627520072218131087249678318907025341748780651978135754428922851308512216588105835213024825180170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122076809.2 (lucasChecks_of_half (122076809) (runP 122076809 969) 3 999 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122076809 969) (runQ 122076809 969 3) 3 999 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain361 : intervalExcluded (runQ 116063459 497 3) 12182290813078543465804549266110497579682506431849430356080801636424210530810808964334687431323653969423237490949557000056591585678673447507283333721870194644780202570788307623743361878552935225648311097225627520072218131087249678318907025341748780651978135754428922851308512216588105835213024825180170 :=
  intervalExcluded_join _ 4928285715455451849551116402516488656924079402250020477554413213675538107327249675087687261466554656980017464830440891681730539015256399493719055584748955973683009652096572884014136507316883578773125545461134059663160213144215964286635168370654628938786259065282874580554283644741528153594513231708170 _ _ midreplayChain360 rw361 (by decide +kernel)
private theorem smallPrime1597 : IsPrimeNat 1597 :=
  primeNatOfCompact 1597 11 11 [2,2,3,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1117901 : IsPrimeNat 1117901 :=
  primeNatOfCompact 1117901 2 21 [2,2,5,5,7,1597]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1597 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76017269 : IsPrimeNat 76017269 :=
  primeNatOfCompact 76017269 2 27 [2,2,17,1117901]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime1117901 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw362 : intervalExcluded (runQ 76017269 973 1) 30343665938188812152462364018236232837264742921782246614095559582711550398840390828021769163309281121742427562974636399748454689429906937437020872285486353739623587464449740742776129637736641946061462470680591950503316484870987126373259744408736437049019435878699659319180473505272055513045337888522235 :=
  replay_one_prime 76017269 973 1 3 2 1001 6 30343665938188812152462364018236232837264742921782246614095559582711550398840390828021769163309281121742427562974636399748454689429906937437020872285486353739623587464449740742776129637736641946061462470680591950503316484870987126373259744408736437049019435878699659319180473505272055513045337888522235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76017269.2 (lucasChecks_of_half (76017269) (runP 76017269 973) 3 1001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76017269 973) (runQ 76017269 973 1) 2 1001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain362 : intervalExcluded (runQ 116063459 497 3) 30343665938188812152462364018236232837264742921782246614095559582711550398840390828021769163309281121742427562974636399748454689429906937437020872285486353739623587464449740742776129637736641946061462470680591950503316484870987126373259744408736437049019435878699659319180473505272055513045337888522235 :=
  intervalExcluded_join _ 12182290813078543465804549266110497579682506431849430356080801636424210530810808964334687431323653969423237490949557000056591585678673447507283333721870194644780202570788307623743361878552935225648311097225627520072218131087249678318907025341748780651978135754428922851308512216588105835213024825180170 _ _ midreplayChain361 rw362 (by decide +kernel)
private theorem smallPrime62011 : IsPrimeNat 62011 :=
  primeNatOfCompact 62011 2 16 [2,3,3,5,13,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime53 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93760633 : IsPrimeNat 93760633 :=
  primeNatOfCompact 93760633 5 27 [2,2,2,3,3,3,7,62011]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime62011 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw363 : intervalExcluded (runQ 93760633 972 3) 74852500315556506007416913623304534509318620350030541894361040225326979894704649544900520289192672069014214947952136291169738088138011997910276798281173643306997117783793908427007028945600459184006586139177303043967433826670060359669270094646029419127927743294481975527184756850289814071438705279631370 :=
  replay_one_prime 93760633 972 3 3 3 1002 24 74852500315556506007416913623304534509318620350030541894361040225326979894704649544900520289192672069014214947952136291169738088138011997910276798281173643306997117783793908427007028945600459184006586139177303043967433826670060359669270094646029419127927743294481975527184756850289814071438705279631370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93760633.2 (lucasChecks_of_half (93760633) (runP 93760633 972) 3 1002 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93760633 972) (runQ 93760633 972 3) 3 1002 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain363 : intervalExcluded (runQ 116063459 497 3) 74852500315556506007416913623304534509318620350030541894361040225326979894704649544900520289192672069014214947952136291169738088138011997910276798281173643306997117783793908427007028945600459184006586139177303043967433826670060359669270094646029419127927743294481975527184756850289814071438705279631370 :=
  intervalExcluded_join _ 30343665938188812152462364018236232837264742921782246614095559582711550398840390828021769163309281121742427562974636399748454689429906937437020872285486353739623587464449740742776129637736641946061462470680591950503316484870987126373259744408736437049019435878699659319180473505272055513045337888522235 _ _ midreplayChain362 rw363 (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1583 : IsPrimeNat 1583 :=
  primeNatOfCompact 1583 5 11 [2,7,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime113 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116002241 : IsPrimeNat 116002241 :=
  primeNatOfCompact 116002241 3 27 [2,2,2,2,2,2,5,229,1583]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime229 (PrimeFactors.cons smallPrime1583 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw364 : intervalExcluded (runQ 116002241 975 1) 185217558867328932367389725314818551375240722695030168539716789864869504998919607983621238470357128258375892040279765826946115639109751083751310116068032320851466876156031217487228361191663890664513652566831647764928034453712200712785318968851703771470226398924432007519842324777686173082048708151869435 :=
  replay_one_prime 116002241 975 1 3 2 1003 6 185217558867328932367389725314818551375240722695030168539716789864869504998919607983621238470357128258375892040279765826946115639109751083751310116068032320851466876156031217487228361191663890664513652566831647764928034453712200712785318968851703771470226398924432007519842324777686173082048708151869435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116002241.2 (lucasChecks_of_half (116002241) (runP 116002241 975) 3 1003 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116002241 975) (runQ 116002241 975 1) 2 1003 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain364 : intervalExcluded (runQ 116063459 497 3) 185217558867328932367389725314818551375240722695030168539716789864869504998919607983621238470357128258375892040279765826946115639109751083751310116068032320851466876156031217487228361191663890664513652566831647764928034453712200712785318968851703771470226398924432007519842324777686173082048708151869435 :=
  intervalExcluded_join _ 74852500315556506007416913623304534509318620350030541894361040225326979894704649544900520289192672069014214947952136291169738088138011997910276798281173643306997117783793908427007028945600459184006586139177303043967433826670060359669270094646029419127927743294481975527184756850289814071438705279631370 _ _ midreplayChain363 rw364 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1804963 : IsPrimeNat 1804963 :=
  primeNatOfCompact 1804963 2 21 [2,3,19,71,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime223 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72198521 : IsPrimeNat 72198521 :=
  primeNatOfCompact 72198521 6 27 [2,2,2,5,1804963]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1804963 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw365 : intervalExcluded (runQ 72198521 975 3) 461109499201884699363163744339254921554658455177682721455296091637104428660963620325826141298359468833435563278949809906925901400083944410177100705923440528900588020155769891804322092959977572677534493480452627621935674811491403898593504588048021611247056564622746614282856621783732453881608317498818570 :=
  replay_one_prime 72198521 975 3 3 3 1005 24 461109499201884699363163744339254921554658455177682721455296091637104428660963620325826141298359468833435563278949809906925901400083944410177100705923440528900588020155769891804322092959977572677534493480452627621935674811491403898593504588048021611247056564622746614282856621783732453881608317498818570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72198521.2 (lucasChecks_of_half (72198521) (runP 72198521 975) 3 1005 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72198521 975) (runQ 72198521 975 3) 3 1005 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain365 : intervalExcluded (runQ 116063459 497 3) 461109499201884699363163744339254921554658455177682721455296091637104428660963620325826141298359468833435563278949809906925901400083944410177100705923440528900588020155769891804322092959977572677534493480452627621935674811491403898593504588048021611247056564622746614282856621783732453881608317498818570 :=
  intervalExcluded_join _ 185217558867328932367389725314818551375240722695030168539716789864869504998919607983621238470357128258375892040279765826946115639109751083751310116068032320851466876156031217487228361191663890664513652566831647764928034453712200712785318968851703771470226398924432007519842324777686173082048708151869435 _ _ midreplayChain364 rw365 (by decide +kernel)
private theorem smallPrime2053 : IsPrimeNat 2053 :=
  primeNatOfCompact 2053 2 12 [2,2,3,3,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88800463 : IsPrimeNat 88800463 :=
  primeNatOfCompact 88800463 3 27 [2,3,3,3,3,3,89,2053]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime2053 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw366 : intervalExcluded (runQ 88800463 978 1) 1134281878788777176642295640436719364627492871402254152334514629169905052333247643981227044936218069421204567330029967608256322896692094357168021618715108070408730316292371100335523694619036556812049175343485908316445343235711833673576450581620323920838894478896300927826487774646002174277585707844239355 :=
  replay_one_prime 88800463 978 1 3 2 1006 6 1134281878788777176642295640436719364627492871402254152334514629169905052333247643981227044936218069421204567330029967608256322896692094357168021618715108070408730316292371100335523694619036556812049175343485908316445343235711833673576450581620323920838894478896300927826487774646002174277585707844239355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88800463.2 (lucasChecks_of_half (88800463) (runP 88800463 978) 3 1006 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88800463 978) (runQ 88800463 978 1) 2 1006 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain366 : intervalExcluded (runQ 116063459 497 3) 1134281878788777176642295640436719364627492871402254152334514629169905052333247643981227044936218069421204567330029967608256322896692094357168021618715108070408730316292371100335523694619036556812049175343485908316445343235711833673576450581620323920838894478896300927826487774646002174277585707844239355 :=
  intervalExcluded_join _ 461109499201884699363163744339254921554658455177682721455296091637104428660963620325826141298359468833435563278949809906925901400083944410177100705923440528900588020155769891804322092959977572677534493480452627621935674811491403898593504588048021611247056564622746614282856621783732453881608317498818570 _ _ midreplayChain365 rw366 (by decide +kernel)
private theorem smallPrime20071 : IsPrimeNat 20071 :=
  primeNatOfCompact 20071 3 15 [2,3,3,5,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime223 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6864283 : IsPrimeNat 6864283 :=
  primeNatOfCompact 6864283 2 23 [2,3,3,19,20071]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime20071 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109828529 : IsPrimeNat 109828529 :=
  primeNatOfCompact 109828529 3 27 [2,2,2,2,6864283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime6864283 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw367 : intervalExcluded (runQ 109828529 977 3) 2805762628033317777169618797421761312277215829924124175682319531390532568899524916467470895064178424109135084981226930502207858954355039549218666128434019301206104733847972208702604936297550620471253407848518245735364207650095945113744907758432624675149457871709571479250470113559068144311564590917877770 :=
  replay_one_prime 109828529 977 3 3 3 1007 24 2805762628033317777169618797421761312277215829924124175682319531390532568899524916467470895064178424109135084981226930502207858954355039549218666128434019301206104733847972208702604936297550620471253407848518245735364207650095945113744907758432624675149457871709571479250470113559068144311564590917877770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109828529.2 (lucasChecks_of_half (109828529) (runP 109828529 977) 3 1007 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109828529 977) (runQ 109828529 977 3) 3 1007 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain367 : intervalExcluded (runQ 116063459 497 3) 2805762628033317777169618797421761312277215829924124175682319531390532568899524916467470895064178424109135084981226930502207858954355039549218666128434019301206104733847972208702604936297550620471253407848518245735364207650095945113744907758432624675149457871709571479250470113559068144311564590917877770 :=
  intervalExcluded_join _ 1134281878788777176642295640436719364627492871402254152334514629169905052333247643981227044936218069421204567330029967608256322896692094357168021618715108070408730316292371100335523694619036556812049175343485908316445343235711833673576450581620323920838894478896300927826487774646002174277585707844239355 _ _ midreplayChain366 rw367 (by decide +kernel)
private theorem smallPrime331 : IsPrimeNat 331 :=
  primeNatOfCompact 331 3 9 [2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19861 : IsPrimeNat 19861 :=
  primeNatOfCompact 19861 11 15 [2,2,3,5,331]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime331 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67527401 : IsPrimeNat 67527401 :=
  primeNatOfCompact 67527401 6 27 [2,2,2,5,5,17,19861]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19861 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw368 : intervalExcluded (runQ 67527401 981 1) 6900424136392455584991454945213262111902810844742685492404052488268893426903253807352383298763027124960059608799691322753552366233082242301941350934050351285112246855661712172214069926328309689602093745402105452421691953318806503332839612116144830745072154308305041172590399523490612599109030808135925755 :=
  replay_one_prime 67527401 981 1 3 2 1009 6 6900424136392455584991454945213262111902810844742685492404052488268893426903253807352383298763027124960059608799691322753552366233082242301941350934050351285112246855661712172214069926328309689602093745402105452421691953318806503332839612116144830745072154308305041172590399523490612599109030808135925755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67527401.2 (lucasChecks_of_half (67527401) (runP 67527401 981) 3 1009 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67527401 981) (runQ 67527401 981 1) 2 1009 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain368 : intervalExcluded (runQ 116063459 497 3) 6900424136392455584991454945213262111902810844742685492404052488268893426903253807352383298763027124960059608799691322753552366233082242301941350934050351285112246855661712172214069926328309689602093745402105452421691953318806503332839612116144830745072154308305041172590399523490612599109030808135925755 :=
  intervalExcluded_join _ 2805762628033317777169618797421761312277215829924124175682319531390532568899524916467470895064178424109135084981226930502207858954355039549218666128434019301206104733847972208702604936297550620471253407848518245735364207650095945113744907758432624675149457871709571479250470113559068144311564590917877770 _ _ midreplayChain367 rw368 (by decide +kernel)
private theorem smallPrime883 : IsPrimeNat 883 :=
  primeNatOfCompact 883 2 10 [2,3,3,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime358499 : IsPrimeNat 358499 :=
  primeNatOfCompact 358499 6 19 [2,7,29,883]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime883 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83888767 : IsPrimeNat 83888767 :=
  primeNatOfCompact 83888767 3 27 [2,3,3,13,358499]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime358499 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw369 : intervalExcluded (runQ 83888767 982 1) 17144686868046437241889314261924373799469724167221905022720001589996316725926371435111117913293389470163506657947888592555029709294622605608798764109751011599718811784895675260356310356782803977747414413896798593140965162208337782056007328615583787820526199459607449244280638375613331453817447914500259835 :=
  replay_one_prime 83888767 982 1 3 2 1010 6 17144686868046437241889314261924373799469724167221905022720001589996316725926371435111117913293389470163506657947888592555029709294622605608798764109751011599718811784895675260356310356782803977747414413896798593140965162208337782056007328615583787820526199459607449244280638375613331453817447914500259835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83888767.2 (lucasChecks_of_half (83888767) (runP 83888767 982) 3 1010 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83888767 982) (runQ 83888767 982 1) 2 1010 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain369 : intervalExcluded (runQ 116063459 497 3) 17144686868046437241889314261924373799469724167221905022720001589996316725926371435111117913293389470163506657947888592555029709294622605608798764109751011599718811784895675260356310356782803977747414413896798593140965162208337782056007328615583787820526199459607449244280638375613331453817447914500259835 :=
  intervalExcluded_join _ 6900424136392455584991454945213262111902810844742685492404052488268893426903253807352383298763027124960059608799691322753552366233082242301941350934050351285112246855661712172214069926328309689602093745402105452421691953318806503332839612116144830745072154308305041172590399523490612599109030808135925755 _ _ midreplayChain368 rw369 (by decide +kernel)
private theorem smallPrime853 : IsPrimeNat 853 :=
  primeNatOfCompact 853 2 10 [2,2,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116009 : IsPrimeNat 116009 :=
  primeNatOfCompact 116009 3 17 [2,2,2,17,853]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime853 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104640119 : IsPrimeNat 104640119 :=
  primeNatOfCompact 104640119 11 27 [2,11,41,116009]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime116009 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw370 : intervalExcluded (runQ 104640119 983 1) 42771449342916590740148311613548060454315512200942851883473711565158748650164947404894582767441365685378503325599227322621175796495488257945065997298476801170887559515807065368574085685028248546916008342630098699753285880297531809152390367859544122564362214408779167828464711348544333744085206403131637755 :=
  replay_one_prime 104640119 983 1 3 2 1011 6 42771449342916590740148311613548060454315512200942851883473711565158748650164947404894582767441365685378503325599227322621175796495488257945065997298476801170887559515807065368574085685028248546916008342630098699753285880297531809152390367859544122564362214408779167828464711348544333744085206403131637755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104640119.2 (lucasChecks_of_half (104640119) (runP 104640119 983) 3 1011 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104640119 983) (runQ 104640119 983 1) 2 1011 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain370 : intervalExcluded (runQ 116063459 497 3) 42771449342916590740148311613548060454315512200942851883473711565158748650164947404894582767441365685378503325599227322621175796495488257945065997298476801170887559515807065368574085685028248546916008342630098699753285880297531809152390367859544122564362214408779167828464711348544333744085206403131637755 :=
  intervalExcluded_join _ 17144686868046437241889314261924373799469724167221905022720001589996316725926371435111117913293389470163506657947888592555029709294622605608798764109751011599718811784895675260356310356782803977747414413896798593140965162208337782056007328615583787820526199459607449244280638375613331453817447914500259835 _ _ midreplayChain369 rw370 (by decide +kernel)
private theorem smallPrime733 : IsPrimeNat 733 :=
  primeNatOfCompact 733 6 10 [2,2,3,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime158329 : IsPrimeNat 158329 :=
  primeNatOfCompact 158329 13 18 [2,2,2,3,3,3,733]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime733 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127296517 : IsPrimeNat 127296517 :=
  primeNatOfCompact 127296517 2 27 [2,2,3,67,158329]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime158329 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw371 : intervalExcluded (runQ 127296517 982 3) 104064417747751617574810520462716945265320317960476118357875593457750697994608535950370414591434225212836413154723162653530831503327637871872154097822222587387453336611600104648405500459410889749326813238042173553812989296526979733304928983363803552445585774241040423257202358725912127559939340786582159370 :=
  replay_one_prime 127296517 982 3 3 3 1012 24 104064417747751617574810520462716945265320317960476118357875593457750697994608535950370414591434225212836413154723162653530831503327637871872154097822222587387453336611600104648405500459410889749326813238042173553812989296526979733304928983363803552445585774241040423257202358725912127559939340786582159370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime127296517.2 (lucasChecks_of_half (127296517) (runP 127296517 982) 3 1012 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 127296517 982) (runQ 127296517 982 3) 3 1012 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain371 : intervalExcluded (runQ 116063459 497 3) 104064417747751617574810520462716945265320317960476118357875593457750697994608535950370414591434225212836413154723162653530831503327637871872154097822222587387453336611600104648405500459410889749326813238042173553812989296526979733304928983363803552445585774241040423257202358725912127559939340786582159370 :=
  intervalExcluded_join _ 42771449342916590740148311613548060454315512200942851883473711565158748650164947404894582767441365685378503325599227322621175796495488257945065997298476801170887559515807065368574085685028248546916008342630098699753285880297531809152390367859544122564362214408779167828464711348544333744085206403131637755 _ _ midreplayChain370 rw371 (by decide +kernel)
private theorem smallPrime349 : IsPrimeNat 349 :=
  primeNatOfCompact 349 2 9 [2,2,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6439051 : IsPrimeNat 6439051 :=
  primeNatOfCompact 6439051 2 23 [2,3,3,5,5,41,349]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime349 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77268613 : IsPrimeNat 77268613 :=
  primeNatOfCompact 77268613 2 27 [2,2,3,6439051]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6439051 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw372 : intervalExcluded (runQ 77268613 986 1) 252667187179091517751802514878305949949855044958534992285354821861536731089831249690696840408134160117688041389550766018577771550460613558683088256404987417046133726414539992381320085358487608833049235514073258925329765128655812038331944890778784619910477856927894458636820943626593562066920879750811484155 :=
  replay_one_prime 77268613 986 1 3 2 1014 6 252667187179091517751802514878305949949855044958534992285354821861536731089831249690696840408134160117688041389550766018577771550460613558683088256404987417046133726414539992381320085358487608833049235514073258925329765128655812038331944890778784619910477856927894458636820943626593562066920879750811484155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77268613.2 (lucasChecks_of_half (77268613) (runP 77268613 986) 3 1014 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77268613 986) (runQ 77268613 986 1) 2 1014 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain372 : intervalExcluded (runQ 116063459 497 3) 252667187179091517751802514878305949949855044958534992285354821861536731089831249690696840408134160117688041389550766018577771550460613558683088256404987417046133726414539992381320085358487608833049235514073258925329765128655812038331944890778784619910477856927894458636820943626593562066920879750811484155 :=
  intervalExcluded_join _ 104064417747751617574810520462716945265320317960476118357875593457750697994608535950370414591434225212836413154723162653530831503327637871872154097822222587387453336611600104648405500459410889749326813238042173553812989296526979733304928983363803552445585774241040423257202358725912127559939340786582159370 _ _ midreplayChain371 rw372 (by decide +kernel)
private theorem smallPrime2543 : IsPrimeNat 2543 :=
  primeNatOfCompact 2543 5 12 [2,31,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime41 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3356761 : IsPrimeNat 3356761 :=
  primeNatOfCompact 3356761 13 22 [2,2,2,3,5,11,2543]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime2543 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93989309 : IsPrimeNat 93989309 :=
  primeNatOfCompact 93989309 2 27 [2,2,7,3356761]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime3356761 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw373 : intervalExcluded (runQ 93989309 987 1) 614687216656431273103171966549320493856294801766834809813936495186834297989846306288300005034225415402677350705577601567839865607207203268852630115297128252628552555157102701889719162699743753373199387154678326677607820437378780755821280573792063234918257317041621104087991910717783504733506870259230965755 :=
  replay_one_prime 93989309 987 1 3 2 1015 6 614687216656431273103171966549320493856294801766834809813936495186834297989846306288300005034225415402677350705577601567839865607207203268852630115297128252628552555157102701889719162699743753373199387154678326677607820437378780755821280573792063234918257317041621104087991910717783504733506870259230965755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93989309.2 (lucasChecks_of_half (93989309) (runP 93989309 987) 3 1015 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93989309 987) (runQ 93989309 987 1) 2 1015 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain373 : intervalExcluded (runQ 116063459 497 3) 614687216656431273103171966549320493856294801766834809813936495186834297989846306288300005034225415402677350705577601567839865607207203268852630115297128252628552555157102701889719162699743753373199387154678326677607820437378780755821280573792063234918257317041621104087991910717783504733506870259230965755 :=
  intervalExcluded_join _ 252667187179091517751802514878305949949855044958534992285354821861536731089831249690696840408134160117688041389550766018577771550460613558683088256404987417046133726414539992381320085358487608833049235514073258925329765128655812038331944890778784619910477856927894458636820943626593562066920879750811484155 _ _ midreplayChain372 rw373 (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1063 : IsPrimeNat 1063 :=
  primeNatOfCompact 1063 3 11 [2,3,3,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19412507 : IsPrimeNat 19412507 :=
  primeNatOfCompact 19412507 2 25 [2,23,397,1063]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime397 (PrimeFactors.cons smallPrime1063 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116475043 : IsPrimeNat 116475043 :=
  primeNatOfCompact 116475043 2 27 [2,3,19412507]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19412507 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw374 : intervalExcluded (runQ 116475043 988 1) 1523486463585090273644563090472910406069549311325792605773388019613077863829005532710553569092876759647625598323278054580676101442849848181123464868591128188875726746532063746910219772620663691933830339499885157171278235965751643004883803436569477031602033003295884447631300993701443098778945512925078487035 :=
  replay_one_prime 116475043 988 1 3 2 1016 6 1523486463585090273644563090472910406069549311325792605773388019613077863829005532710553569092876759647625598323278054580676101442849848181123464868591128188875726746532063746910219772620663691933830339499885157171278235965751643004883803436569477031602033003295884447631300993701443098778945512925078487035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116475043.2 (lucasChecks_of_half (116475043) (runP 116475043 988) 3 1016 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116475043 988) (runQ 116475043 988 1) 2 1016 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain374 : intervalExcluded (runQ 116063459 497 3) 1523486463585090273644563090472910406069549311325792605773388019613077863829005532710553569092876759647625598323278054580676101442849848181123464868591128188875726746532063746910219772620663691933830339499885157171278235965751643004883803436569477031602033003295884447631300993701443098778945512925078487035 :=
  intervalExcluded_join _ 614687216656431273103171966549320493856294801766834809813936495186834297989846306288300005034225415402677350705577601567839865607207203268852630115297128252628552555157102701889719162699743753373199387154678326677607820437378780755821280573792063234918257317041621104087991910717783504733506870259230965755 _ _ midreplayChain373 rw374 (by decide +kernel)
private theorem smallPrime1013 : IsPrimeNat 1013 :=
  primeNatOfCompact 1013 3 10 [2,2,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6079 : IsPrimeNat 6079 :=
  primeNatOfCompact 6079 17 13 [2,3,1013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1013 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69957133 : IsPrimeNat 69957133 :=
  primeNatOfCompact 69957133 22 27 [2,2,3,7,137,6079]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime137 (PrimeFactors.cons smallPrime6079 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw375 : intervalExcluded (runQ 69957133 988 3) 3660140143729221618415168813360452716879150443326365791597277145411440514660007614148484891708692267313538647626209156592682855109448252471962163473349636877291501372660609270848745982174173687830653859808529778347693431062703145244983541635024696867988402490032465638345356389502393818501044171237710888970 :=
  replay_one_prime 69957133 988 3 3 3 1018 24 3660140143729221618415168813360452716879150443326365791597277145411440514660007614148484891708692267313538647626209156592682855109448252471962163473349636877291501372660609270848745982174173687830653859808529778347693431062703145244983541635024696867988402490032465638345356389502393818501044171237710888970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69957133.2 (lucasChecks_of_half (69957133) (runP 69957133 988) 3 1018 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69957133 988) (runQ 69957133 988 3) 3 1018 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain375 : intervalExcluded (runQ 116063459 497 3) 3660140143729221618415168813360452716879150443326365791597277145411440514660007614148484891708692267313538647626209156592682855109448252471962163473349636877291501372660609270848745982174173687830653859808529778347693431062703145244983541635024696867988402490032465638345356389502393818501044171237710888970 :=
  intervalExcluded_join _ 1523486463585090273644563090472910406069549311325792605773388019613077863829005532710553569092876759647625598323278054580676101442849848181123464868591128188875726746532063746910219772620663691933830339499885157171278235965751643004883803436569477031602033003295884447631300993701443098778945512925078487035 _ _ midreplayChain374 rw375 (by decide +kernel)
private theorem smallPrime367 : IsPrimeNat 367 :=
  primeNatOfCompact 367 6 9 [2,3,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2203 : IsPrimeNat 2203 :=
  primeNatOfCompact 2203 5 12 [2,3,367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime367 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83969549 : IsPrimeNat 83969549 :=
  primeNatOfCompact 83969549 2 27 [2,2,13,733,2203]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime733 (PrimeFactors.cons smallPrime2203 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw376 : intervalExcluded (runQ 83969549 989 3) 8786532665532131438816162463854611911330527230990583771620582322268869407679377818316662444988782746888877845672798039300951799827837867481184456542021026730753408999628166309742511813305082242715886969902882436332140214968437137842763296303630579025206727506071557706913365997168132758096891566094035189770 :=
  replay_one_prime 83969549 989 3 3 3 1019 24 8786532665532131438816162463854611911330527230990583771620582322268869407679377818316662444988782746888877845672798039300951799827837867481184456542021026730753408999628166309742511813305082242715886969902882436332140214968437137842763296303630579025206727506071557706913365997168132758096891566094035189770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83969549.2 (lucasChecks_of_half (83969549) (runP 83969549 989) 3 1019 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83969549 989) (runQ 83969549 989 3) 3 1019 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain376 : intervalExcluded (runQ 116063459 497 3) 8786532665532131438816162463854611911330527230990583771620582322268869407679377818316662444988782746888877845672798039300951799827837867481184456542021026730753408999628166309742511813305082242715886969902882436332140214968437137842763296303630579025206727506071557706913365997168132758096891566094035189770 :=
  intervalExcluded_join _ 3660140143729221618415168813360452716879150443326365791597277145411440514660007614148484891708692267313538647626209156592682855109448252471962163473349636877291501372660609270848745982174173687830653859808529778347693431062703145244983541635024696867988402490032465638345356389502393818501044171237710888970 _ _ midreplayChain375 rw376 (by decide +kernel)
private theorem smallPrime306191 : IsPrimeNat 306191 :=
  primeNatOfCompact 306191 7 19 [2,5,67,457]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime457 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102880177 : IsPrimeNat 102880177 :=
  primeNatOfCompact 102880177 10 27 [2,2,2,2,3,7,306191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime306191 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw377 : intervalExcluded (runQ 102880177 990 3) 21530663118036455849314409554399740213062069608772845588527647949093839392943257303866002052474968801237075885549799639117625305686863444598631845901469142528838449786961191946660245603496520295236250755035071531944081683820187295626343928388157943130687901811057968920446654237822308582662659947585559592970 :=
  replay_one_prime 102880177 990 3 3 3 1020 24 21530663118036455849314409554399740213062069608772845588527647949093839392943257303866002052474968801237075885549799639117625305686863444598631845901469142528838449786961191946660245603496520295236250755035071531944081683820187295626343928388157943130687901811057968920446654237822308582662659947585559592970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102880177.2 (lucasChecks_of_half (102880177) (runP 102880177 990) 3 1020 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102880177 990) (runQ 102880177 990 3) 3 1020 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain377 : intervalExcluded (runQ 116063459 497 3) 21530663118036455849314409554399740213062069608772845588527647949093839392943257303866002052474968801237075885549799639117625305686863444598631845901469142528838449786961191946660245603496520295236250755035071531944081683820187295626343928388157943130687901811057968920446654237822308582662659947585559592970 :=
  intervalExcluded_join _ 8786532665532131438816162463854611911330527230990583771620582322268869407679377818316662444988782746888877845672798039300951799827837867481184456542021026730753408999628166309742511813305082242715886969902882436332140214968437137842763296303630579025206727506071557706913365997168132758096891566094035189770 _ _ midreplayChain376 rw377 (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime509 : IsPrimeNat 509 :=
  primeNatOfCompact 509 2 9 [2,2,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime127 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127612409 : IsPrimeNat 127612409 :=
  primeNatOfCompact 127612409 6 27 [2,2,2,7,11,11,37,509]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime509 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw378 : intervalExcluded (runQ 127612409 993 1) 53413201026279017400079955182222662730508793142943180576702077755713313206927835375967238763892779479290853744756256035895638080367261495268800868404479007015499721567151940141485437879716124088559629577194338568813012772423018355150631448935713285084882483770698999722469896280963119108454832270733884784635 :=
  replay_one_prime 127612409 993 1 3 2 1021 6 53413201026279017400079955182222662730508793142943180576702077755713313206927835375967238763892779479290853744756256035895638080367261495268800868404479007015499721567151940141485437879716124088559629577194338568813012772423018355150631448935713285084882483770698999722469896280963119108454832270733884784635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime127612409.2 (lucasChecks_of_half (127612409) (runP 127612409 993) 3 1021 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 127612409 993) (runQ 127612409 993 1) 2 1021 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain378 : intervalExcluded (runQ 116063459 497 3) 53413201026279017400079955182222662730508793142943180576702077755713313206927835375967238763892779479290853744756256035895638080367261495268800868404479007015499721567151940141485437879716124088559629577194338568813012772423018355150631448935713285084882483770698999722469896280963119108454832270733884784635 :=
  intervalExcluded_join _ 21530663118036455849314409554399740213062069608772845588527647949093839392943257303866002052474968801237075885549799639117625305686863444598631845901469142528838449786961191946660245603496520295236250755035071531944081683820187295626343928388157943130687901811057968920446654237822308582662659947585559592970 _ _ midreplayChain377 rw378 (by decide +kernel)
private theorem smallPrime14747 : IsPrimeNat 14747 :=
  primeNatOfCompact 14747 2 14 [2,73,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117977 : IsPrimeNat 117977 :=
  primeNatOfCompact 117977 3 17 [2,2,2,14747]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime14747 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3067403 : IsPrimeNat 3067403 :=
  primeNatOfCompact 3067403 2 22 [2,13,117977]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime117977 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79752479 : IsPrimeNat 79752479 :=
  primeNatOfCompact 79752479 7 27 [2,13,3067403]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime3067403 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw379 : intervalExcluded (runQ 79752479 995 1) 133524168270221927503633638762862131463688149150069567517893666452731666292920928883562861483332544993293708550576603239936960117917383244099204823023440471621987614661835345368116181030885945028566806480487970903461272518079289624123161140794232514449377834545557800438898892074976478391581581478341231247355 :=
  replay_one_prime 79752479 995 1 3 2 1023 6 133524168270221927503633638762862131463688149150069567517893666452731666292920928883562861483332544993293708550576603239936960117917383244099204823023440471621987614661835345368116181030885945028566806480487970903461272518079289624123161140794232514449377834545557800438898892074976478391581581478341231247355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79752479.2 (lucasChecks_of_half (79752479) (runP 79752479 995) 3 1023 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79752479 995) (runQ 79752479 995 1) 2 1023 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain379 : intervalExcluded (runQ 116063459 497 3) 133524168270221927503633638762862131463688149150069567517893666452731666292920928883562861483332544993293708550576603239936960117917383244099204823023440471621987614661835345368116181030885945028566806480487970903461272518079289624123161140794232514449377834545557800438898892074976478391581581478341231247355 :=
  intervalExcluded_join _ 53413201026279017400079955182222662730508793142943180576702077755713313206927835375967238763892779479290853744756256035895638080367261495268800868404479007015499721567151940141485437879716124088559629577194338568813012772423018355150631448935713285084882483770698999722469896280963119108454832270733884784635 _ _ midreplayChain378 rw379 (by decide +kernel)
private theorem smallPrime20143 : IsPrimeNat 20143 :=
  primeNatOfCompact 20143 5 15 [2,3,3,3,373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime373 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98740987 : IsPrimeNat 98740987 :=
  primeNatOfCompact 98740987 3 27 [2,3,19,43,20143]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime20143 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw380 : intervalExcluded (runQ 98740987 994 3) 330630679539272900363416454499087503114437922544854818002082688529130576014261415771660339722067812885408343561941772945234047453817675209308977345782438594885572095470168224692643599095154288471670696714552998123984278023787182884804870845508601240701830194368028953203721975756757491592679842495988928348170 :=
  replay_one_prime 98740987 994 3 3 3 1024 24 330630679539272900363416454499087503114437922544854818002082688529130576014261415771660339722067812885408343561941772945234047453817675209308977345782438594885572095470168224692643599095154288471670696714552998123984278023787182884804870845508601240701830194368028953203721975756757491592679842495988928348170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98740987.2 (lucasChecks_of_half (98740987) (runP 98740987 994) 3 1024 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98740987 994) (runQ 98740987 994 3) 3 1024 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain380 : intervalExcluded (runQ 116063459 497 3) 330630679539272900363416454499087503114437922544854818002082688529130576014261415771660339722067812885408343561941772945234047453817675209308977345782438594885572095470168224692643599095154288471670696714552998123984278023787182884804870845508601240701830194368028953203721975756757491592679842495988928348170 :=
  intervalExcluded_join _ 133524168270221927503633638762862131463688149150069567517893666452731666292920928883562861483332544993293708550576603239936960117917383244099204823023440471621987614661835345368116181030885945028566806480487970903461272518079289624123161140794232514449377834545557800438898892074976478391581581478341231247355 _ _ midreplayChain379 rw380 (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3229 : IsPrimeNat 3229 :=
  primeNatOfCompact 3229 6 12 [2,2,3,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime269 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7685021 : IsPrimeNat 7685021 :=
  primeNatOfCompact 7685021 3 23 [2,2,5,7,17,3229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime3229 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61480169 : IsPrimeNat 61480169 :=
  primeNatOfCompact 61480169 3 26 [2,2,2,7685021]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7685021 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122960339 : IsPrimeNat 122960339 :=
  primeNatOfCompact 122960339 2 27 [2,61480169]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61480169 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw381 : intervalExcluded (runQ 122960339 997 1) 823456634881507912052750909678184087295275724772147378419852944908750142470802981094432486583927382726655913978352837400886157017318617403095794660847959112942908117131789442113549619489225169843206464290003965279210159332823401317035748650455645860062501474082464475420825805616074765528231216724082467799035 :=
  replay_one_prime 122960339 997 1 3 2 1025 6 823456634881507912052750909678184087295275724772147378419852944908750142470802981094432486583927382726655913978352837400886157017318617403095794660847959112942908117131789442113549619489225169843206464290003965279210159332823401317035748650455645860062501474082464475420825805616074765528231216724082467799035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122960339.2 (lucasChecks_of_half (122960339) (runP 122960339 997) 3 1025 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122960339 997) (runQ 122960339 997 1) 2 1025 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain381 : intervalExcluded (runQ 116063459 497 3) 823456634881507912052750909678184087295275724772147378419852944908750142470802981094432486583927382726655913978352837400886157017318617403095794660847959112942908117131789442113549619489225169843206464290003965279210159332823401317035748650455645860062501474082464475420825805616074765528231216724082467799035 :=
  intervalExcluded_join _ 330630679539272900363416454499087503114437922544854818002082688529130576014261415771660339722067812885408343561941772945234047453817675209308977345782438594885572095470168224692643599095154288471670696714552998123984278023787182884804870845508601240701830194368028953203721975756757491592679842495988928348170 _ _ midreplayChain380 rw381 (by decide +kernel)
private theorem smallPrime401 : IsPrimeNat 401 :=
  primeNatOfCompact 401 3 9 [2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76615061 : IsPrimeNat 76615061 :=
  primeNatOfCompact 76615061 7 27 [2,2,5,41,233,401]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime233 (PrimeFactors.cons smallPrime401 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw382 : intervalExcluded (runQ 76615061 999 1) 2052342432540022728919254074691500784406811847362824284296324751844203409333777491147996646951641148197325291221334557868841736811979476692036312514861908413041274875191981803065314353881011184599047785552151917541755261071750434719675723146317187214751775017452348917635940147095713870519050273321702486179835 :=
  replay_one_prime 76615061 999 1 3 2 1027 6 2052342432540022728919254074691500784406811847362824284296324751844203409333777491147996646951641148197325291221334557868841736811979476692036312514861908413041274875191981803065314353881011184599047785552151917541755261071750434719675723146317187214751775017452348917635940147095713870519050273321702486179835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76615061.2 (lucasChecks_of_half (76615061) (runP 76615061 999) 3 1027 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76615061 999) (runQ 76615061 999 1) 2 1027 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain382 : intervalExcluded (runQ 116063459 497 3) 2052342432540022728919254074691500784406811847362824284296324751844203409333777491147996646951641148197325291221334557868841736811979476692036312514861908413041274875191981803065314353881011184599047785552151917541755261071750434719675723146317187214751775017452348917635940147095713870519050273321702486179835 :=
  intervalExcluded_join _ 823456634881507912052750909678184087295275724772147378419852944908750142470802981094432486583927382726655913978352837400886157017318617403095794660847959112942908117131789442113549619489225169843206464290003965279210159332823401317035748650455645860062501474082464475420825805616074765528231216724082467799035 _ _ midreplayChain381 rw382 (by decide +kernel)
private theorem smallPrime17863 : IsPrimeNat 17863 :=
  primeNatOfCompact 17863 6 15 [2,3,13,229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime229 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71453 : IsPrimeNat 71453 :=
  primeNatOfCompact 71453 2 17 [2,2,17863]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17863 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95175397 : IsPrimeNat 95175397 :=
  primeNatOfCompact 95175397 2 27 [2,2,3,3,37,71453]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime71453 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw383 : intervalExcluded (runQ 95175397 1000 1) 5099062853893502260969638528451507457045024791589220409265054919102617216009154602896539275177012156427474982500663450884323807593122220447407926282746170061493348249961513946285759938517146915947888074171132565080064898710776804298771508168944155277441453547644091461821609852090908460545563119145765421711355 :=
  replay_one_prime 95175397 1000 1 3 2 1028 6 5099062853893502260969638528451507457045024791589220409265054919102617216009154602896539275177012156427474982500663450884323807593122220447407926282746170061493348249961513946285759938517146915947888074171132565080064898710776804298771508168944155277441453547644091461821609852090908460545563119145765421711355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95175397.2 (lucasChecks_of_half (95175397) (runP 95175397 1000) 3 1028 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95175397 1000) (runQ 95175397 1000 1) 2 1028 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain383 : intervalExcluded (runQ 116063459 497 3) 5099062853893502260969638528451507457045024791589220409265054919102617216009154602896539275177012156427474982500663450884323807593122220447407926282746170061493348249961513946285759938517146915947888074171132565080064898710776804298771508168944155277441453547644091461821609852090908460545563119145765421711355 :=
  intervalExcluded_join _ 2052342432540022728919254074691500784406811847362824284296324751844203409333777491147996646951641148197325291221334557868841736811979476692036312514861908413041274875191981803065314353881011184599047785552151917541755261071750434719675723146317187214751775017452348917635940147095713870519050273321702486179835 _ _ midreplayChain382 rw383 (by decide +kernel)
#print axioms midreplayChain383
end Erdos287
