module

public import CompactPrime
public import MidReplay288

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime317 : IsPrimeNat 317 :=
  primeNatOfCompact 317 2 9 [2,2,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime79 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15217 : IsPrimeNat 15217 :=
  primeNatOfCompact 15217 10 14 [2,2,2,2,3,317]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime317 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime243473 : IsPrimeNat 243473 :=
  primeNatOfCompact 243473 3 18 [2,2,2,2,15217]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime15217 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime486947 : IsPrimeNat 486947 :=
  primeNatOfCompact 486947 2 19 [2,243473]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime243473 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68172581 : IsPrimeNat 68172581 :=
  primeNatOfCompact 68172581 2 27 [2,2,5,7,486947]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime486947 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw288 : intervalExcluded (runQ 68172581 875 3) 343467728764564142187498460071027818639290307625111612254254282006629541231483770153363493011465421123332115757978592478642748150542727942521485193280429876374175270025668888281866713104716428215303609971026351991539403865603423648047079644120641654238106389607201541980170 :=
  replay_one_prime 68172581 875 3 3 3 905 24 343467728764564142187498460071027818639290307625111612254254282006629541231483770153363493011465421123332115757978592478642748150542727942521485193280429876374175270025668888281866713104716428215303609971026351991539403865603423648047079644120641654238106389607201541980170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68172581.2 (lucasChecks_of_half (68172581) (runP 68172581 875) 3 905 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68172581 875) (runQ 68172581 875 3) 3 905 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain288 : intervalExcluded (runQ 116063459 497 3) 343467728764564142187498460071027818639290307625111612254254282006629541231483770153363493011465421123332115757978592478642748150542727942521485193280429876374175270025668888281866713104716428215303609971026351991539403865603423648047079644120641654238106389607201541980170 :=
  intervalExcluded_join _ 137430772024364766556472999990289507864012969711513477567894922452244739740255875128900960906654092993385624955415331972050557513324054853062643870415985378633956408443352699109943839067155573874202456353233684324331308180754212706895123018950372821050365053650055263682570 _ _ midreplayChain287 rw288 (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime105491 : IsPrimeNat 105491 :=
  primeNatOfCompact 105491 2 17 [2,5,7,11,137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime137 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83548873 : IsPrimeNat 83548873 :=
  primeNatOfCompact 83548873 5 27 [2,2,2,3,3,11,105491]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime105491 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw289 : intervalExcluded (runQ 83548873 876 3) 841873410958256558189494131905314665993388125407819947525704937504950170462154018023890191291167691401468055794591440207225781215491291372502938276160237768512583383490066679068902209118747860286352308295642037146706319599752560658833854484914417021953429121475703010754570 :=
  replay_one_prime 83548873 876 3 3 3 906 24 841873410958256558189494131905314665993388125407819947525704937504950170462154018023890191291167691401468055794591440207225781215491291372502938276160237768512583383490066679068902209118747860286352308295642037146706319599752560658833854484914417021953429121475703010754570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83548873.2 (lucasChecks_of_half (83548873) (runP 83548873 876) 3 906 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83548873 876) (runQ 83548873 876 3) 3 906 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain289 : intervalExcluded (runQ 116063459 497 3) 841873410958256558189494131905314665993388125407819947525704937504950170462154018023890191291167691401468055794591440207225781215491291372502938276160237768512583383490066679068902209118747860286352308295642037146706319599752560658833854484914417021953429121475703010754570 :=
  intervalExcluded_join _ 343467728764564142187498460071027818639290307625111612254254282006629541231483770153363493011465421123332115757978592478642748150542727942521485193280429876374175270025668888281866713104716428215303609971026351991539403865603423648047079644120641654238106389607201541980170 _ _ midreplayChain288 rw289 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime138571 : IsPrimeNat 138571 :=
  primeNatOfCompact 138571 19 18 [2,3,5,31,149]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime149 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103651109 : IsPrimeNat 103651109 :=
  primeNatOfCompact 103651109 2 27 [2,2,11,17,138571]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime138571 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw290 : intervalExcluded (runQ 103651109 877 3) 2088863908037061013686303079659210917762571515858786385625120826684610770468233760543537357387254598125624703787046390904306801035533784653254668272606308080541422698872735285595984074799144888766063291351714511272349675472529450825216988004278719460738872558911772122152970 :=
  replay_one_prime 103651109 877 3 3 3 907 24 2088863908037061013686303079659210917762571515858786385625120826684610770468233760543537357387254598125624703787046390904306801035533784653254668272606308080541422698872735285595984074799144888766063291351714511272349675472529450825216988004278719460738872558911772122152970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103651109.2 (lucasChecks_of_half (103651109) (runP 103651109 877) 3 907 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103651109 877) (runQ 103651109 877 3) 3 907 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain290 : intervalExcluded (runQ 116063459 497 3) 2088863908037061013686303079659210917762571515858786385625120826684610770468233760543537357387254598125624703787046390904306801035533784653254668272606308080541422698872735285595984074799144888766063291351714511272349675472529450825216988004278719460738872558911772122152970 :=
  intervalExcluded_join _ 841873410958256558189494131905314665993388125407819947525704937504950170462154018023890191291167691401468055794591440207225781215491291372502938276160237768512583383490066679068902209118747860286352308295642037146706319599752560658833854484914417021953429121475703010754570 _ _ midreplayChain289 rw290 (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128183707 : IsPrimeNat 128183707 :=
  primeNatOfCompact 128183707 2 27 [2,3,3,7,7,17,83,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime103 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw291 : intervalExcluded (runQ 128183707 878 3) 5166530715087622923928157177290480358173081635921300705630838930769914452352735158270635644870565329706946526200709438952266840136677345933537343903150387350855148662142185668990708879356412332686891917038414067727593112434827912423986174653721806713916580354232135356252170 :=
  replay_one_prime 128183707 878 3 3 3 908 24 5166530715087622923928157177290480358173081635921300705630838930769914452352735158270635644870565329706946526200709438952266840136677345933537343903150387350855148662142185668990708879356412332686891917038414067727593112434827912423986174653721806713916580354232135356252170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128183707.2 (lucasChecks_of_half (128183707) (runP 128183707 878) 3 908 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128183707 878) (runQ 128183707 878 3) 3 908 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain291 : intervalExcluded (runQ 116063459 497 3) 5166530715087622923928157177290480358173081635921300705630838930769914452352735158270635644870565329706946526200709438952266840136677345933537343903150387350855148662142185668990708879356412332686891917038414067727593112434827912423986174653721806713916580354232135356252170 :=
  intervalExcluded_join _ 2088863908037061013686303079659210917762571515858786385625120826684610770468233760543537357387254598125624703787046390904306801035533784653254668272606308080541422698872735285595984074799144888766063291351714511272349675472529450825216988004278719460738872558911772122152970 _ _ midreplayChain290 rw291 (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6917 : IsPrimeNat 6917 :=
  primeNatOfCompact 6917 2 13 [2,2,7,13,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13197637 : IsPrimeNat 13197637 :=
  primeNatOfCompact 13197637 2 24 [2,2,3,3,53,6917]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime6917 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79185823 : IsPrimeNat 79185823 :=
  primeNatOfCompact 79185823 13 27 [2,3,13197637]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13197637 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw292 : intervalExcluded (runQ 79185823 882 1) 12766551890373772334261405592119553765979641883398318621128930681134247414116229913952965653340371693513619776784712275712341739401630134575616786561025129820789305168060958487269676542128563059614474646539424564084020457210942795051644751717991781207838215154614093700136955 :=
  replay_one_prime 79185823 882 1 3 2 910 6 12766551890373772334261405592119553765979641883398318621128930681134247414116229913952965653340371693513619776784712275712341739401630134575616786561025129820789305168060958487269676542128563059614474646539424564084020457210942795051644751717991781207838215154614093700136955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79185823.2 (lucasChecks_of_half (79185823) (runP 79185823 882) 3 910 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79185823 882) (runQ 79185823 882 1) 2 910 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain292 : intervalExcluded (runQ 116063459 497 3) 12766551890373772334261405592119553765979641883398318621128930681134247414116229913952965653340371693513619776784712275712341739401630134575616786561025129820789305168060958487269676542128563059614474646539424564084020457210942795051644751717991781207838215154614093700136955 :=
  intervalExcluded_join _ 5166530715087622923928157177290480358173081635921300705630838930769914452352735158270635644870565329706946526200709438952266840136677345933537343903150387350855148662142185668990708879356412332686891917038414067727593112434827912423986174653721806713916580354232135356252170 _ _ midreplayChain291 rw292 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2153 : IsPrimeNat 2153 :=
  primeNatOfCompact 2153 3 12 [2,2,2,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime269 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime733 : IsPrimeNat 733 :=
  primeNatOfCompact 733 6 10 [2,2,3,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97845239 : IsPrimeNat 97845239 :=
  primeNatOfCompact 97845239 7 27 [2,31,733,2153]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime733 (PrimeFactors.cons smallPrime2153 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw293 : intervalExcluded (runQ 97845239 881 3) 31549746497413395662438088662332252448916976697091816995638491306960672223343173176584332756379379089124953006161894008812864715478886100789869622330640976284887680786315996229678132125172527948457377772030999018480158947560448319067320878257275078957419911772253423465922570 :=
  replay_one_prime 97845239 881 3 3 3 911 24 31549746497413395662438088662332252448916976697091816995638491306960672223343173176584332756379379089124953006161894008812864715478886100789869622330640976284887680786315996229678132125172527948457377772030999018480158947560448319067320878257275078957419911772253423465922570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97845239.2 (lucasChecks_of_half (97845239) (runP 97845239 881) 3 911 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97845239 881) (runQ 97845239 881 3) 3 911 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain293 : intervalExcluded (runQ 116063459 497 3) 31549746497413395662438088662332252448916976697091816995638491306960672223343173176584332756379379089124953006161894008812864715478886100789869622330640976284887680786315996229678132125172527948457377772030999018480158947560448319067320878257275078957419911772253423465922570 :=
  intervalExcluded_join _ 12766551890373772334261405592119553765979641883398318621128930681134247414116229913952965653340371693513619776784712275712341739401630134575616786561025129820789305168060958487269676542128563059614474646539424564084020457210942795051644751717991781207838215154614093700136955 _ _ midreplayChain292 rw293 (by decide +kernel)
private theorem smallPrime953 : IsPrimeNat 953 :=
  primeNatOfCompact 953 3 10 [2,2,2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108643 : IsPrimeNat 108643 :=
  primeNatOfCompact 108643 5 17 [2,3,19,953]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime953 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121245589 : IsPrimeNat 121245589 :=
  primeNatOfCompact 121245589 2 27 [2,2,3,3,31,108643]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime108643 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw294 : intervalExcluded (runQ 121245589 882 3) 78190163077420131470726976013594203839915629451079820832496496014156120637718153683981873317703507783659017314668104974511574818792255438288236131605465605070395681813008113823281772758230267652157841003697813079163693522391757243280426767342264051973216256810510732880773130 :=
  replay_one_prime 121245589 882 3 3 3 912 24 78190163077420131470726976013594203839915629451079820832496496014156120637718153683981873317703507783659017314668104974511574818792255438288236131605465605070395681813008113823281772758230267652157841003697813079163693522391757243280426767342264051973216256810510732880773130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121245589.2 (lucasChecks_of_half (121245589) (runP 121245589 882) 3 912 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121245589 882) (runQ 121245589 882 3) 3 912 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain294 : intervalExcluded (runQ 116063459 497 3) 78190163077420131470726976013594203839915629451079820832496496014156120637718153683981873317703507783659017314668104974511574818792255438288236131605465605070395681813008113823281772758230267652157841003697813079163693522391757243280426767342264051973216256810510732880773130 :=
  intervalExcluded_join _ 31549746497413395662438088662332252448916976697091816995638491306960672223343173176584332756379379089124953006161894008812864715478886100789869622330640976284887680786315996229678132125172527948457377772030999018480158947560448319067320878257275078957419911772253423465922570 _ _ midreplayChain293 rw294 (by decide +kernel)
private theorem smallPrime8513 : IsPrimeNat 8513 :=
  primeNatOfCompact 8513 5 14 [2,2,2,2,2,2,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12360877 : IsPrimeNat 12360877 :=
  primeNatOfCompact 12360877 2 24 [2,2,3,11,11,8513]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime8513 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74165263 : IsPrimeNat 74165263 :=
  primeNatOfCompact 74165263 5 27 [2,3,12360877]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime12360877 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw295 : intervalExcluded (runQ 74165263 886 1) 191313978726261238650786478582504331866883917931229004827053347844871796866972029402139636497296844697504603535355459839326913343788695420295324805807886960324800904904707538113823776293268144047126656147513367419610296920231252783309018654762898613327343484379528880623452155 :=
  replay_one_prime 74165263 886 1 3 2 914 6 191313978726261238650786478582504331866883917931229004827053347844871796866972029402139636497296844697504603535355459839326913343788695420295324805807886960324800904904707538113823776293268144047126656147513367419610296920231252783309018654762898613327343484379528880623452155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74165263.2 (lucasChecks_of_half (74165263) (runP 74165263 886) 3 914 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74165263 886) (runQ 74165263 886 1) 2 914 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain295 : intervalExcluded (runQ 116063459 497 3) 191313978726261238650786478582504331866883917931229004827053347844871796866972029402139636497296844697504603535355459839326913343788695420295324805807886960324800904904707538113823776293268144047126656147513367419610296920231252783309018654762898613327343484379528880623452155 :=
  intervalExcluded_join _ 78190163077420131470726976013594203839915629451079820832496496014156120637718153683981873317703507783659017314668104974511574818792255438288236131605465605070395681813008113823281772758230267652157841003697813079163693522391757243280426767342264051973216256810510732880773130 _ _ midreplayChain294 rw295 (by decide +kernel)
private theorem smallPrime673 : IsPrimeNat 673 :=
  primeNatOfCompact 673 5 10 [2,2,2,2,2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime349 : IsPrimeNat 349 :=
  primeNatOfCompact 349 2 9 [2,2,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1409263 : IsPrimeNat 1409263 :=
  primeNatOfCompact 1409263 3 21 [2,3,349,673]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime349 (PrimeFactors.cons smallPrime673 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90192833 : IsPrimeNat 90192833 :=
  primeNatOfCompact 90192833 3 27 [2,2,2,2,2,2,1409263]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1409263 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw296 : intervalExcluded (runQ 90192833 885 3) 465316215054026913165629310353821301108213947555395121220634422459027264050360920678951009107360659267910051728543714189394005860177571090944854894965805722160046645403769899634583453082289824557419519371517539496746676006713053890627354936310676043251263471425455794547589130 :=
  replay_one_prime 90192833 885 3 3 3 915 24 465316215054026913165629310353821301108213947555395121220634422459027264050360920678951009107360659267910051728543714189394005860177571090944854894965805722160046645403769899634583453082289824557419519371517539496746676006713053890627354936310676043251263471425455794547589130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90192833.2 (lucasChecks_of_half (90192833) (runP 90192833 885) 3 915 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90192833 885) (runQ 90192833 885 3) 3 915 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain296 : intervalExcluded (runQ 116063459 497 3) 465316215054026913165629310353821301108213947555395121220634422459027264050360920678951009107360659267910051728543714189394005860177571090944854894965805722160046645403769899634583453082289824557419519371517539496746676006713053890627354936310676043251263471425455794547589130 :=
  intervalExcluded_join _ 191313978726261238650786478582504331866883917931229004827053347844871796866972029402139636497296844697504603535355459839326913343788695420295324805807886960324800904904707538113823776293268144047126656147513367419610296920231252783309018654762898613327343484379528880623452155 _ _ midreplayChain295 rw296 (by decide +kernel)
private theorem smallPrime571 : IsPrimeNat 571 :=
  primeNatOfCompact 571 3 10 [2,3,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime479 : IsPrimeNat 479 :=
  primeNatOfCompact 479 13 9 [2,239]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime239 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime111591673 : IsPrimeNat 111591673 :=
  primeNatOfCompact 111591673 10 27 [2,2,2,3,17,479,571]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime479 (PrimeFactors.cons smallPrime571 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw297 : intervalExcluded (runQ 111591673 888 1) 1151431065745692867351850469986215887767985920780219904014954210909233250229373134168752388370561829055509053272663802899467986998679135294818192671062312419631231206999439603083878209869951156612165153511112147487052316735146104449214175518973149173115093305477039553710653435 :=
  replay_one_prime 111591673 888 1 3 2 916 6 1151431065745692867351850469986215887767985920780219904014954210909233250229373134168752388370561829055509053272663802899467986998679135294818192671062312419631231206999439603083878209869951156612165153511112147487052316735146104449214175518973149173115093305477039553710653435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime111591673.2 (lucasChecks_of_half (111591673) (runP 111591673 888) 3 916 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111591673 888) (runQ 111591673 888 1) 2 916 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain297 : intervalExcluded (runQ 116063459 497 3) 1151431065745692867351850469986215887767985920780219904014954210909233250229373134168752388370561829055509053272663802899467986998679135294818192671062312419631231206999439603083878209869951156612165153511112147487052316735146104449214175518973149173115093305477039553710653435 :=
  intervalExcluded_join _ 465316215054026913165629310353821301108213947555395121220634422459027264050360920678951009107360659267910051728543714189394005860177571090944854894965805722160046645403769899634583453082289824557419519371517539496746676006713053890627354936310676043251263471425455794547589130 _ _ midreplayChain296 rw297 (by decide +kernel)
private theorem smallPrime68246377 : IsPrimeNat 68246377 :=
  primeNatOfCompact 68246377 5 27 [2,2,2,3,11,31,31,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime269 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw298 : intervalExcluded (runQ 68246377 890 1) 2816733417103347542840598108868086394941086892039301954449894436673569547652149112887742335985509538423420707262245192324727861733660172631847486451357551163586738445154372546804373653681840852255700686655436496831837086146389800763089123189756719261504428636561877022005002235 :=
  replay_one_prime 68246377 890 1 3 2 918 6 2816733417103347542840598108868086394941086892039301954449894436673569547652149112887742335985509538423420707262245192324727861733660172631847486451357551163586738445154372546804373653681840852255700686655436496831837086146389800763089123189756719261504428636561877022005002235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68246377.2 (lucasChecks_of_half (68246377) (runP 68246377 890) 3 918 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68246377 890) (runQ 68246377 890 1) 2 918 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain298 : intervalExcluded (runQ 116063459 497 3) 2816733417103347542840598108868086394941086892039301954449894436673569547652149112887742335985509538423420707262245192324727861733660172631847486451357551163586738445154372546804373653681840852255700686655436496831837086146389800763089123189756719261504428636561877022005002235 :=
  intervalExcluded_join _ 1151431065745692867351850469986215887767985920780219904014954210909233250229373134168752388370561829055509053272663802899467986998679135294818192671062312419631231206999439603083878209869951156612165153511112147487052316735146104449214175518973149173115093305477039553710653435 _ _ midreplayChain297 rw298 (by decide +kernel)
private theorem smallPrime2269 : IsPrimeNat 2269 :=
  primeNatOfCompact 2269 2 12 [2,2,3,3,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85069349 : IsPrimeNat 85069349 :=
  primeNatOfCompact 85069349 2 27 [2,2,7,13,103,2269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime103 (PrimeFactors.cons smallPrime2269 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw299 : intervalExcluded (runQ 85069349 889 3) 7022136225620511435799714082757513603788671602544313808174173783512120707154690526188305955113970954589161148288319269737773649137286284750877906374526139130301857476260012368425655681955560935432444683550922273758940885390305746227545381309645421205346695685524126107969781770 :=
  replay_one_prime 85069349 889 3 3 3 919 24 7022136225620511435799714082757513603788671602544313808174173783512120707154690526188305955113970954589161148288319269737773649137286284750877906374526139130301857476260012368425655681955560935432444683550922273758940885390305746227545381309645421205346695685524126107969781770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85069349.2 (lucasChecks_of_half (85069349) (runP 85069349 889) 3 919 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85069349 889) (runQ 85069349 889 3) 3 919 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain299 : intervalExcluded (runQ 116063459 497 3) 7022136225620511435799714082757513603788671602544313808174173783512120707154690526188305955113970954589161148288319269737773649137286284750877906374526139130301857476260012368425655681955560935432444683550922273758940885390305746227545381309645421205346695685524126107969781770 :=
  intervalExcluded_join _ 2816733417103347542840598108868086394941086892039301954449894436673569547652149112887742335985509538423420707262245192324727861733660172631847486451357551163586738445154372546804373653681840852255700686655436496831837086146389800763089123189756719261504428636561877022005002235 _ _ midreplayChain298 rw299 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3299 : IsPrimeNat 3299 :=
  primeNatOfCompact 3299 2 12 [2,17,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime97 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime105462433 : IsPrimeNat 105462433 :=
  primeNatOfCompact 105462433 7 27 [2,2,2,2,2,3,3,3,37,3299]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime3299 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw300 : intervalExcluded (runQ 105462433 892 1) 17411008310675471860581915299997669752619156049785506752274398031986903644136601309923482832217469282909534199622473557834065029492739214622610616009386315035234086812292889298688815118105762255932193003268318002163386986220754989227377478363633239690729386809013366719082659835 :=
  replay_one_prime 105462433 892 1 3 2 920 6 17411008310675471860581915299997669752619156049785506752274398031986903644136601309923482832217469282909534199622473557834065029492739214622610616009386315035234086812292889298688815118105762255932193003268318002163386986220754989227377478363633239690729386809013366719082659835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime105462433.2 (lucasChecks_of_half (105462433) (runP 105462433 892) 3 920 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105462433 892) (runQ 105462433 892 1) 2 920 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain300 : intervalExcluded (runQ 116063459 497 3) 17411008310675471860581915299997669752619156049785506752274398031986903644136601309923482832217469282909534199622473557834065029492739214622610616009386315035234086812292889298688815118105762255932193003268318002163386986220754989227377478363633239690729386809013366719082659835 :=
  intervalExcluded_join _ 7022136225620511435799714082757513603788671602544313808174173783512120707154690526188305955113970954589161148288319269737773649137286284750877906374526139130301857476260012368425655681955560935432444683550922273758940885390305746227545381309645421205346695685524126107969781770 _ _ midreplayChain299 rw300 (by decide +kernel)
private theorem smallPrime13001 : IsPrimeNat 13001 :=
  primeNatOfCompact 13001 3 14 [2,2,2,5,5,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime130140011 : IsPrimeNat 130140011 :=
  primeNatOfCompact 130140011 2 27 [2,5,7,11,13,13001]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13001 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw301 : intervalExcluded (runQ 130140011 891 3) 42970160058272073532882005927983190783778414198538400804418468800186963107590688334983822437380950748026245378650517282561352611937189156467078782758184824769495493154927528526734153479035519674582140783713228780774310529779374665599755062267442508429843620189347508111603138570 :=
  replay_one_prime 130140011 891 3 3 3 921 24 42970160058272073532882005927983190783778414198538400804418468800186963107590688334983822437380950748026245378650517282561352611937189156467078782758184824769495493154927528526734153479035519674582140783713228780774310529779374665599755062267442508429843620189347508111603138570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime130140011.2 (lucasChecks_of_half (130140011) (runP 130140011 891) 3 921 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 130140011 891) (runQ 130140011 891 3) 3 921 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain301 : intervalExcluded (runQ 116063459 497 3) 42970160058272073532882005927983190783778414198538400804418468800186963107590688334983822437380950748026245378650517282561352611937189156467078782758184824769495493154927528526734153479035519674582140783713228780774310529779374665599755062267442508429843620189347508111603138570 :=
  intervalExcluded_join _ 17411008310675471860581915299997669752619156049785506752274398031986903644136601309923482832217469282909534199622473557834065029492739214622610616009386315035234086812292889298688815118105762255932193003268318002163386986220754989227377478363633239690729386809013366719082659835 _ _ midreplayChain300 rw301 (by decide +kernel)
private theorem smallPrime4271 : IsPrimeNat 4271 :=
  primeNatOfCompact 4271 7 13 [2,5,7,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime281887 : IsPrimeNat 281887 :=
  primeNatOfCompact 281887 5 19 [2,3,11,4271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime4271 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80619683 : IsPrimeNat 80619683 :=
  primeNatOfCompact 80619683 2 27 [2,11,13,281887]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime281887 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw302 : intervalExcluded (runQ 80619683 893 3) 106477344076977405387606349420644375704463012376074409158584194495464221421240119222617664448482015251850217781432942128954259136357325364154557860057065039846270636263552405502678633667955990626282499620945385265489224815091655262850200865516953928960058883020613732107257118730 :=
  replay_one_prime 80619683 893 3 3 3 923 24 106477344076977405387606349420644375704463012376074409158584194495464221421240119222617664448482015251850217781432942128954259136357325364154557860057065039846270636263552405502678633667955990626282499620945385265489224815091655262850200865516953928960058883020613732107257118730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80619683.2 (lucasChecks_of_half (80619683) (runP 80619683 893) 3 923 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80619683 893) (runQ 80619683 893 3) 3 923 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain302 : intervalExcluded (runQ 116063459 497 3) 106477344076977405387606349420644375704463012376074409158584194495464221421240119222617664448482015251850217781432942128954259136357325364154557860057065039846270636263552405502678633667955990626282499620945385265489224815091655262850200865516953928960058883020613732107257118730 :=
  intervalExcluded_join _ 42970160058272073532882005927983190783778414198538400804418468800186963107590688334983822437380950748026245378650517282561352611937189156467078782758184824769495493154927528526734153479035519674582140783713228780774310529779374665599755062267442508429843620189347508111603138570 _ _ midreplayChain301 rw302 (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime58363 : IsPrimeNat 58363 :=
  primeNatOfCompact 58363 2 16 [2,3,71,137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime137 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99450553 : IsPrimeNat 99450553 :=
  primeNatOfCompact 99450553 5 27 [2,2,2,3,71,58363]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime58363 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw303 : intervalExcluded (runQ 99450553 896 1) 262695916341588133863107122269243176759913857484317916754137146374874056799672005717890427253850066052751371685099263591535044433653712408323341004780972154645625430307686535351959473707249423132725811425612004637898544537868943532705600746079333978790280552925576401918141399035 :=
  replay_one_prime 99450553 896 1 3 2 924 6 262695916341588133863107122269243176759913857484317916754137146374874056799672005717890427253850066052751371685099263591535044433653712408323341004780972154645625430307686535351959473707249423132725811425612004637898544537868943532705600746079333978790280552925576401918141399035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99450553.2 (lucasChecks_of_half (99450553) (runP 99450553 896) 3 924 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99450553 896) (runQ 99450553 896 1) 2 924 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain303 : intervalExcluded (runQ 116063459 497 3) 262695916341588133863107122269243176759913857484317916754137146374874056799672005717890427253850066052751371685099263591535044433653712408323341004780972154645625430307686535351959473707249423132725811425612004637898544537868943532705600746079333978790280552925576401918141399035 :=
  intervalExcluded_join _ 106477344076977405387606349420644375704463012376074409158584194495464221421240119222617664448482015251850217781432942128954259136357325364154557860057065039846270636263552405502678633667955990626282499620945385265489224815091655262850200865516953928960058883020613732107257118730 _ _ midreplayChain302 rw303 (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3037 : IsPrimeNat 3037 :=
  primeNatOfCompact 3037 2 12 [2,2,3,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime18223 : IsPrimeNat 18223 :=
  primeNatOfCompact 18223 3 15 [2,3,3037]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3037 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123952847 : IsPrimeNat 123952847 :=
  primeNatOfCompact 123952847 5 27 [2,19,179,18223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime18223 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw304 : intervalExcluded (runQ 123952847 895 3) 654836111887958505243288814517698907007898852205144875057342281879948291625066253275289425332026205995588273974167669027928157580438597764879288586649530445467699876585660253501888999946238821546000316289638664799475347163231055412252897685181449610137268728186144407538284625930 :=
  replay_one_prime 123952847 895 3 3 3 925 24 654836111887958505243288814517698907007898852205144875057342281879948291625066253275289425332026205995588273974167669027928157580438597764879288586649530445467699876585660253501888999946238821546000316289638664799475347163231055412252897685181449610137268728186144407538284625930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123952847.2 (lucasChecks_of_half (123952847) (runP 123952847 895) 3 925 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123952847 895) (runQ 123952847 895 3) 3 925 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain304 : intervalExcluded (runQ 116063459 497 3) 654836111887958505243288814517698907007898852205144875057342281879948291625066253275289425332026205995588273974167669027928157580438597764879288586649530445467699876585660253501888999946238821546000316289638664799475347163231055412252897685181449610137268728186144407538284625930 :=
  intervalExcluded_join _ 262695916341588133863107122269243176759913857484317916754137146374874056799672005717890427253850066052751371685099263591535044433653712408323341004780972154645625430307686535351959473707249423132725811425612004637898544537868943532705600746079333978790280552925576401918141399035 _ _ midreplayChain303 rw304 (by decide +kernel)
private theorem smallPrime331 : IsPrimeNat 331 :=
  primeNatOfCompact 331 3 9 [2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1652353 : IsPrimeNat 1652353 :=
  primeNatOfCompact 1652353 5 21 [2,2,2,2,2,2,2,3,13,331]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime331 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76008239 : IsPrimeNat 76008239 :=
  primeNatOfCompact 76008239 13 27 [2,23,1652353]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime1652353 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw305 : intervalExcluded (runQ 76008239 899 1) 1606189479398103418749700823245727571030140222474577891477833046172355494423770167046916846849328187502652729673115649003129749047349873738287294782153078560168461447272554167988482460895301823899107102707159242827860477034168906890755378154333748553069389178263844173476171612155 :=
  replay_one_prime 76008239 899 1 3 2 927 6 1606189479398103418749700823245727571030140222474577891477833046172355494423770167046916846849328187502652729673115649003129749047349873738287294782153078560168461447272554167988482460895301823899107102707159242827860477034168906890755378154333748553069389178263844173476171612155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76008239.2 (lucasChecks_of_half (76008239) (runP 76008239 899) 3 927 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76008239 899) (runQ 76008239 899 1) 2 927 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain305 : intervalExcluded (runQ 116063459 497 3) 1606189479398103418749700823245727571030140222474577891477833046172355494423770167046916846849328187502652729673115649003129749047349873738287294782153078560168461447272554167988482460895301823899107102707159242827860477034168906890755378154333748553069389178263844173476171612155 :=
  intervalExcluded_join _ 654836111887958505243288814517698907007898852205144875057342281879948291625066253275289425332026205995588273974167669027928157580438597764879288586649530445467699876585660253501888999946238821546000316289638664799475347163231055412252897685181449610137268728186144407538284625930 _ _ midreplayChain304 rw305 (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime857 : IsPrimeNat 857 :=
  primeNatOfCompact 857 3 10 [2,2,2,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime107 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3940487 : IsPrimeNat 3940487 :=
  primeNatOfCompact 3940487 10 22 [2,11,11,19,857]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime857 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94571689 : IsPrimeNat 94571689 :=
  primeNatOfCompact 94571689 29 27 [2,2,2,3,3940487]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3940487 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw306 : intervalExcluded (runQ 94571689 898 3) 3996936487917036038891349004916135958002864156509574988551369470263207761360871061502663374403274760975176931165237621636179379278975757703492470988285985575453722157671614810353928049135440321171475221124713124486199491333224132082377927421500852568497956354092977502569176760330 :=
  replay_one_prime 94571689 898 3 3 3 928 24 3996936487917036038891349004916135958002864156509574988551369470263207761360871061502663374403274760975176931165237621636179379278975757703492470988285985575453722157671614810353928049135440321171475221124713124486199491333224132082377927421500852568497956354092977502569176760330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94571689.2 (lucasChecks_of_half (94571689) (runP 94571689 898) 3 928 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94571689 898) (runQ 94571689 898 3) 3 928 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain306 : intervalExcluded (runQ 116063459 497 3) 3996936487917036038891349004916135958002864156509574988551369470263207761360871061502663374403274760975176931165237621636179379278975757703492470988285985575453722157671614810353928049135440321171475221124713124486199491333224132082377927421500852568497956354092977502569176760330 :=
  intervalExcluded_join _ 1606189479398103418749700823245727571030140222474577891477833046172355494423770167046916846849328187502652729673115649003129749047349873738287294782153078560168461447272554167988482460895301823899107102707159242827860477034168906890755378154333748553069389178263844173476171612155 _ _ midreplayChain305 rw306 (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2719 : IsPrimeNat 2719 :=
  primeNatOfCompact 2719 3 12 [2,3,3,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime151 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65257 : IsPrimeNat 65257 :=
  primeNatOfCompact 65257 5 16 [2,2,2,3,2719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2719 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1174627 : IsPrimeNat 1174627 :=
  primeNatOfCompact 1174627 2 21 [2,3,3,65257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime65257 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117462701 : IsPrimeNat 117462701 :=
  primeNatOfCompact 117462701 3 27 [2,2,5,5,1174627]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1174627 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw307 : intervalExcluded (runQ 117462701 899 3) 9928784408115813962940196608968496018089282291652873208541045200663711622483793233233678604411578536347673272231817459540173152889590985593453507538566033776553012712793058959870647009616367007024881698536251402939377121134562746209954352358271947887037471992952849611980810485770 :=
  replay_one_prime 117462701 899 3 3 3 929 24 9928784408115813962940196608968496018089282291652873208541045200663711622483793233233678604411578536347673272231817459540173152889590985593453507538566033776553012712793058959870647009616367007024881698536251402939377121134562746209954352358271947887037471992952849611980810485770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117462701.2 (lucasChecks_of_half (117462701) (runP 117462701 899) 3 929 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117462701 899) (runQ 117462701 899 3) 3 929 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain307 : intervalExcluded (runQ 116063459 497 3) 9928784408115813962940196608968496018089282291652873208541045200663711622483793233233678604411578536347673272231817459540173152889590985593453507538566033776553012712793058959870647009616367007024881698536251402939377121134562746209954352358271947887037471992952849611980810485770 :=
  intervalExcluded_join _ 3996936487917036038891349004916135958002864156509574988551369470263207761360871061502663374403274760975176931165237621636179379278975757703492470988285985575453722157671614810353928049135440321171475221124713124486199491333224132082377927421500852568497956354092977502569176760330 _ _ midreplayChain306 rw307 (by decide +kernel)
private theorem smallPrime20857 : IsPrimeNat 20857 :=
  primeNatOfCompact 20857 10 15 [2,2,2,3,11,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime79 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime433 : IsPrimeNat 433 :=
  primeNatOfCompact 433 5 9 [2,2,2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1733 : IsPrimeNat 1733 :=
  primeNatOfCompact 1733 2 11 [2,2,433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime433 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72290363 : IsPrimeNat 72290363 :=
  primeNatOfCompact 72290363 2 27 [2,1733,20857]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1733 (PrimeFactors.cons smallPrime20857 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw308 : intervalExcluded (runQ 72290363 901 3) 24441986193095707459388844128612422515696409306067568605915399747376405183009451636818952090612880212777739379755481846101833817195912471656122550207190453799535162323618796270978018983916661738573583388627924793854241069451059626827224902495963724364588614217985501298305815019530 :=
  replay_one_prime 72290363 901 3 3 3 931 24 24441986193095707459388844128612422515696409306067568605915399747376405183009451636818952090612880212777739379755481846101833817195912471656122550207190453799535162323618796270978018983916661738573583388627924793854241069451059626827224902495963724364588614217985501298305815019530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72290363.2 (lucasChecks_of_half (72290363) (runP 72290363 901) 3 931 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72290363 901) (runQ 72290363 901 3) 3 931 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain308 : intervalExcluded (runQ 116063459 497 3) 24441986193095707459388844128612422515696409306067568605915399747376405183009451636818952090612880212777739379755481846101833817195912471656122550207190453799535162323618796270978018983916661738573583388627924793854241069451059626827224902495963724364588614217985501298305815019530 :=
  intervalExcluded_join _ 9928784408115813962940196608968496018089282291652873208541045200663711622483793233233678604411578536347673272231817459540173152889590985593453507538566033776553012712793058959870647009616367007024881698536251402939377121134562746209954352358271947887037471992952849611980810485770 _ _ midreplayChain307 rw308 (by decide +kernel)
private theorem smallPrime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129593 : IsPrimeNat 129593 :=
  primeNatOfCompact 129593 3 17 [2,2,2,97,167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime167 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87086497 : IsPrimeNat 87086497 :=
  primeNatOfCompact 87086497 10 27 [2,2,2,2,2,3,7,129593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime129593 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw309 : intervalExcluded (runQ 87086497 902 3) 58889369729104023128918143516304471941188835970947480100393067395544716460780175109688652712459123239191037459913090504860289950839792570280591937275258690656785262375576709459769580554154954533740635776112940715935068228444958723986770988811884577035131868360620950398558808309770 :=
  replay_one_prime 87086497 902 3 3 3 932 24 58889369729104023128918143516304471941188835970947480100393067395544716460780175109688652712459123239191037459913090504860289950839792570280591937275258690656785262375576709459769580554154954533740635776112940715935068228444958723986770988811884577035131868360620950398558808309770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87086497.2 (lucasChecks_of_half (87086497) (runP 87086497 902) 3 932 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87086497 902) (runQ 87086497 902 3) 3 932 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain309 : intervalExcluded (runQ 116063459 497 3) 58889369729104023128918143516304471941188835970947480100393067395544716460780175109688652712459123239191037459913090504860289950839792570280591937275258690656785262375576709459769580554154954533740635776112940715935068228444958723986770988811884577035131868360620950398558808309770 :=
  intervalExcluded_join _ 24441986193095707459388844128612422515696409306067568605915399747376405183009451636818952090612880212777739379755481846101833817195912471656122550207190453799535162323618796270978018983916661738573583388627924793854241069451059626827224902495963724364588614217985501298305815019530 _ _ midreplayChain308 rw309 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11681 : IsPrimeNat 11681 :=
  primeNatOfCompact 11681 3 14 [2,2,2,2,2,5,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5349899 : IsPrimeNat 5349899 :=
  primeNatOfCompact 5349899 2 23 [2,229,11681]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime229 (PrimeFactors.cons smallPrime11681 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106997981 : IsPrimeNat 106997981 :=
  primeNatOfCompact 106997981 2 27 [2,2,5,5349899]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5349899 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw310 : intervalExcluded (runQ 106997981 905 1) 144707707404436015236014007326826317953249541972771164002146865953747411760538362716854700880741585727661570346688054739193877825042085674403092382354782766218730488717257088037860699449455207648484113575046030030987394694285552744070547848818519788384600565190817621219669400616955 :=
  replay_one_prime 106997981 905 1 3 2 933 6 144707707404436015236014007326826317953249541972771164002146865953747411760538362716854700880741585727661570346688054739193877825042085674403092382354782766218730488717257088037860699449455207648484113575046030030987394694285552744070547848818519788384600565190817621219669400616955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106997981.2 (lucasChecks_of_half (106997981) (runP 106997981 905) 3 933 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106997981 905) (runQ 106997981 905 1) 2 933 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain310 : intervalExcluded (runQ 116063459 497 3) 144707707404436015236014007326826317953249541972771164002146865953747411760538362716854700880741585727661570346688054739193877825042085674403092382354782766218730488717257088037860699449455207648484113575046030030987394694285552744070547848818519788384600565190817621219669400616955 :=
  intervalExcluded_join _ 58889369729104023128918143516304471941188835970947480100393067395544716460780175109688652712459123239191037459913090504860289950839792570280591937275258690656785262375576709459769580554154954533740635776112940715935068228444958723986770988811884577035131868360620950398558808309770 _ _ midreplayChain309 rw310 (by decide +kernel)
private theorem smallPrime131400001 : IsPrimeNat 131400001 :=
  primeNatOfCompact 131400001 7 27 [2,2,2,2,2,2,3,3,5,5,5,5,5,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw311 : intervalExcluded (runQ 131400001 904 3) 355419657827947235872576993742694743107036903219167713503926063585616178291853051349316028918043701130329105391556514312510818038789122248178720558185314503007752126391582474540935196628039434397664385316675497290323145327695787546802826707642293717902140651619846931860932599480330 :=
  replay_one_prime 131400001 904 3 3 3 934 24 355419657827947235872576993742694743107036903219167713503926063585616178291853051349316028918043701130329105391556514312510818038789122248178720558185314503007752126391582474540935196628039434397664385316675497290323145327695787546802826707642293717902140651619846931860932599480330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime131400001.2 (lucasChecks_of_half (131400001) (runP 131400001 904) 3 934 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 131400001 904) (runQ 131400001 904 3) 3 934 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain311 : intervalExcluded (runQ 116063459 497 3) 355419657827947235872576993742694743107036903219167713503926063585616178291853051349316028918043701130329105391556514312510818038789122248178720558185314503007752126391582474540935196628039434397664385316675497290323145327695787546802826707642293717902140651619846931860932599480330 :=
  intervalExcluded_join _ 144707707404436015236014007326826317953249541972771164002146865953747411760538362716854700880741585727661570346688054739193877825042085674403092382354782766218730488717257088037860699449455207648484113575046030030987394694285552744070547848818519788384600565190817621219669400616955 _ _ midreplayChain310 rw311 (by decide +kernel)
private theorem smallPrime1777 : IsPrimeNat 1777 :=
  primeNatOfCompact 1777 5 11 [2,2,2,2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95959 : IsPrimeNat 95959 :=
  primeNatOfCompact 95959 3 17 [2,3,3,3,1777]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1777 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81757069 : IsPrimeNat 81757069 :=
  primeNatOfCompact 81757069 2 27 [2,2,3,71,95959]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime95959 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw312 : intervalExcluded (runQ 81757069 906 3) 884568318656127629453931358348591256346772493008910003752974551391901718360666741761336019443667864761361597317058101332813064853590889823319949016051385649810017828912903262161588026022836556074937034107877228481124971219854164642610601883686555978421700270829945804265026297528330 :=
  replay_one_prime 81757069 906 3 3 3 936 24 884568318656127629453931358348591256346772493008910003752974551391901718360666741761336019443667864761361597317058101332813064853590889823319949016051385649810017828912903262161588026022836556074937034107877228481124971219854164642610601883686555978421700270829945804265026297528330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81757069.2 (lucasChecks_of_half (81757069) (runP 81757069 906) 3 936 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81757069 906) (runQ 81757069 906 3) 3 936 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain312 : intervalExcluded (runQ 116063459 497 3) 884568318656127629453931358348591256346772493008910003752974551391901718360666741761336019443667864761361597317058101332813064853590889823319949016051385649810017828912903262161588026022836556074937034107877228481124971219854164642610601883686555978421700270829945804265026297528330 :=
  intervalExcluded_join _ 355419657827947235872576993742694743107036903219167713503926063585616178291853051349316028918043701130329105391556514312510818038789122248178720558185314503007752126391582474540935196628039434397664385316675497290323145327695787546802826707642293717902140651619846931860932599480330 _ _ midreplayChain311 rw312 (by decide +kernel)
private theorem smallPrime373 : IsPrimeNat 373 :=
  primeNatOfCompact 373 2 9 [2,2,3,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1493 : IsPrimeNat 1493 :=
  primeNatOfCompact 1493 2 11 [2,2,373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime373 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5109047 : IsPrimeNat 5109047 :=
  primeNatOfCompact 5109047 5 23 [2,29,59,1493]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime1493 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102180941 : IsPrimeNat 102180941 :=
  primeNatOfCompact 102180941 2 27 [2,2,5,5109047]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5109047 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw313 : intervalExcluded (runQ 102180941 907 3) 2211087659687775171923103611883817914213275812237504394092025760127907162660390994705969997137453127454377515786924116515483037774603792393148441623614337007396488075791891765827386951783849462336677765708357052738114921850797181243150485178265498703832081565775277811360928324648970 :=
  replay_one_prime 102180941 907 3 3 3 937 24 2211087659687775171923103611883817914213275812237504394092025760127907162660390994705969997137453127454377515786924116515483037774603792393148441623614337007396488075791891765827386951783849462336677765708357052738114921850797181243150485178265498703832081565775277811360928324648970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102180941.2 (lucasChecks_of_half (102180941) (runP 102180941 907) 3 937 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102180941 907) (runQ 102180941 907 3) 3 937 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain313 : intervalExcluded (runQ 116063459 497 3) 2211087659687775171923103611883817914213275812237504394092025760127907162660390994705969997137453127454377515786924116515483037774603792393148441623614337007396488075791891765827386951783849462336677765708357052738114921850797181243150485178265498703832081565775277811360928324648970 :=
  intervalExcluded_join _ 884568318656127629453931358348591256346772493008910003752974551391901718360666741761336019443667864761361597317058101332813064853590889823319949016051385649810017828912903262161588026022836556074937034107877228481124971219854164642610601883686555978421700270829945804265026297528330 _ _ midreplayChain312 rw313 (by decide +kernel)
private theorem smallPrime4049 : IsPrimeNat 4049 :=
  primeNatOfCompact 4049 3 12 [2,2,2,2,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime653 : IsPrimeNat 653 :=
  primeNatOfCompact 653 2 10 [2,2,163]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime163 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1307 : IsPrimeNat 1307 :=
  primeNatOfCompact 1307 2 11 [2,653]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime653 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127009033 : IsPrimeNat 127009033 :=
  primeNatOfCompact 127009033 11 27 [2,2,2,3,1307,4049]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1307 (PrimeFactors.cons smallPrime4049 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw314 : intervalExcluded (runQ 127009033 910 1) 5496682703972698910795157780043756332843032179055289761461075305715484554859794599846430630609297086054555710091561323221927074554048188497041525504686963261486147364846813896896855973618100565915738894109792731053396317169173853445297220270702607987070036359251064836588418587688955 :=
  replay_one_prime 127009033 910 1 3 2 938 6 5496682703972698910795157780043756332843032179055289761461075305715484554859794599846430630609297086054555710091561323221927074554048188497041525504686963261486147364846813896896855973618100565915738894109792731053396317169173853445297220270702607987070036359251064836588418587688955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime127009033.2 (lucasChecks_of_half (127009033) (runP 127009033 910) 3 938 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 127009033 910) (runQ 127009033 910 1) 2 938 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain314 : intervalExcluded (runQ 116063459 497 3) 5496682703972698910795157780043756332843032179055289761461075305715484554859794599846430630609297086054555710091561323221927074554048188497041525504686963261486147364846813896896855973618100565915738894109792731053396317169173853445297220270702607987070036359251064836588418587688955 :=
  intervalExcluded_join _ 2211087659687775171923103611883817914213275812237504394092025760127907162660390994705969997137453127454377515786924116515483037774603792393148441623614337007396488075791891765827386951783849462336677765708357052738114921850797181243150485178265498703832081565775277811360928324648970 _ _ midreplayChain313 rw314 (by decide +kernel)
private theorem smallPrime4861 : IsPrimeNat 4861 :=
  primeNatOfCompact 4861 11 13 [2,2,3,3,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29167 : IsPrimeNat 29167 :=
  primeNatOfCompact 29167 3 15 [2,3,4861]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4861 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75950869 : IsPrimeNat 75950869 :=
  primeNatOfCompact 75950869 6 27 [2,2,3,7,31,29167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime29167 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw315 : intervalExcluded (runQ 75950869 910 3) 13147972805493172585614307114248611010326534321199433316834130345470206633182683093724323464237196835126247676899206123882393189057907318583430449113541032398253032091730847753185952201183542972433847277137768282461885547633399403371537136034860711589995650950171853163049698585477130 :=
  replay_one_prime 75950869 910 3 3 3 940 24 13147972805493172585614307114248611010326534321199433316834130345470206633182683093724323464237196835126247676899206123882393189057907318583430449113541032398253032091730847753185952201183542972433847277137768282461885547633399403371537136034860711589995650950171853163049698585477130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75950869.2 (lucasChecks_of_half (75950869) (runP 75950869 910) 3 940 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75950869 910) (runQ 75950869 910 3) 3 940 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain315 : intervalExcluded (runQ 116063459 497 3) 13147972805493172585614307114248611010326534321199433316834130345470206633182683093724323464237196835126247676899206123882393189057907318583430449113541032398253032091730847753185952201183542972433847277137768282461885547633399403371537136034860711589995650950171853163049698585477130 :=
  intervalExcluded_join _ 5496682703972698910795157780043756332843032179055289761461075305715484554859794599846430630609297086054555710091561323221927074554048188497041525504686963261486147364846813896896855973618100565915738894109792731053396317169173853445297220270702607987070036359251064836588418587688955 _ _ midreplayChain314 rw315 (by decide +kernel)
private theorem smallPrime236993 : IsPrimeNat 236993 :=
  primeNatOfCompact 236993 3 18 [2,2,2,2,2,2,7,23,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime473987 : IsPrimeNat 473987 :=
  primeNatOfCompact 473987 2 19 [2,236993]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime236993 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94797401 : IsPrimeNat 94797401 :=
  primeNatOfCompact 94797401 3 27 [2,2,2,5,5,473987]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime473987 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw316 : intervalExcluded (runQ 94797401 911 3) 32821050418249494534702066485811462977176459033984337456591447422301585825401911214253658503709884017137283489207542299676252657037834611229746646881063171988491254330893250438746599156947868437385314611833793557190784254887405283923014965663875178458910465168725645080130436946984970 :=
  replay_one_prime 94797401 911 3 3 3 941 24 32821050418249494534702066485811462977176459033984337456591447422301585825401911214253658503709884017137283489207542299676252657037834611229746646881063171988491254330893250438746599156947868437385314611833793557190784254887405283923014965663875178458910465168725645080130436946984970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94797401.2 (lucasChecks_of_half (94797401) (runP 94797401 911) 3 941 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94797401 911) (runQ 94797401 911 3) 3 941 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain316 : intervalExcluded (runQ 116063459 497 3) 32821050418249494534702066485811462977176459033984337456591447422301585825401911214253658503709884017137283489207542299676252657037834611229746646881063171988491254330893250438746599156947868437385314611833793557190784254887405283923014965663875178458910465168725645080130436946984970 :=
  intervalExcluded_join _ 13147972805493172585614307114248611010326534321199433316834130345470206633182683093724323464237196835126247676899206123882393189057907318583430449113541032398253032091730847753185952201183542972433847277137768282461885547633399403371537136034860711589995650950171853163049698585477130 _ _ midreplayChain315 rw316 (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime773 : IsPrimeNat 773 :=
  primeNatOfCompact 773 2 10 [2,2,193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime193 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15461 : IsPrimeNat 15461 :=
  primeNatOfCompact 15461 2 14 [2,2,5,773]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime773 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115029841 : IsPrimeNat 115029841 :=
  primeNatOfCompact 115029841 19 27 [2,2,2,2,3,5,31,15461]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime15461 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw317 : intervalExcluded (runQ 115029841 912 3) 79651977190054458447803810364681228807992208807965778178286946895246870144548279505504908754830649178235234422417737100883888042772177821922661598307148580682962032167384251092331139760138515857441095785615852301910266917655299488901056849458056792548038228212491798719035270202654730 :=
  replay_one_prime 115029841 912 3 3 3 942 24 79651977190054458447803810364681228807992208807965778178286946895246870144548279505504908754830649178235234422417737100883888042772177821922661598307148580682962032167384251092331139760138515857441095785615852301910266917655299488901056849458056792548038228212491798719035270202654730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115029841.2 (lucasChecks_of_half (115029841) (runP 115029841 912) 3 942 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115029841 912) (runQ 115029841 912 3) 3 942 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain317 : intervalExcluded (runQ 116063459 497 3) 79651977190054458447803810364681228807992208807965778178286946895246870144548279505504908754830649178235234422417737100883888042772177821922661598307148580682962032167384251092331139760138515857441095785615852301910266917655299488901056849458056792548038228212491798719035270202654730 :=
  intervalExcluded_join _ 32821050418249494534702066485811462977176459033984337456591447422301585825401911214253658503709884017137283489207542299676252657037834611229746646881063171988491254330893250438746599156947868437385314611833793557190784254887405283923014965663875178458910465168725645080130436946984970 _ _ midreplayChain316 rw317 (by decide +kernel)
private theorem smallPrime2251 : IsPrimeNat 2251 :=
  primeNatOfCompact 2251 7 12 [2,3,3,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71676343 : IsPrimeNat 71676343 :=
  primeNatOfCompact 71676343 5 27 [2,3,3,29,61,2251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime2251 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw318 : intervalExcluded (runQ 71676343 916 1) 198528047611663465739608681486601266942658147283620995319599211063379622828726749675206113797721219745469588092245406606335452120718389532369139315534354290587784464506265534839504870498034540101951008828245056718075785110801431149824743087465627037636365402694796006878685771847434235 :=
  replay_one_prime 71676343 916 1 3 2 944 6 198528047611663465739608681486601266942658147283620995319599211063379622828726749675206113797721219745469588092245406606335452120718389532369139315534354290587784464506265534839504870498034540101951008828245056718075785110801431149824743087465627037636365402694796006878685771847434235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71676343.2 (lucasChecks_of_half (71676343) (runP 71676343 916) 3 944 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71676343 916) (runQ 71676343 916 1) 2 944 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain318 : intervalExcluded (runQ 116063459 497 3) 198528047611663465739608681486601266942658147283620995319599211063379622828726749675206113797721219745469588092245406606335452120718389532369139315534354290587784464506265534839504870498034540101951008828245056718075785110801431149824743087465627037636365402694796006878685771847434235 :=
  intervalExcluded_join _ 79651977190054458447803810364681228807992208807965778178286946895246870144548279505504908754830649178235234422417737100883888042772177821922661598307148580682962032167384251092331139760138515857441095785615852301910266917655299488901056849458056792548038228212491798719035270202654730 _ _ midreplayChain317 rw318 (by decide +kernel)
private theorem smallPrime739 : IsPrimeNat 739 :=
  primeNatOfCompact 739 3 10 [2,3,3,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime20693 : IsPrimeNat 20693 :=
  primeNatOfCompact 20693 2 15 [2,2,7,739]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime739 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87945251 : IsPrimeNat 87945251 :=
  primeNatOfCompact 87945251 2 27 [2,5,5,5,17,20693]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime20693 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw319 : intervalExcluded (runQ 87945251 917 1) 487178844427029264648721995627433212048501787264816694742698517316121941041487119693039310185653749063103820395500184421831608427764264360975463878190241575485223688516143005066804274645321752420757489290524417591461415898171441967416100925731646875380252088690125031036913999790735355 :=
  replay_one_prime 87945251 917 1 3 2 945 6 487178844427029264648721995627433212048501787264816694742698517316121941041487119693039310185653749063103820395500184421831608427764264360975463878190241575485223688516143005066804274645321752420757489290524417591461415898171441967416100925731646875380252088690125031036913999790735355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87945251.2 (lucasChecks_of_half (87945251) (runP 87945251 917) 3 945 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87945251 917) (runQ 87945251 917 1) 2 945 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain319 : intervalExcluded (runQ 116063459 497 3) 487178844427029264648721995627433212048501787264816694742698517316121941041487119693039310185653749063103820395500184421831608427764264360975463878190241575485223688516143005066804274645321752420757489290524417591461415898171441967416100925731646875380252088690125031036913999790735355 :=
  intervalExcluded_join _ 198528047611663465739608681486601266942658147283620995319599211063379622828726749675206113797721219745469588092245406606335452120718389532369139315534354290587784464506265534839504870498034540101951008828245056718075785110801431149824743087465627037636365402694796006878685771847434235 _ _ midreplayChain318 rw319 (by decide +kernel)
private theorem smallPrime32869 : IsPrimeNat 32869 :=
  primeNatOfCompact 32869 6 16 [2,2,3,3,11,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime83 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2,2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109256557 : IsPrimeNat 109256557 :=
  primeNatOfCompact 109256557 5 27 [2,2,3,277,32869]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime277 (PrimeFactors.cons smallPrime32869 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw320 : intervalExcluded (runQ 109256557 918 1) 1210468617238601210968428066512025930675215704027050177017682077931970740986341078440002903545969967537569462391067107029903346812659770149908022772234357157858839804371340611745655033507841164196538107824538941630249185356905157848379769215962609363497169597079021374118572099412951035 :=
  replay_one_prime 109256557 918 1 3 2 946 6 1210468617238601210968428066512025930675215704027050177017682077931970740986341078440002903545969967537569462391067107029903346812659770149908022772234357157858839804371340611745655033507841164196538107824538941630249185356905157848379769215962609363497169597079021374118572099412951035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109256557.2 (lucasChecks_of_half (109256557) (runP 109256557 918) 3 946 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109256557 918) (runQ 109256557 918 1) 2 946 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain320 : intervalExcluded (runQ 116063459 497 3) 1210468617238601210968428066512025930675215704027050177017682077931970740986341078440002903545969967537569462391067107029903346812659770149908022772234357157858839804371340611745655033507841164196538107824538941630249185356905157848379769215962609363497169597079021374118572099412951035 :=
  intervalExcluded_join _ 487178844427029264648721995627433212048501787264816694742698517316121941041487119693039310185653749063103820395500184421831608427764264360975463878190241575485223688516143005066804274645321752420757489290524417591461415898171441967416100925731646875380252088690125031036913999790735355 _ _ midreplayChain319 rw320 (by decide +kernel)
private theorem smallPrime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2,2,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10639 : IsPrimeNat 10639 :=
  primeNatOfCompact 10639 6 14 [2,3,3,3,197]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime197 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67472539 : IsPrimeNat 67472539 :=
  primeNatOfCompact 67472539 2 27 [2,3,7,151,10639]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime10639 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw321 : intervalExcluded (runQ 67472539 918 3) 2990150640932519684379748136724728148865053030121664922089113889717975834367901484662203114074652633525963645967365002383969604096080458957560045129830359947131034897802889758215337769756157326358227493666212047892584121563047687187358835231647893968334658469185645516801300872109752330 :=
  replay_one_prime 67472539 918 3 3 3 948 24 2990150640932519684379748136724728148865053030121664922089113889717975834367901484662203114074652633525963645967365002383969604096080458957560045129830359947131034897802889758215337769756157326358227493666212047892584121563047687187358835231647893968334658469185645516801300872109752330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67472539.2 (lucasChecks_of_half (67472539) (runP 67472539 918) 3 948 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67472539 918) (runQ 67472539 918 3) 3 948 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain321 : intervalExcluded (runQ 116063459 497 3) 2990150640932519684379748136724728148865053030121664922089113889717975834367901484662203114074652633525963645967365002383969604096080458957560045129830359947131034897802889758215337769756157326358227493666212047892584121563047687187358835231647893968334658469185645516801300872109752330 :=
  intervalExcluded_join _ 1210468617238601210968428066512025930675215704027050177017682077931970740986341078440002903545969967537569462391067107029903346812659770149908022772234357157858839804371340611745655033507841164196538107824538941630249185356905157848379769215962609363497169597079021374118572099412951035 _ _ midreplayChain320 rw321 (by decide +kernel)
private theorem smallPrime647 : IsPrimeNat 647 :=
  primeNatOfCompact 647 5 10 [2,17,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime491 : IsPrimeNat 491 :=
  primeNatOfCompact 491 2 9 [2,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime20331329 : IsPrimeNat 20331329 :=
  primeNatOfCompact 20331329 3 25 [2,2,2,2,2,2,491,647]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime491 (PrimeFactors.cons smallPrime647 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime40662659 : IsPrimeNat 40662659 :=
  primeNatOfCompact 40662659 2 26 [2,20331329]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime20331329 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81325319 : IsPrimeNat 81325319 :=
  primeNatOfCompact 81325319 11 27 [2,40662659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime40662659 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw322 : intervalExcluded (runQ 81325319 921 1) 7208116319200367450407115533588980011400784121272241099449580028658628209152193060371635799711480110024882516743560588651098146444954442114294176237768388665061338446562753736262843608661830460545436394411515307479615712118070190680809270944500958312921705785003119324582869277805117435 :=
  replay_one_prime 81325319 921 1 3 2 949 6 7208116319200367450407115533588980011400784121272241099449580028658628209152193060371635799711480110024882516743560588651098146444954442114294176237768388665061338446562753736262843608661830460545436394411515307479615712118070190680809270944500958312921705785003119324582869277805117435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81325319.2 (lucasChecks_of_half (81325319) (runP 81325319 921) 3 949 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81325319 921) (runQ 81325319 921 1) 2 949 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain322 : intervalExcluded (runQ 116063459 497 3) 7208116319200367450407115533588980011400784121272241099449580028658628209152193060371635799711480110024882516743560588651098146444954442114294176237768388665061338446562753736262843608661830460545436394411515307479615712118070190680809270944500958312921705785003119324582869277805117435 :=
  intervalExcluded_join _ 2990150640932519684379748136724728148865053030121664922089113889717975834367901484662203114074652633525963645967365002383969604096080458957560045129830359947131034897802889758215337769756157326358227493666212047892584121563047687187358835231647893968334658469185645516801300872109752330 _ _ midreplayChain321 rw322 (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2677 : IsPrimeNat 2677 :=
  primeNatOfCompact 2677 2 12 [2,2,3,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime223 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1259 : IsPrimeNat 1259 :=
  primeNatOfCompact 1259 2 11 [2,17,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101110291 : IsPrimeNat 101110291 :=
  primeNatOfCompact 101110291 12 27 [2,3,5,1259,2677]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1259 (PrimeFactors.cons smallPrime2677 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw323 : intervalExcluded (runQ 101110291 920 3) 17923440019858957828805848768248964220992889068901545600761971226340034101512398706296046963058219789222785305244330698405101394231480582914625626467104222942561183514852194555421869781028164143036760607380810556432454232867633838316997281023793752221208815231036445877729600207134392330 :=
  replay_one_prime 101110291 920 3 3 3 950 24 17923440019858957828805848768248964220992889068901545600761971226340034101512398706296046963058219789222785305244330698405101394231480582914625626467104222942561183514852194555421869781028164143036760607380810556432454232867633838316997281023793752221208815231036445877729600207134392330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101110291.2 (lucasChecks_of_half (101110291) (runP 101110291 920) 3 950 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101110291 920) (runQ 101110291 920 3) 3 950 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain323 : intervalExcluded (runQ 116063459 497 3) 17923440019858957828805848768248964220992889068901545600761971226340034101512398706296046963058219789222785305244330698405101394231480582914625626467104222942561183514852194555421869781028164143036760607380810556432454232867633838316997281023793752221208815231036445877729600207134392330 :=
  intervalExcluded_join _ 7208116319200367450407115533588980011400784121272241099449580028658628209152193060371635799711480110024882516743560588651098146444954442114294176237768388665061338446562753736262843608661830460545436394411515307479615712118070190680809270944500958312921705785003119324582869277805117435 _ _ midreplayChain322 rw323 (by decide +kernel)
private theorem smallPrime401 : IsPrimeNat 401 :=
  primeNatOfCompact 401 3 9 [2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime392981 : IsPrimeNat 392981 :=
  primeNatOfCompact 392981 2 19 [2,2,5,7,7,401]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime401 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125753921 : IsPrimeNat 125753921 :=
  primeNatOfCompact 125753921 3 27 [2,2,2,2,2,2,5,392981]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime392981 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw324 : intervalExcluded (runQ 125753921 923 1) 44583846767992821105538747392989454554701386697273149421676938293085078106221574763978382623875808838777030019143282820640085918201451223928922937731822640104660100511296623620619427039641356633391105431918467480814052675135749122918505872662970748192574539718560476955382984780640419835 :=
  replay_one_prime 125753921 923 1 3 2 951 6 44583846767992821105538747392989454554701386697273149421676938293085078106221574763978382623875808838777030019143282820640085918201451223928922937731822640104660100511296623620619427039641356633391105431918467480814052675135749122918505872662970748192574539718560476955382984780640419835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125753921.2 (lucasChecks_of_half (125753921) (runP 125753921 923) 3 951 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125753921 923) (runQ 125753921 923 1) 2 951 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain324 : intervalExcluded (runQ 116063459 497 3) 44583846767992821105538747392989454554701386697273149421676938293085078106221574763978382623875808838777030019143282820640085918201451223928922937731822640104660100511296623620619427039641356633391105431918467480814052675135749122918505872662970748192574539718560476955382984780640419835 :=
  intervalExcluded_join _ 17923440019858957828805848768248964220992889068901545600761971226340034101512398706296046963058219789222785305244330698405101394231480582914625626467104222942561183514852194555421869781028164143036760607380810556432454232867633838316997281023793752221208815231036445877729600207134392330 _ _ midreplayChain323 rw324 (by decide +kernel)
private theorem smallPrime829 : IsPrimeNat 829 :=
  primeNatOfCompact 829 2 10 [2,2,3,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77075447 : IsPrimeNat 77075447 :=
  primeNatOfCompact 77075447 5 27 [2,7,29,229,829]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime229 (PrimeFactors.cons smallPrime829 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw325 : intervalExcluded (runQ 77075447 923 3) 109302990834696978697004068163719423940341242519576997452780546175763359428512494842289755373027639869306040073546083082316151343345621458054380082645165270378704264178708696173378188532642072677957598697514774068594076961389813024718387419748877675627056582343139915545674082262995435530 :=
  replay_one_prime 77075447 923 3 3 3 953 24 109302990834696978697004068163719423940341242519576997452780546175763359428512494842289755373027639869306040073546083082316151343345621458054380082645165270378704264178708696173378188532642072677957598697514774068594076961389813024718387419748877675627056582343139915545674082262995435530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77075447.2 (lucasChecks_of_half (77075447) (runP 77075447 923) 3 953 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77075447 923) (runQ 77075447 923 3) 3 953 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain325 : intervalExcluded (runQ 116063459 497 3) 109302990834696978697004068163719423940341242519576997452780546175763359428512494842289755373027639869306040073546083082316151343345621458054380082645165270378704264178708696173378188532642072677957598697514774068594076961389813024718387419748877675627056582343139915545674082262995435530 :=
  intervalExcluded_join _ 44583846767992821105538747392989454554701386697273149421676938293085078106221574763978382623875808838777030019143282820640085918201451223928922937731822640104660100511296623620619427039641356633391105431918467480814052675135749122918505872662970748192574539718560476955382984780640419835 _ _ midreplayChain324 rw325 (by decide +kernel)
private theorem smallPrime6529 : IsPrimeNat 6529 :=
  primeNatOfCompact 6529 7 13 [2,2,2,2,2,2,2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1984817 : IsPrimeNat 1984817 :=
  primeNatOfCompact 1984817 3 21 [2,2,2,2,19,6529]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime6529 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95271217 : IsPrimeNat 95271217 :=
  primeNatOfCompact 95271217 5 27 [2,2,2,2,3,1984817]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1984817 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw326 : intervalExcluded (runQ 95271217 926 1) 270213910236846942624585799104311513505338362037193164057350265333905132117178895720998363097930063901841720963551592268686315039774526586401898977093586611962515277566799787042973179844425799812266272093364502991335209281453002751119220930550436134119881749831218010459636747940071997435 :=
  replay_one_prime 95271217 926 1 3 2 954 6 270213910236846942624585799104311513505338362037193164057350265333905132117178895720998363097930063901841720963551592268686315039774526586401898977093586611962515277566799787042973179844425799812266272093364502991335209281453002751119220930550436134119881749831218010459636747940071997435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95271217.2 (lucasChecks_of_half (95271217) (runP 95271217 926) 3 954 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95271217 926) (runQ 95271217 926 1) 2 954 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain326 : intervalExcluded (runQ 116063459 497 3) 270213910236846942624585799104311513505338362037193164057350265333905132117178895720998363097930063901841720963551592268686315039774526586401898977093586611962515277566799787042973179844425799812266272093364502991335209281453002751119220930550436134119881749831218010459636747940071997435 :=
  intervalExcluded_join _ 109302990834696978697004068163719423940341242519576997452780546175763359428512494842289755373027639869306040073546083082316151343345621458054380082645165270378704264178708696173378188532642072677957598697514774068594076961389813024718387419748877675627056582343139915545674082262995435530 _ _ midreplayChain325 rw326 (by decide +kernel)
private theorem smallPrime907 : IsPrimeNat 907 :=
  primeNatOfCompact 907 2 10 [2,3,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime151 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime395453 : IsPrimeNat 395453 :=
  primeNatOfCompact 395453 2 19 [2,2,109,907]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime907 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117054089 : IsPrimeNat 117054089 :=
  primeNatOfCompact 117054089 3 27 [2,2,2,37,395453]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime395453 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw327 : intervalExcluded (runQ 117054089 927 1) 663991583059170811292484270805361921336190732296740366731342983947996508796586840884953984851887037734426507212156927469720888182793045983186172013184667276914678815620963164933837875045144510437422028634627493896472799671800683166391254063970098549955220473655104625665593225308494888955 :=
  replay_one_prime 117054089 927 1 3 2 955 6 663991583059170811292484270805361921336190732296740366731342983947996508796586840884953984851887037734426507212156927469720888182793045983186172013184667276914678815620963164933837875045144510437422028634627493896472799671800683166391254063970098549955220473655104625665593225308494888955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117054089.2 (lucasChecks_of_half (117054089) (runP 117054089 927) 3 955 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117054089 927) (runQ 117054089 927 1) 2 955 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain327 : intervalExcluded (runQ 116063459 497 3) 663991583059170811292484270805361921336190732296740366731342983947996508796586840884953984851887037734426507212156927469720888182793045983186172013184667276914678815620963164933837875045144510437422028634627493896472799671800683166391254063970098549955220473655104625665593225308494888955 :=
  intervalExcluded_join _ 270213910236846942624585799104311513505338362037193164057350265333905132117178895720998363097930063901841720963551592268686315039774526586401898977093586611962515277566799787042973179844425799812266272093364502991335209281453002751119220930550436134119881749831218010459636747940071997435 _ _ midreplayChain326 rw327 (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime522497 : IsPrimeNat 522497 :=
  primeNatOfCompact 522497 5 19 [2,2,2,2,2,2,2,2,13,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime157 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73149581 : IsPrimeNat 73149581 :=
  primeNatOfCompact 73149581 3 27 [2,2,5,7,522497]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime522497 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw328 : intervalExcluded (runQ 73149581 927 3) 1659769650193255292550277089713722246784469432882083273218557237862426844667789149710030315854950914857984611810109678463516918491216918475485346872705485305369203398345177342120671522426958601094150520954223248693415320976583995767470319361298344920114049032853262969005721467714126479370 :=
  replay_one_prime 73149581 927 3 3 3 957 24 1659769650193255292550277089713722246784469432882083273218557237862426844667789149710030315854950914857984611810109678463516918491216918475485346872705485305369203398345177342120671522426958601094150520954223248693415320976583995767470319361298344920114049032853262969005721467714126479370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73149581.2 (lucasChecks_of_half (73149581) (runP 73149581 927) 3 957 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73149581 927) (runQ 73149581 927 3) 3 957 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain328 : intervalExcluded (runQ 116063459 497 3) 1659769650193255292550277089713722246784469432882083273218557237862426844667789149710030315854950914857984611810109678463516918491216918475485346872705485305369203398345177342120671522426958601094150520954223248693415320976583995767470319361298344920114049032853262969005721467714126479370 :=
  intervalExcluded_join _ 663991583059170811292484270805361921336190732296740366731342983947996508796586840884953984851887037734426507212156927469720888182793045983186172013184667276914678815620963164933837875045144510437422028634627493896472799671800683166391254063970098549955220473655104625665593225308494888955 _ _ midreplayChain327 rw328 (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1759 : IsPrimeNat 1759 :=
  primeNatOfCompact 1759 6 11 [2,3,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime293 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime577 : IsPrimeNat 577 :=
  primeNatOfCompact 577 5 10 [2,2,2,2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91344871 : IsPrimeNat 91344871 :=
  primeNatOfCompact 91344871 12 27 [2,3,3,5,577,1759]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime577 (PrimeFactors.cons smallPrime1759 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw329 : intervalExcluded (runQ 91344871 928 3) 4145244374991513068764462827863781900879446599975933007829719918659812853148570672891821666288416499037351633928827154187019365863427817888956210767018227382911338666303552382292814681999727116394163301937336307014552579433904320355413172315685573352534257556271062381967837265678324203530 :=
  replay_one_prime 91344871 928 3 3 3 958 24 4145244374991513068764462827863781900879446599975933007829719918659812853148570672891821666288416499037351633928827154187019365863427817888956210767018227382911338666303552382292814681999727116394163301937336307014552579433904320355413172315685573352534257556271062381967837265678324203530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91344871.2 (lucasChecks_of_half (91344871) (runP 91344871 928) 3 958 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91344871 928) (runQ 91344871 928 3) 3 958 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain329 : intervalExcluded (runQ 116063459 497 3) 4145244374991513068764462827863781900879446599975933007829719918659812853148570672891821666288416499037351633928827154187019365863427817888956210767018227382911338666303552382292814681999727116394163301937336307014552579433904320355413172315685573352534257556271062381967837265678324203530 :=
  intervalExcluded_join _ 1659769650193255292550277089713722246784469432882083273218557237862426844667789149710030315854950914857984611810109678463516918491216918475485346872705485305369203398345177342120671522426958601094150520954223248693415320976583995767470319361298344920114049032853262969005721467714126479370 _ _ midreplayChain328 rw329 (by decide +kernel)
private theorem smallPrime1723 : IsPrimeNat 1723 :=
  primeNatOfCompact 1723 3 11 [2,3,7,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17231 : IsPrimeNat 17231 :=
  primeNatOfCompact 17231 13 15 [2,5,1723]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1723 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112518431 : IsPrimeNat 112518431 :=
  primeNatOfCompact 112518431 7 27 [2,5,653,17231]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime653 (PrimeFactors.cons smallPrime17231 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw330 : intervalExcluded (runQ 112518431 931 1) 10212207605736740025904080940659619984862704586392740536074779730479881349658057582814956443971073492373661926676933991385646592320829011858127974436795635597896241789910859555144583664525033651091929010261962964173691819104014769050633450578600683621580997886165149872993826694384519741435 :=
  replay_one_prime 112518431 931 1 3 2 959 6 10212207605736740025904080940659619984862704586392740536074779730479881349658057582814956443971073492373661926676933991385646592320829011858127974436795635597896241789910859555144583664525033651091929010261962964173691819104014769050633450578600683621580997886165149872993826694384519741435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112518431.2 (lucasChecks_of_half (112518431) (runP 112518431 931) 3 959 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112518431 931) (runQ 112518431 931 1) 2 959 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain330 : intervalExcluded (runQ 116063459 497 3) 10212207605736740025904080940659619984862704586392740536074779730479881349658057582814956443971073492373661926676933991385646592320829011858127974436795635597896241789910859555144583664525033651091929010261962964173691819104014769050633450578600683621580997886165149872993826694384519741435 :=
  intervalExcluded_join _ 4145244374991513068764462827863781900879446599975933007829719918659812853148570672891821666288416499037351633928827154187019365863427817888956210767018227382911338666303552382292814681999727116394163301937336307014552579433904320355413172315685573352534257556271062381967837265678324203530 _ _ midreplayChain329 rw330 (by decide +kernel)
private theorem smallPrime1321 : IsPrimeNat 1321 :=
  primeNatOfCompact 1321 13 11 [2,2,2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4216633 : IsPrimeNat 4216633 :=
  primeNatOfCompact 4216633 5 23 [2,2,2,3,7,19,1321]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime1321 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67466129 : IsPrimeNat 67466129 :=
  primeNatOfCompact 67466129 3 27 [2,2,2,2,4216633]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4216633 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw331 : intervalExcluded (runQ 67466129 933 1) 24492986956187330505065719104063342902096644945732109530405742786908960969806790810000613484499573816665182320132941419608274550004255196234046015869579862800776522637906920307065678694440331967796780723512787594208976151610792540350131398773272917774751792880465790236116432443569696931835 :=
  replay_one_prime 67466129 933 1 3 2 961 6 24492986956187330505065719104063342902096644945732109530405742786908960969806790810000613484499573816665182320132941419608274550004255196234046015869579862800776522637906920307065678694440331967796780723512787594208976151610792540350131398773272917774751792880465790236116432443569696931835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67466129.2 (lucasChecks_of_half (67466129) (runP 67466129 933) 3 961 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67466129 933) (runQ 67466129 933 1) 2 961 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain331 : intervalExcluded (runQ 116063459 497 3) 24492986956187330505065719104063342902096644945732109530405742786908960969806790810000613484499573816665182320132941419608274550004255196234046015869579862800776522637906920307065678694440331967796780723512787594208976151610792540350131398773272917774751792880465790236116432443569696931835 :=
  intervalExcluded_join _ 10212207605736740025904080940659619984862704586392740536074779730479881349658057582814956443971073492373661926676933991385646592320829011858127974436795635597896241789910859555144583664525033651091929010261962964173691819104014769050633450578600683621580997886165149872993826694384519741435 _ _ midreplayChain330 rw331 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime45667 : IsPrimeNat 45667 :=
  primeNatOfCompact 45667 2 16 [2,3,3,43,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79460581 : IsPrimeNat 79460581 :=
  primeNatOfCompact 79460581 11 27 [2,2,3,5,29,45667]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime45667 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw332 : intervalExcluded (runQ 79460581 932 3) 57694935304916244024362076063135997851687193303726878820679855148776810146234151228925832037429348576516161750696902217141827957873547787661755675999494090554683810003912823026207335364373736278659339895428903684853105487114509300709616357946576520432853190467574484458295774035391828459530 :=
  replay_one_prime 79460581 932 3 3 3 962 24 57694935304916244024362076063135997851687193303726878820679855148776810146234151228925832037429348576516161750696902217141827957873547787661755675999494090554683810003912823026207335364373736278659339895428903684853105487114509300709616357946576520432853190467574484458295774035391828459530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79460581.2 (lucasChecks_of_half (79460581) (runP 79460581 932) 3 962 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79460581 932) (runQ 79460581 932 3) 3 962 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain332 : intervalExcluded (runQ 116063459 497 3) 57694935304916244024362076063135997851687193303726878820679855148776810146234151228925832037429348576516161750696902217141827957873547787661755675999494090554683810003912823026207335364373736278659339895428903684853105487114509300709616357946576520432853190467574484458295774035391828459530 :=
  intervalExcluded_join _ 24492986956187330505065719104063342902096644945732109530405742786908960969806790810000613484499573816665182320132941419608274550004255196234046015869579862800776522637906920307065678694440331967796780723512787594208976151610792540350131398773272917774751792880465790236116432443569696931835 _ _ midreplayChain331 rw332 (by decide +kernel)
private theorem smallPrime1567 : IsPrimeNat 1567 :=
  primeNatOfCompact 1567 3 11 [2,3,3,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime757 : IsPrimeNat 757 :=
  primeNatOfCompact 757 2 10 [2,2,3,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97269959 : IsPrimeNat 97269959 :=
  primeNatOfCompact 97269959 13 27 [2,41,757,1567]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime757 (PrimeFactors.cons smallPrime1567 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw333 : intervalExcluded (runQ 97269959 935 1) 141252025117129600516857387182107815759809291439200225583185651825210269305103115076327350194472884647909519220043354580767404724800935459820000069531031347706767496629414026945849878353944665682774370013615524629516879363222963295099567772936188884218359593665698490996550029008618190274555 :=
  replay_one_prime 97269959 935 1 3 2 963 6 141252025117129600516857387182107815759809291439200225583185651825210269305103115076327350194472884647909519220043354580767404724800935459820000069531031347706767496629414026945849878353944665682774370013615524629516879363222963295099567772936188884218359593665698490996550029008618190274555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97269959.2 (lucasChecks_of_half (97269959) (runP 97269959 935) 3 963 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97269959 935) (runQ 97269959 935 1) 2 963 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain333 : intervalExcluded (runQ 116063459 497 3) 141252025117129600516857387182107815759809291439200225583185651825210269305103115076327350194472884647909519220043354580767404724800935459820000069531031347706767496629414026945849878353944665682774370013615524629516879363222963295099567772936188884218359593665698490996550029008618190274555 :=
  intervalExcluded_join _ 57694935304916244024362076063135997851687193303726878820679855148776810146234151228925832037429348576516161750696902217141827957873547787661755675999494090554683810003912823026207335364373736278659339895428903684853105487114509300709616357946576520432853190467574484458295774035391828459530 _ _ midreplayChain332 rw333 (by decide +kernel)
private theorem smallPrime3121 : IsPrimeNat 3121 :=
  primeNatOfCompact 3121 7 12 [2,2,2,2,3,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1571 : IsPrimeNat 1571 :=
  primeNatOfCompact 1571 2 11 [2,5,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime157 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9806183 : IsPrimeNat 9806183 :=
  primeNatOfCompact 9806183 5 24 [2,1571,3121]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1571 (PrimeFactors.cons smallPrime3121 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117674197 : IsPrimeNat 117674197 :=
  primeNatOfCompact 117674197 2 27 [2,2,3,9806183]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime9806183 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw334 : intervalExcluded (runQ 117674197 936 1) 341764688731534402841723784425006902428313005524076778272729163594141183849615009476983837183942691683798908620382333161630632429174891809775395766785679028058840995945449143273294623632937283681880255003152328408242081751327427571164405913388826640519534666234563877468700370973032930344955 :=
  replay_one_prime 117674197 936 1 3 2 964 6 341764688731534402841723784425006902428313005524076778272729163594141183849615009476983837183942691683798908620382333161630632429174891809775395766785679028058840995945449143273294623632937283681880255003152328408242081751327427571164405913388826640519534666234563877468700370973032930344955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117674197.2 (lucasChecks_of_half (117674197) (runP 117674197 936) 3 964 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117674197 936) (runQ 117674197 936 1) 2 964 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain334 : intervalExcluded (runQ 116063459 497 3) 341764688731534402841723784425006902428313005524076778272729163594141183849615009476983837183942691683798908620382333161630632429174891809775395766785679028058840995945449143273294623632937283681880255003152328408242081751327427571164405913388826640519534666234563877468700370973032930344955 :=
  intervalExcluded_join _ 141252025117129600516857387182107815759809291439200225583185651825210269305103115076327350194472884647909519220043354580767404724800935459820000069531031347706767496629414026945849878353944665682774370013615524629516879363222963295099567772936188884218359593665698490996550029008618190274555 _ _ midreplayChain333 rw334 (by decide +kernel)
private theorem smallPrime8761 : IsPrimeNat 8761 :=
  primeNatOfCompact 8761 23 14 [2,2,2,3,5,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72541081 : IsPrimeNat 72541081 :=
  primeNatOfCompact 72541081 11 27 [2,2,2,3,3,5,23,8761]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime8761 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw335 : intervalExcluded (runQ 72541081 936 3) 842732921923878498897362018135580364643961850942581780197780702844986373455204091047611811410149625131242085907507933310030024649363108547548570095633014670647556063730759866874423470417101474284536781176737609193998236331509949660806962929350360736258449124768770276295357038229369200312330 :=
  replay_one_prime 72541081 936 3 3 3 966 24 842732921923878498897362018135580364643961850942581780197780702844986373455204091047611811410149625131242085907507933310030024649363108547548570095633014670647556063730759866874423470417101474284536781176737609193998236331509949660806962929350360736258449124768770276295357038229369200312330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72541081.2 (lucasChecks_of_half (72541081) (runP 72541081 936) 3 966 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72541081 936) (runQ 72541081 936 3) 3 966 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain335 : intervalExcluded (runQ 116063459 497 3) 842732921923878498897362018135580364643961850942581780197780702844986373455204091047611811410149625131242085907507933310030024649363108547548570095633014670647556063730759866874423470417101474284536781176737609193998236331509949660806962929350360736258449124768770276295357038229369200312330 :=
  intervalExcluded_join _ 341764688731534402841723784425006902428313005524076778272729163594141183849615009476983837183942691683798908620382333161630632429174891809775395766785679028058840995945449143273294623632937283681880255003152328408242081751327427571164405913388826640519534666234563877468700370973032930344955 _ _ midreplayChain334 rw335 (by decide +kernel)
#print axioms midreplayChain335
end Erdos287
