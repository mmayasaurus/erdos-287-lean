import BlockPeeling
open scoped BigOperators
namespace BlockPeeling28
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def switchStart : Fin 28→ℕ := ![50,73,79,86,92,102,106,116,119,132,153,163,183,204,244,265,272,296,300,309,325,341,350,377,395,427,437,440]
def a (i : Fin 28) : ℚ := (1:ℚ)/((![50,73,79,86,92,102,106,116,119,132,153,163,183,204,244,265,272,296,300,309,325,341,350,377,395,427,437,440] : Fin 28→ℕ) i*((![50,73,79,86,92,102,106,116,119,132,153,163,183,204,244,265,272,296,300,309,325,341,350,377,395,427,437,440] : Fin 28→ℕ) i+1):ℕ)
def S0 : Finset (Fin 28) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27}
def G0 : Finset (Fin 28) := {1,17}
def W0 : Fin 28→ℤ := ![433036039220823189966150071736,204413532027600728325376283400,174721819622325812407228272615,147586460841098521038984587400,129060530623316869379813310300,105105834762335725719939337800,97358658086148751050404045400,81361766873938928265081246900,77327864146575569636812512810,62898262702956204967742235300,46865372210045799779886371400,41307866976399039892775799900,32794069256744450416182070650,26404636537855072558911589740,18471761458900955744625003060,15665227692057017086305613320,14870743105110686468617790925,12560764173413176067131707650,12228592469691020314658722956,11527736715869079595090120920,10422292590968373142177278744,9468555675713837306971949400,8988538054644681598808975848,7748739702279897930007737800,7059467459487911612413263540,6042164963191901411793225300,5769108074005512546177667800,5690795196934132830414773670]
def I0 : Fin 2→Fin 28 := ![1,17]
theorem decode0 : blockDecodes G0 W0 37 := by
  apply block_decode_of_local G0 I0 W0 37
  · decide +kernel
  · intro x
    simp (disch := decide) [G0,I0,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 2→Bool => (∑ k,if x k then W0 (I0 k) else 0)%37))
def S1 : Finset (Fin 28) := {0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27}
def G1 : Finset (Fin 28) := {2,24}
def W1 : Fin 28→ℤ := ![11703676735697924053139191128,0,4722211341143940875871034395,3988823265975635703756340200,3488122449278834307562521900,2840698236819884478917279400,2631315083409425704064974200,2198966672268619682840033700,2089942274231772152346284130,1699953046025843377506546900,1266631681352589183240172200,1116428837199974051156102700,886326196128228389626542450,713638825347434393484097020,499236796186512317422297380,423384532217757218548800360,401911975813802336989670025,0,330502499180838386882668188,311560451780245394461895160,281683583539685760599385912,255906910154428035323566200,242933460936342745913756104,209425397358916160270479400,190796417823997611146304420,163301755761943281399816900,155921839837986825572369400,153805275592814400822020910]
def I1 : Fin 2→Fin 28 := ![2,24]
theorem decode1 : blockDecodes G1 W1 79 := by
  apply block_decode_of_local G1 I1 W1 79
  · decide +kernel
  · intro x
    simp (disch := decide) [G1,I1,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 2→Bool => (∑ k,if x k then W1 (I1 k) else 0)%79))
def S2 : Finset (Fin 28) := {0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,25,26,27}
def G2 : Finset (Fin 28) := {16}
def W2 : Fin 28→ℤ := ![148147806780986380419483432,0,0,50491433746527034224763800,44153448725048535538766100,35958205529365626315408600,33307785865942097519809800,27835021167957211175190300,26454965496604710789193470,21518392987668903512741100,16033312422184673205571800,14132010597468025964001300,11219318938332004931981550,9033402852499169537773380,6319453116284966043320220,5359297876174142006946840,5087493364731675151767975,0,4183575938997954264337572,3943803187091713853948040,3565614981515009627840328,3239327976638329561057800,3075107100460034758401976,2650954396948305826208600,0,2067110832429661789871100,1973694175164390197118600,1946902222693853174962290]
def I2 : Fin 1→Fin 28 := ![16]
theorem decode2 : blockDecodes G2 W2 2 := by
  apply block_decode_of_local G2 I2 W2 2
  · decide +kernel
  · intro x
    simp (disch := decide) [G2,I2,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 1→Bool => (∑ k,if x k then W2 (I2 k) else 0)%2))
def S3 : Finset (Fin 28) := {0,3,4,5,6,7,8,9,10,11,12,13,14,15,18,19,20,21,22,23,25,26,27}
def G3 : Finset (Fin 28) := {3,7,23}
def W3 : Fin 28→ℤ := ![74073903390493190209741716,0,0,25245716873263517112381900,22076724362524267769383050,17979102764682813157704300,16653892932971048759904900,13917510583978605587595150,13227482748302355394596735,10759196493834451756370550,8016656211092336602785900,7066005298734012982000650,5609659469166002465990775,4516701426249584768886690,3159726558142483021660110,2679648938087071003473420,0,0,2091787969498977132168786,1971901593545856926974020,1782807490757504813920164,1619663988319164780528900,1537553550230017379200988,1325477198474152913104300,0,1033555416214830894935550,986847087582195098559300,973451111346926587481145]
def I3 : Fin 3→Fin 28 := ![3,7,23]
theorem decode3 : blockDecodes G3 W3 29 := by
  apply block_decode_of_local G3 I3 W3 29
  · decide +kernel
  · intro x
    simp (disch := decide) [G3,I3,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 3→Bool => (∑ k,if x k then W3 (I3 k) else 0)%29))
def S4 : Finset (Fin 28) := {0,4,5,6,8,9,10,11,12,13,14,15,18,19,20,21,22,25,26,27}
def G4 : Finset (Fin 28) := {22}
def W4 : Fin 28→ℤ := ![2554272530706661731370404,0,0,0,761266357328423026530450,619969060851131488196700,574272170102449957238100,0,456120094769046737744715,371006775649463853667950,276436421072149538027100,243655355128759068344850,193436533419517326413475,155748325043089129961610,108956088211809759367590,92401687520243827705980,0,0,72130619637895763178234,67996606673995066447380,61476120370948441859316,55850482355833268294100,53019087938966116524172,0,0,35639841938442444652950,34029209916627417191700,33567279701618158189005]
def I4 : Fin 1→Fin 28 := ![22]
theorem decode4 : blockDecodes G4 W4 3 := by
  apply block_decode_of_local G4 I4 W4 3
  · decide +kernel
  · intro x
    simp (disch := decide) [G4,I4,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 1→Bool => (∑ k,if x k then W4 (I4 k) else 0)%3))
def S5 : Finset (Fin 28) := {0,4,5,6,8,9,10,11,12,13,14,15,18,19,20,21,25,26,27}
def G5 : Finset (Fin 28) := {0,18,20}
def W5 : Fin 28→ℤ := ![851424176902220577123468,0,0,0,253755452442807675510150,206656353617043829398900,191424056700816652412700,0,152040031589682245914905,123668925216487951222650,92145473690716512675700,81218451709586356114950,64478844473172442137825,51916108347696376653870,36318696070603253122530,30800562506747942568660,0,0,24043539879298587726078,22665535557998355482460,20492040123649480619772,18616827451944422764700,0,0,0,11879947312814148217650,11343069972209139063900,11189093233872719396335]
def I5 : Fin 3→Fin 28 := ![0,18,20]
theorem decode5 : blockDecodes G5 W5 2795 := by
  apply block_decode_of_local G5 I5 W5 2795
  · decide +kernel
  · intro x
    simp (disch := decide) [G5,I5,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 3→Bool => (∑ k,if x k then W5 (I5 k) else 0)%2795))
def S6 : Finset (Fin 28) := {4,5,6,8,9,10,11,12,13,14,15,19,21,25,26,27}
def G6 : Finset (Fin 28) := {4,12,26}
def W6 : Fin 28→ℤ := ![0,0,0,0,90789070641433873170,73937872492681155420,68488034597787711060,0,54397149048186850059,44246484871730930670,32967969120113242460,29058480039207998610,23069354015446312035,18574636260356485386,12994166751557514534,11019879251072609148,0,0,0,8109315047584384788,0,6660761163486376660,0,0,0,4250428376677691670,4058343460539942420,4003253393156608013]
def I6 : Fin 3→Fin 28 := ![4,12,26]
theorem decode6 : blockDecodes G6 W6 1679 := by
  apply block_decode_of_local G6 I6 W6 1679
  · decide +kernel
  · intro x
    simp (disch := decide) [G6,I6,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 3→Bool => (∑ k,if x k then W6 (I6 k) else 0)%1679))
def S7 : Finset (Fin 28) := {5,6,8,9,10,11,13,14,15,19,21,25,27}
def G7 : Finset (Fin 28) := {5,19}
def W7 : Fin 28→ℤ := ![0,0,0,0,0,44036850799690980,40790967598444140,0,32398540231201221,26352879613895730,19635478928000740,17307016104352590,0,11062916176507734,7739229750778746,6563358696291012,0,0,0,4829848152224172,0,3967100156930540,0,0,0,2531523750254730,0,2384308155542947]
def I7 : Fin 2→Fin 28 := ![5,19]
theorem decode7 : blockDecodes G7 W7 103 := by
  apply block_decode_of_local G7 I7 W7 103
  · decide +kernel
  · intro x
    simp (disch := decide) [G7,I7,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 2→Bool => (∑ k,if x k then W7 (I7 k) else 0)%103))
def S8 : Finset (Fin 28) := {6,8,9,10,11,13,14,15,21,25,27}
def G8 : Finset (Fin 28) := {6,15}
def W8 : Fin 28→ℤ := ![0,0,0,0,0,0,396028811635380,0,314548934283507,255853200134910,190635717747580,168029282566530,0,107406953169978,75138152920182,63721929090204,0,0,0,0,0,38515535504180,0,0,0,24577900487910,0,23148622869349]
def I8 : Fin 2→Fin 28 := ![6,15]
theorem decode8 : blockDecodes G8 W8 53 := by
  apply block_decode_of_local G8 I8 W8 53
  · decide +kernel
  · intro x
    simp (disch := decide) [G8,I8,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 2→Bool => (∑ k,if x k then W8 (I8 k) else 0)%53))
def S9 : Finset (Fin 28) := {8,9,10,11,13,14,21,25,27}
def G9 : Finset (Fin 28) := {9,10,21,27}
def W9 : Fin 28→ℤ := ![0,0,0,0,0,0,0,0,5934885552519,4827418870470,3596900334860,3170363822010,0,2026546286226,1417700998494,0,0,0,0,0,0,726708217060,0,0,0,463733971470,0,436766469233]
def I9 : Fin 4→Fin 28 := ![9,10,21,27]
theorem decode9 : blockDecodes G9 W9 19437 := by
  apply block_decode_of_local G9 I9 W9 19437
  · decide +kernel
  · intro x
    simp (disch := decide) [G9,I9,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 4→Bool => (∑ k,if x k then W9 (I9 k) else 0)%19437))
def S10 : Finset (Fin 28) := {8,11,13,14,25}
def G10 : Finset (Fin 28) := {8}
def W10 : Fin 28→ℤ := ![0,0,0,0,0,0,0,0,305339587,0,0,163109730,0,104262298,72938262,0,0,0,0,0,0,0,0,0,0,23858310,0,0]
def I10 : Fin 1→Fin 28 := ![8]
theorem decode10 : blockDecodes G10 W10 2 := by
  apply block_decode_of_local G10 I10 W10 2
  · decide +kernel
  · intro x
    simp (disch := decide) [G10,I10,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 1→Bool => (∑ k,if x k then W10 (I10 k) else 0)%2))
def S11 : Finset (Fin 28) := {11,13,14,25}
def G11 : Finset (Fin 28) := {11,13}
def W11 : Fin 28→ℤ := ![0,0,0,0,0,0,0,0,0,0,0,81554865,0,52131149,36469131,0,0,0,0,0,0,0,0,0,0,11929155,0,0]
def I11 : Fin 2→Fin 28 := ![11,13]
theorem decode11 : blockDecodes G11 W11 340833 := by
  apply block_decode_of_local G11 I11 W11 340833
  · decide +kernel
  · intro x
    simp (disch := decide) [G11,I11,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 2→Bool => (∑ k,if x k then W11 (I11 k) else 0)%340833))
def S12 : Finset (Fin 28) := {14,25}
def G12 : Finset (Fin 28) := {14}
def W12 : Fin 28→ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,107,0,0,0,0,0,0,0,0,0,0,35,0,0]
def I12 : Fin 1→Fin 28 := ![14]
theorem decode12 : blockDecodes G12 W12 35 := by
  apply block_decode_of_local G12 I12 W12 35
  · decide +kernel
  · intro x
    simp (disch := decide) [G12,I12,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 1→Bool => (∑ k,if x k then W12 (I12 k) else 0)%35))
def S13 : Finset (Fin 28) := {25}
def G13 : Finset (Fin 28) := {25}
def W13 : Fin 28→ℤ := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
def I13 : Fin 1→Fin 28 := ![25]
theorem decode13 : blockDecodes G13 W13 2 := by
  apply block_decode_of_local G13 I13 W13 2
  · decide +kernel
  · intro x
    simp (disch := decide) [G13,I13,Fin.sum_univ_succ]
    <;> first | rfl | ac_rfl
  · exact (by decide +kernel : Function.Injective (fun x : Fin 1→Bool => (∑ k,if x k then W13 (I13 k) else 0)%2))
theorem complete : BlockCert a S0 := by
  apply BlockCert.step S0 G0 W0 37 1104241900013099134413682682926800
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode0
  have hh0 : S0\G0=S1 := by decide +kernel
  rw [hh0]
  apply BlockCert.step S1 G1 W1 79 29844375676029706335504937376400
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode1
  have hh1 : S1\G1=S2 := by decide +kernel
  rw [hh1]
  apply BlockCert.step S2 G2 W2 2 377776907291515270069682751600
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode2
  have hh2 : S2\G2=S3 := by decide +kernel
  rw [hh2]
  apply BlockCert.step S3 G3 W3 29 188888453645757635034841375800
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode3
  have hh3 : S3\G3=S4 := by decide +kernel
  rw [hh3]
  apply BlockCert.step S4 G4 W4 3 6513394953301987414994530200
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode4
  have hh4 : S4\G4=S5 := by decide +kernel
  rw [hh4]
  apply BlockCert.step S5 G5 W5 2795 2171131651100662471664843400
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode5
  have hh5 : S5\G5=S6 := by decide +kernel
  rw [hh5]
  apply BlockCert.step S6 G6 W6 1679 776791288408108218842520
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode6
  have hh6 : S6\G6=S7 := by decide +kernel
  rw [hh6]
  apply BlockCert.step S7 G7 W7 103 462651154501553435880
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode7
  have hh7 : S7\G7=S8 := by decide +kernel
  rw [hh7]
  apply BlockCert.step S8 G8 W8 53 4491758781568479960
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode8
  have hh8 : S8\G8=S9 := by decide +kernel
  rw [hh8]
  apply BlockCert.step S9 G9 W9 19437 84750165689971320
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode9
  have hh9 : S9\G9=S10 := by decide +kernel
  rw [hh9]
  apply BlockCert.step S10 G10 W10 2 4360249302360
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode10
  have hh10 : S10\G10=S11 := by decide +kernel
  rw [hh10]
  apply BlockCert.step S11 G11 W11 340833 2180124651180
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode11
  have hh11 : S11\G11=S12 := by decide +kernel
  rw [hh11]
  apply BlockCert.step S12 G12 W12 35 6396460
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode12
  have hh12 : S12\G12=S13 := by decide +kernel
  rw [hh12]
  apply BlockCert.step S13 G13 W13 2 182756
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact decode13
  have hh13 : S13\G13=∅ := by decide +kernel
  rw [hh13]
  exact BlockCert.empty
theorem exact_injective : Function.Injective (fun x : Fin 28→Bool=>∑ i∈S0,if x i then a i else 0) := by
  intro x y he
  funext i
  have hS : S0=Finset.univ := by decide +kernel
  exact block_cert_injective a S0 complete x y he i (by rw [hS]; exact Finset.mem_univ i)
#print axioms exact_injective
theorem actual_switch_weights : ∀ i : Fin 28,
    (1:ℚ)/(switchStart i)-(1:ℚ)/(switchStart i+1)=a i := by decide +kernel
theorem separated : ∀ i j : Fin 28,i<j → switchStart i+3≤switchStart j := by decide +kernel
#print axioms actual_switch_weights
#print axioms separated
end BlockPeeling28
