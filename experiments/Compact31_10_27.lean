module
public import ConditionalRowCompact
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def Compact31_10_27Table (xs : List (Option Nat)) : CompactMass := fun r=>xs[r]?.getD none
def Compact31_10_27T0 := [some 0,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact31_10_27E0 : compactMass 31 []=Compact31_10_27Table Compact31_10_27T0 := by
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T0[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T0]; omega)
    simp [compactMass,Compact31_10_27Table,hn]; omega
def Compact31_10_27T1 := [some 0,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 2974571600,none,none,none,none,none,none,none,none,none,none,none,none]
theorem Compact31_10_27E1 : compactMass 31 [(2974571600,false)]=Compact31_10_27Table Compact31_10_27T1 := by
  rw [show compactMass 31 [(2974571600,false)]=compactStep 31 2974571600 false (compactMass 31 []) from rfl,Compact31_10_27E0]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T1[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T1]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T2 := [some 0,none,some 3088978200,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 2974571600,none,some 6063549800,none,none,none,none,none,none,none,none,none,none]
theorem Compact31_10_27E2 : compactMass 31 [(3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T2 := by
  rw [show compactMass 31 [(3088978200,false), (2974571600,false)]=compactStep 31 3088978200 false (compactMass 31 [(2974571600,false)]) from rfl,Compact31_10_27E1]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T2[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T2]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T3 := [some 0,some 9276087128,some 3088978200,none,none,none,none,none,none,none,none,none,some 3212537328,none,some 6301515528,none,none,none,some 2974571600,none,some 6063549800,none,none,none,none,none,none,none,none,none,some 6187108928]
theorem Compact31_10_27E3 : compactMass 31 [(3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T3 := by
  rw [show compactMass 31 [(3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 3212537328 false (compactMass 31 [(3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E2]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T3[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T3]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T4 := [some 0,some 9276087128,some 3088978200,none,none,none,none,none,none,some 6558930378,none,some 9647908578,some 3212537328,none,some 6301515528,some 6320964650,none,some 9409942850,some 2974571600,none,some 6063549800,none,none,none,none,none,none,some 9533501978,some 3346393050,some 12622480178,some 6435371250]
theorem Compact31_10_27E4 : compactMass 31 [(3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T4 := by
  rw [show compactMass 31 [(3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 3346393050 false (compactMass 31 [(3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E3]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T4[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T4]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T5 := [some 0,some 9276087128,some 3088978200,none,none,some 13025390378,some 6838281450,some 16114368578,some 9927259650,some 6558930378,some 12767975528,some 9647908578,some 3212537328,none,some 6301515528,some 6320964650,none,some 9409942850,some 10050818778,none,some 13139796978,some 6704425728,none,some 9793403928,some 9812853050,none,some 12901831250,some 9533501978,some 3346393050,some 12622480178,some 6435371250]
theorem Compact31_10_27E5 : compactMass 31 [(3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T5 := by
  rw [show compactMass 31 [(3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 3491888400 false (compactMass 31 [(3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E4]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T5[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T5]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T6 := [some 13444014528,some 13463463650,some 3088978200,some 16552441850,some 13184112578,some 13025390378,some 16273090778,some 16114368578,some 9927259650,some 12926697728,some 12767975528,some 9647908578,some 3212537328,some 16676000978,some 10488892050,some 19764979178,some 13577870250,some 10209540978,some 16418586128,some 13298519178,some 13139796978,some 6704425728,some 9952126128,some 9971575250,some 9812853050,some 13060553450,some 13701429378,some 9533501978,some 16790407578,some 12622480178,some 6435371250]
theorem Compact31_10_27E6 : compactMass 31 [(3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T6 := by
  rw [show compactMass 31 [(3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 3650610600 false (compactMass 31 [(3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E5]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T6[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T6]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T7 := [some 13444014528,some 17268463728,some 17287912850,some 16552441850,some 20376891050,some 17008561778,some 16849839578,some 20097539978,some 19938817778,some 13751708850,some 16751146928,some 16592424728,some 13472357778,some 16676000978,some 20500450178,some 19764979178,some 23589428378,some 17402319450,some 16418586128,some 20243035328,some 17122968378,some 16964246178,some 10528874928,some 13776575328,some 13796024450,some 13637302250,some 16885002650,some 17525878578,some 16790407578,some 20614856778,some 16446929378]
theorem Compact31_10_27E7 : compactMass 31 [(3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T7 := by
  rw [show compactMass 31 [(3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 3824449200 false (compactMass 31 [(3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E6]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T7[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T7]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T8 := [some 27605100038,some 21417991110,some 20434257788,some 24258706988,some 21138640038,some 20979917838,some 16849839578,some 20097539978,some 19938817778,some 17652973910,some 20900674310,some 21541550238,some 20806079238,some 24630528438,some 20500450178,some 19764979178,some 23589428378,some 21303584510,some 20568113510,some 24392562710,some 21024233438,some 20865511238,some 24113211638,some 23954489438,some 17767380510,some 20766818588,some 20608096388,some 17525878578,some 20691672638,some 24516121838,some 23780650838]
theorem Compact31_10_27E8 : compactMass 31 [(4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T8 := by
  rw [show compactMass 31 [(4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 4015671660 false (compactMass 31 [(3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E7]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T8[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T8]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T9 := [some 27605100038,some 24835119188,some 21752901378,some 24918695438,some 28743144638,some 28007673638,some 31832122838,some 25645013910,some 24661280588,some 28485729788,some 25365662838,some 25206940638,some 21076862378,some 24630528438,some 24165840578,some 21879996710,some 25127697110,some 25768573038,some 25033102038,some 28857551238,some 24727472978,some 23992001978,some 27816451178,some 25530607310,some 24795136310,some 28619585510,some 25251256238,some 25092534038,some 28340234438,some 28181512238,some 23780650838]
theorem Compact31_10_27E9 : compactMass 31 [(4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T9 := by
  rw [show compactMass 31 [(4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 4227022800 false (compactMass 31 [(4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E8]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T9[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T9]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T10 := [some 33205002038,some 32469531038,some 36293980238,some 30106871310,some 29123137988,some 32947587188,some 31832122838,some 29668798038,some 25538719778,some 29092385838,some 28627697978,some 26341854110,some 29589554510,some 30230430438,some 29494959438,some 33319408638,some 29189330378,some 28453859378,some 32278308578,some 29992464710,some 29256993710,some 33081442910,some 29713113638,some 29554391438,some 32802091838,some 32643369638,some 28242508238,some 32066957438,some 29296976588,some 28181512238,some 29380552838]
theorem Compact31_10_27E10 : compactMass 31 [(4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T10 := by
  rw [show compactMass 31 [(4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 4461857400 false (compactMass 31 [(4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E9]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T10[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T10]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T11 := [some 33205002038,some 37002628178,some 36293980238,some 33981313310,some 37805762510,some 34437433238,some 34278711038,some 37526411438,some 37367689238,some 32966827838,some 36791277038,some 34021296188,some 32905831838,some 34104872438,some 37929321638,some 37193850638,some 41018299838,some 34831190910,some 33847457588,some 37671906788,some 36556442438,some 34393117638,some 30263039378,some 33816705438,some 33352017578,some 32643369638,some 34313874110,some 34954750038,some 34219279038,some 38043728238,some 33913649978]
theorem Compact31_10_27E11 : compactMass 31 [(4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T11 := by
  rw [show compactMass 31 [(4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 4724319600 false (compactMass 31 [(4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E10]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T11[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T11]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T12 := [some 41576032013,some 39412707213,some 36293980238,some 38836295013,some 38371607153,some 37662959213,some 39333463685,some 39974339613,some 39238868613,some 43063317813,some 38933239553,some 38224591613,some 42022217753,some 41313569813,some 39000902885,some 42825352085,some 41018299838,some 39298300613,some 42546001013,some 42387278813,some 37986417413,some 41810866613,some 39040885763,some 37925421413,some 39124462013,some 42948911213,some 42213440213,some 46037889413,some 39850780485,some 38867047163,some 42691496363]
theorem Compact31_10_27E12 : compactMass 31 [(5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T12 := by
  rw [show compactMass 31 [(5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 5019589575 false (compactMass 31 [(4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E11]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T12[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T12]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T13 := [some 43578820493,some 47376446633,some 46667798693,some 44355131765,some 48179580965,some 46372528718,some 44652529493,some 47900229893,some 47741507693,some 43340646293,some 47165095493,some 44395114643,some 43279650293,some 44478690893,some 48303140093,some 47567669093,some 51392118293,some 45205009365,some 44221276043,some 48045725243,some 46930260893,some 44766936093,some 41648209118,some 44190523893,some 43725836033,some 43017188093,some 44687692565,some 46037889413,some 44593097493,some 48417546693,some 44287468433]
theorem Compact31_10_27E13 : compactMass 31 [(5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T13 := by
  rw [show compactMass 31 [(5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 5354228880 false (compactMass 31 [(5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E12]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T13[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T13]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T14 := [some 54039813893,some 53304342893,some 57128792093,some 50941683165,some 49957949843,some 53782399043,some 52666934693,some 50503609893,some 47741507693,some 49927197693,some 49462509833,some 48753861893,some 50424366365,some 51774563213,some 50329771293,some 54154220493,some 51392118293,some 49315494293,some 53113120433,some 52404472493,some 50091805565,some 53916254765,some 52109202518,some 50389203293,some 53636903693,some 53478181493,some 49077320093,some 52901769293,some 50131788443,some 49016324093,some 50215364693]
theorem Compact31_10_27E14 : compactMass 31 [(5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T14 := by
  rw [show compactMass 31 [(5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 5736673800 false (compactMass 31 [(5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E13]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T14[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T14]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T15 := [some 59079725693,some 56309744843,some 57128792093,some 56393321093,some 60217770293,some 59482299293,some 63306748493,some 57119639565,some 56135906243,some 59960355443,some 58844891093,some 56681566293,some 53919464093,some 56105154093,some 55640466233,some 54931818293,some 56602322765,some 57952519613,some 56507727693,some 60332176893,some 57570074693,some 55493450693,some 59291076833,some 58582428893,some 56269761965,some 60094211165,some 58287158918,some 56567159693,some 59814860093,some 59656137893,some 55255276493]
theorem Compact31_10_27E15 : compactMass 31 [(6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T15 := by
  rw [show compactMass 31 [(6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 6177956400 false (compactMass 31 [(5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E14]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T15[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T15]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T16 := [some 69999534593,some 63812425665,some 62828692343,some 66653141543,some 65537677193,some 63374352393,some 63306748493,some 62797940193,some 62333252333,some 61624604393,some 63295108865,some 64645305713,some 63200513793,some 67024962993,some 64262860793,some 62186236793,some 65983862933,some 65275214993,some 62962548065,some 66786997265,some 64979945018,some 63259945793,some 66507646193,some 66348923993,some 61948062593,some 65772511793,some 63002530943,some 63821578193,some 63086107193,some 66910556393,some 66175085393]
theorem Compact31_10_27E16 : compactMass 31 [(6692786100,false), (6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T16 := by
  rw [show compactMass 31 [(6692786100,false), (6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 6692786100 false (compactMass 31 [(6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E15]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T16[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T16]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T17 := [some 69999534593,some 73285084133,some 72576436193,some 70263769265,some 74088218465,some 72281166218,some 70561166993,some 73808867393,some 73650145193,some 69249283793,some 73073732993,some 70303752143,some 71122799393,some 70387328393,some 74211777593,some 73476306593,some 77300755793,some 71113646865,some 70129913543,some 73954362743,some 72838898393,some 70675573593,some 70607969693,some 70099161393,some 69634473533,some 68925825593,some 70596330065,some 71946526913,some 70501734993,some 74326184193,some 71564081993]
theorem Compact31_10_27E17 : compactMass 31 [(7301221200,false), (6692786100,false), (6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T17 := by
  rw [show compactMass 31 [(7301221200,false), (6692786100,false), (6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 7301221200 false (compactMass 31 [(6692786100,false), (6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E16]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T17[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T17]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
def Compact31_10_27T18 := [some 81316427453,some 80607779513,some 78295112585,some 82119561785,some 80312509538,some 78592510313,some 81840210713,some 81681488513,some 77280627113,some 81105076313,some 78335095463,some 79154142713,some 78418671713,some 82243120913,some 81507649913,some 85332099113,some 79144990185,some 78161256863,some 81985706063,some 80870241713,some 78706916913,some 78639313013,some 78130504713,some 77665816853,some 76957168913,some 78627673385,some 79977870233,some 78533078313,some 82357527513,some 79595425313,some 78030877913]
theorem Compact31_10_27E18 : compactMass 31 [(8031343320,false), (7301221200,false), (6692786100,false), (6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=Compact31_10_27Table Compact31_10_27T18 := by
  rw [show compactMass 31 [(8031343320,false), (7301221200,false), (6692786100,false), (6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]=compactStep 31 8031343320 false (compactMass 31 [(7301221200,false), (6692786100,false), (6177956400,false), (5736673800,false), (5354228880,false), (5019589575,false), (4724319600,false), (4461857400,false), (4227022800,false), (4015671660,false), (3824449200,false), (3650610600,false), (3491888400,false), (3346393050,false), (3212537328,false), (3088978200,false), (2974571600,false)]) from rfl,Compact31_10_27E17]
  funext r
  by_cases h : r<31
  · interval_cases r <;> decide +kernel
  · have hn : Compact31_10_27T18[r]?=none := List.getElem?_eq_none (by simp [Compact31_10_27T18]; omega)
    simp [compactStep,Compact31_10_27Table,hn,h]
#print axioms Compact31_10_27E18
end Erdos287
