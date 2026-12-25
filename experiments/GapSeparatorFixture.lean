module
public import GapSeparatorMenu
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev SiteInstruction := ℕ×ℕ×ℕ×Finset ℕ×Bool
def runSiteSteps (S : List CutMaskState) (T : List SiteInstruction) : List CutMaskState :=
  T.foldl (fun s (A,B,d,N,f)=>oneSiteCarry A B d N f s) S
def steps10_27 : List SiteInstruction := [(1,1,17,{16,18},false),(1,1,19,{18,20},false),(1,1,23,{22,24},false),(1,8,16,{15},false),(8,12,24,{25},false),(12,36,18,∅,false),(36,12,27,{26},true),(12,60,25,{26},false),(60,60,15,{14},false),(60,60,20,{21},false),(60,12,10,{11},true),(12,6,12,{11,13},false),(6,14,21,{22},false),(14,2,14,{13},false),(2,22,11,∅,false),(22,2,22,∅,false),(2,13,26,∅,false),(13,1,13,∅,false)]
theorem steps10_27_result : ¬(((1,∅):CutMaskState)∈runSiteSteps [(0,∅)] steps10_27) := by decide +kernel
#print axioms steps10_27_result
def steps24_65 : List SiteInstruction := [(1,1,37,{36,38},false),(1,1,41,{40,42},false),(1,1,43,{42,44},false),(1,1,47,{46,48},false),(1,2,46,{45},false),(2,2,53,{52,54},false),(2,2,59,{58,60},false),(2,2,61,{60,62},false),(2,42,42,∅,false),(42,42,49,{48,50},false),(42,252,36,{35},false),(252,1008,48,∅,false),(1008,1008,24,{25},true),(1008,1008,63,{62,64},false),(1008,2016,64,{65},false),(2016,504,32,{31,33},false),(504,504,28,{27,29},false),(504,1512,27,{26},false),(1512,504,54,{55},false),(504,840,45,{44},false),(840,840,60,∅,false),(840,840,30,{29,31},false),(840,840,35,{34},false),(840,120,56,{55,57},false),(120,60,40,{39},false),(60,300,25,{26},false),(300,60,50,{51},false),(60,780,26,∅,false),(780,780,39,{38},false),(780,780,52,{51},false),(780,60,65,∅,true),(60,132,55,∅,false),(132,66,44,∅,false),(66,6,33,{34},false),(6,102,34,∅,false),(102,6,51,∅,false),(6,38,57,{58},false),(38,2,38,∅,false),(2,58,29,∅,false),(58,2,58,∅,false),(2,31,62,∅,false),(31,1,31,∅,false)]
theorem steps24_65_result : ¬(((1,∅):CutMaskState)∈runSiteSteps [(0,∅)] steps24_65) := by decide +kernel
#print axioms steps24_65_result
def steps30_84 : List SiteInstruction := [(1,1,43,{42,44},false),(1,1,47,{46,48},false),(1,1,53,{52,54},false),(1,1,59,{58,60},false),(1,2,58,{57},false),(2,2,61,{60,62},false),(2,2,67,{66,68},false),(2,2,71,{70,72},false),(2,2,73,{72,74},false),(2,2,79,{78,80},false),(2,2,83,{82,84},false),(2,14,49,{48,50},false),(14,42,42,{41},false),(42,84,84,∅,true),(84,336,48,∅,false),(336,1008,72,∅,false),(1008,1008,56,{55,57},false),(1008,3024,54,{55},false),(3024,1008,81,{80,82},false),(1008,1008,63,{62,64},false),(1008,2016,64,{65},false),(2016,1008,32,{31,33},false),(1008,2520,80,∅,false),(2520,2520,60,∅,false),(2520,2520,30,{31},true),(2520,1260,40,{39,41},false),(1260,1260,45,{44,46},false),(1260,420,36,{35,37},false),(420,420,35,{34},false),(420,420,70,{69},false),(420,660,77,{76,78},false),(660,660,33,{34},false),(660,660,44,∅,false),(660,660,55,∅,false),(660,60,66,{65},false),(60,1020,34,∅,false),(1020,1020,68,{69},false),(1020,60,51,{50,52},false),(60,300,50,∅,false),(300,60,75,{74,76},false),(60,156,65,∅,false),(156,156,52,∅,false),(156,156,78,∅,false),(156,12,39,{38},false),(12,114,76,∅,false),(114,114,38,{37},false),(114,6,57,∅,false),(6,46,69,∅,false),(46,2,46,∅,false),(2,62,31,∅,false),(62,2,62,∅,false),(2,74,37,∅,false),(74,2,74,∅,false),(2,41,82,∅,false),(41,1,41,∅,false)]
theorem steps30_84_result : ¬(((1,∅):CutMaskState)∈runSiteSteps [(0,∅)] steps30_84) := by decide +kernel
#print axioms steps30_84_result
def steps2_6 : List SiteInstruction := [(1,2,2,{3},true),(2,6,3,{4},false),(6,6,4,{5},false),(6,1,6,{5},true),(1,1,5,∅,false)]
theorem steps2_6_result : ¬(((1,∅):CutMaskState)∈runSiteSteps [(0,∅)] steps2_6) := by decide +kernel
#print axioms steps2_6_result
def steps100_280 : List SiteInstruction := [(1,1,149,{148,150},false),(1,1,151,{150,152},false),(1,1,157,{156,158},false),(1,1,163,{162,164},false),(1,1,167,{166,168},false),(1,1,173,{172,174},false),(1,1,179,{178,180},false),(1,1,181,{180,182},false),(1,1,191,{190,192},false),(1,1,193,{192,194},false),(1,2,194,{195},false),(2,2,197,{196,198},false),(2,2,199,{198,200},false),(2,2,211,{210,212},false),(2,2,223,{222,224},false),(2,2,227,{226,228},false),(2,2,229,{228,230},false),(2,2,233,{232,234},false),(2,2,239,{238,240},false),(2,2,241,{240,242},false),(2,2,251,{250,252},false),(2,2,257,{256,258},false),(2,2,263,{262,264},false),(2,2,269,{268,270},false),(2,2,271,{270,272},false),(2,2,277,{276,278},false),(2,26,169,{168,170},false),(26,156,156,{155},false),(156,780,195,{196},false),(780,3900,150,∅,false),(3900,3900,100,{101},true),(3900,11700,180,∅,false),(11700,11700,225,{224,226},false),(11700,11700,234,{235},false),(11700,23400,200,{201},false),(23400,46800,240,∅,false),(46800,187200,192,∅,false),(187200,374400,256,{255},false),(374400,93600,128,{127,129},false),(93600,93600,130,{129,131},false),(93600,280800,270,∅,false),(280800,842400,162,{161},false),(842400,280800,243,{242,244},false),(280800,280800,160,{159,161},false),(280800,982800,224,∅,false),(982800,982800,168,∅,false),(982800,982800,182,{183},false),(982800,982800,210,{209},false),(982800,982800,252,{253},false),(982800,982800,126,{125,127},false),(982800,982800,175,{174,176},false),(982800,982800,189,{188,190},false),(982800,982800,208,{207,209},false),(982800,982800,273,{272,274},false),(982800,982800,280,{279},true),(982800,982800,104,{103,105},false),(982800,982800,105,{106},false),(982800,982800,108,{107,109},false),(982800,982800,112,{111,113},false),(982800,982800,117,{116,118},false),(982800,982800,120,{119,121},false),(982800,982800,135,{134,136},false),(982800,327600,216,{215,217},false),(327600,1638000,125,{124},false),(1638000,327600,250,{249},false),(327600,720720,275,{274,276},false),(720720,720720,198,∅,false),(720720,720720,110,{109,111},false),(720720,720720,165,{164,166},false),(720720,720720,176,{177},false),(720720,720720,231,{230,232},false),(720720,720720,264,{265},false),(720720,720720,132,{131,133},false),(720720,720720,154,{153,155},false),(720720,720720,140,{139,141},false),(720720,720720,143,{142,144},false),(720720,720720,144,{145},false),(720720,5045040,196,∅,false),(5045040,5045040,147,{146,148},false),(5045040,720720,245,{244,246},false),(720720,720720,220,{219,221},false),(720720,7927920,242,∅,false),(7927920,720720,121,{122},false),(720720,720720,260,{259,261},false),(720720,6126120,272,∅,false),(6126120,6126120,119,{118},false),(6126120,6126120,153,{152},false),(6126120,6126120,221,{222},false),(6126120,6126120,102,{101,103},false),(6126120,6126120,136,{137},false),(6126120,6126120,170,{171},false),(6126120,6126120,238,{237},false),(6126120,6126120,255,{254},false),(6126120,6126120,187,{186,188},false),(6126120,360360,204,{203,205},false),(360360,526680,247,{246,248},false),(526680,526680,133,{134},false),(526680,526680,152,∅,false),(526680,526680,171,{172},false),(526680,526680,190,∅,false),(526680,526680,209,∅,false),(526680,526680,228,∅,false),(526680,1101240,253,{254},false),(1101240,1101240,161,∅,false),(1101240,1101240,230,∅,false),(1101240,1101240,276,∅,false),(1101240,1101240,138,{137,139},false),(1101240,1101240,207,{206},false),(1101240,1101240,114,{113,115},false),(1101240,57960,266,{265,267},false),(57960,57960,115,{116},false),(57960,2520,184,{183,185},false),(2520,93240,111,∅,false),(93240,93240,148,∅,false),(93240,93240,185,{186},false),(93240,93240,222,∅,false),(93240,2520,259,{258},false),(2520,73080,116,∅,false),(73080,73080,145,{146},false),(73080,73080,174,∅,false),(73080,73080,232,∅,false),(73080,73080,261,{262},false),(73080,2520,203,{202},false),(2520,11160,217,{218},false),(11160,3720,279,{278},false),(3720,1860,248,{249},false),(1860,1860,155,∅,false),(1860,1860,186,∅,false),(1860,60,124,{123},false),(60,3180,106,{107},false),(3180,3180,159,{158},false),(3180,3180,265,∅,false),(3180,60,212,{213},false),(60,3540,118,∅,false),(3540,3540,177,{178},false),(3540,60,236,{235,237},false),(60,3660,122,{123},false),(3660,3660,183,∅,false),(3660,60,244,∅,false),(60,2460,123,∅,false),(2460,2460,164,∅,false),(2460,2460,205,{206},false),(2460,60,246,∅,false),(60,2580,129,∅,false),(2580,2580,172,∅,false),(2580,2580,258,∅,false),(2580,60,215,{214},false),(60,564,235,∅,false),(564,564,141,{142},false),(564,12,188,∅,false),(12,402,268,{267},false),(402,402,134,∅,false),(402,6,201,{202},false),(6,426,142,∅,false),(426,6,213,{214},false),(6,438,146,∅,false),(438,6,219,{218},false),(6,474,158,∅,false),(474,6,237,∅,false),(6,498,166,∅,false),(498,6,249,∅,false),(6,178,267,∅,false),(178,2,178,∅,false),(2,202,101,∅,false),(202,2,202,∅,false),(2,206,103,∅,false),(206,2,206,∅,false),(2,214,107,∅,false),(214,2,214,∅,false),(2,218,109,∅,false),(218,2,218,∅,false),(2,226,113,∅,false),(226,2,226,∅,false),(2,254,127,∅,false),(254,2,254,∅,false),(2,262,131,∅,false),(262,2,262,∅,false),(2,274,137,∅,false),(274,2,274,∅,false),(2,139,278,∅,false),(139,1,139,∅,false)]
theorem steps100_280_result : ¬(((1,∅):CutMaskState)∈runSiteSteps [(0,∅)] steps100_280) := by decide +kernel
#print axioms steps100_280_result
theorem oneSite_positive_control : ((1,∅):CutMaskState)∈runSiteSteps [(0,∅)] [(1,2,2,∅,true)] := by decide +kernel
#print axioms oneSite_positive_control
end Erdos287

namespace Erdos287
/-- A sequence of certified exact transitions, given by witnesses at
each stage. The checker cannot discard a witness following those steps. -/
def siteTrace : CutMaskState→List SiteInstruction→CutMaskState→Prop
  | s,[],z=>s=z
  | s,(A,B,d,N,f)::rest,z=>
    ∃ w : CutMaskState,∃ x : Bool,(f=true→x=true)∧
      gapMaskStep d N s.2 x=some w.2 ∧
      A*d*w.1=B*(d*s.1+if x then A else 0)∧w.1≤B∧siteTrace w rest z

theorem runSiteSteps_cons (S : List CutMaskState) (T : List SiteInstruction)
    (A B d : ℕ) (N : Finset ℕ) (f : Bool) :
    runSiteSteps S ((A,B,d,N,f)::T)=runSiteSteps (oneSiteCarry A B d N f S) T := rfl

theorem siteTrace_sound (S : List CutMaskState) (T : List SiteInstruction) (s z : CutMaskState)
    (hs : s∈S) (hpos : ∀ t∈T,0<t.1∧0<t.2.2.1) (h : siteTrace s T z) :
    z∈runSiteSteps S T := by
  induction T generalizing S s z with
  | nil=>
    change s=z at h
    subst z
    exact hs
  | cons t T ih=>
    rcases t with ⟨A,B,d,N,f⟩
    obtain ⟨w,x,hf,hm,he,hb,ht⟩ := h
    have hh := hpos (A,B,d,N,f) (by simp)
    have hw := (oneSiteCarry_mem A B d N f S w hh.1 hh.2).mpr ⟨s,hs,x,hf,hm,he,hb⟩
    rw [runSiteSteps_cons]
    exact ih _ w z hw (fun t ht=>hpos t (by simp [ht])) ht

#print axioms siteTrace_sound
end Erdos287
