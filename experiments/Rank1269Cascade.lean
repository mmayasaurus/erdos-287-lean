import Rank1269Menus
import RankMenuAdjacency
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def cascade16_0In : List (List ℕ):=[[13], [15], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51]]
def cascade16_0Out : List (List ℕ):=[[], [15], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51]]
def cascade16_0X (j:Fin 16):List ℕ:=cascade16_0In[j.val]'(by simp [cascade16_0In])
def cascade16_0Y (j:Fin 16):List ℕ:=cascade16_0Out[j.val]'(by simp [cascade16_0Out])

def cascade16_0ref (j:Fin 16):ℕ:=([13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 39, 45, 49, 51]:List ℕ)[j.val]'(by simpa using j.isLt)
theorem cascade16_0_step (x:Fin 16→ℕ)
    (hX:∀ j,x j∈cascade16_0X j) (hm:∑ j,rank1269Weight (x j)=rank1269Target):
    ∀ j,x j∈cascade16_0Y j := by
  let i:Fin 16:=0
  have hg:∀ j:Fin 16,j≠i→∀ d∈cascade16_0X j,(0:ℤ)∣rank1269Weight d-rank1269Weight (cascade16_0ref j):=by decide +kernel
  have hd:=complementary_rank_filter x cascade16_0ref rank1269Weight i 0 rank1269Target hm (fun j hj=>hg j hj (x j) (hX j))
  have hcert:∀ d∈cascade16_0X i,(0:ℤ)∣rank1269Target-rank1269Weight d-∑ j∈Finset.univ.erase i,rank1269Weight (cascade16_0ref j)→d∈cascade16_0Y i:=by decide +kernel
  have hn:∀ j:Fin 16,j≠i→∀ d∈cascade16_0X j,d∈cascade16_0Y j:=by decide +kernel
  intro j
  by_cases he:j=i
  · subst j;exact hcert (x i) (hX i) hd
  · exact hn j he (x j) (hX j)

theorem cascade16_excludes (x:Fin 16→ℕ) (hx:pack rank1269U 16 x)
    (hm:∑ j,rank1269Weight (x j)=rank1269Target):False:=by
  have h0:∀ j,x j∈cascade16_0X j:=rank1269_actual_menus16 x hx hm.ge
  have h1:=cascade16_0_step x h0 hm
  have hbad:∀ d:ℕ,d∉cascade16_0Y (0:Fin 16):=by simp [cascade16_0Y,cascade16_0Out]
  exact hbad (x 0) (h1 0)
#print axioms cascade16_excludes
def cascade17_0In : List (List ℕ):=[[13], [15], [17], [19], [21], [23, 24], [25, 26], [27, 28], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45, 49, 50], [45, 49, 50, 51, 55], [49, 50, 51, 55, 56, 57], [51, 55, 56, 57, 63], [55, 56, 57, 63, 64, 65]]
def cascade17_0Out : List (List ℕ):=[[13], [15], [17], [19], [21], [], [25, 26], [27, 28], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45, 49, 50], [45, 49, 50, 51, 55], [49, 50, 51, 55, 56, 57], [51, 55, 56, 57, 63], [55, 56, 57, 63, 64, 65]]
def cascade17_0X (j:Fin 17):List ℕ:=cascade17_0In[j.val]'(by simp [cascade17_0In])
def cascade17_0Y (j:Fin 17):List ℕ:=cascade17_0Out[j.val]'(by simp [cascade17_0Out])

def cascade17_0ref (j:Fin 17):ℕ:=([13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 39, 45, 49, 51, 55]:List ℕ)[j.val]'(by simpa using j.isLt)
theorem cascade17_0_step (x:Fin 17→ℕ)
    (hX:∀ j,x j∈cascade17_0X j) (hm:∑ j,rank1269Weight (x j)=rank1269Target):
    ∀ j,x j∈cascade17_0Y j := by
  let i:Fin 17:=5
  have hg:∀ j:Fin 17,j≠i→∀ d∈cascade17_0X j,(901181461800839:ℤ)∣rank1269Weight d-rank1269Weight (cascade17_0ref j):=by decide +kernel
  have hd:=complementary_rank_filter x cascade17_0ref rank1269Weight i 901181461800839 rank1269Target hm (fun j hj=>hg j hj (x j) (hX j))
  have hcert:∀ d∈cascade17_0X i,(901181461800839:ℤ)∣rank1269Target-rank1269Weight d-∑ j∈Finset.univ.erase i,rank1269Weight (cascade17_0ref j)→d∈cascade17_0Y i:=by decide +kernel
  have hn:∀ j:Fin 17,j≠i→∀ d∈cascade17_0X j,d∈cascade17_0Y j:=by decide +kernel
  intro j
  by_cases he:j=i
  · subst j;exact hcert (x i) (hX i) hd
  · exact hn j he (x j) (hX j)

theorem cascade17_excludes (x:Fin 17→ℕ) (hx:pack rank1269U 17 x)
    (hm:∑ j,rank1269Weight (x j)=rank1269Target):False:=by
  have h0:∀ j,x j∈cascade17_0X j:=rank1269_actual_menus17 x hx hm.ge
  have h1:=cascade17_0_step x h0 hm
  have hbad:∀ d:ℕ,d∉cascade17_0Y (5:Fin 17):=by simp [cascade17_0Y,cascade17_0Out]
  exact hbad (x 5) (h1 5)
#print axioms cascade17_excludes
def cascade18_0In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55, 56, 57], [55, 56, 57, 63], [57, 63, 64, 65]]
def cascade18_0Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55, 56, 57], [55, 56, 57, 63], [64]]
def cascade18_0X (j:Fin 18):List ℕ:=cascade18_0In[j.val]'(by simp [cascade18_0In])
def cascade18_0Y (j:Fin 18):List ℕ:=cascade18_0Out[j.val]'(by simp [cascade18_0Out])

def cascade18_0ref (j:Fin 18):ℕ:=([13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 39, 45, 49, 51, 55, 57]:List ℕ)[j.val]'(by simpa using j.isLt)
theorem cascade18_0_step (x:Fin 18→ℕ)
    (hX:∀ j,x j∈cascade18_0X j) (hm:∑ j,rank1269Weight (x j)=rank1269Target):
    ∀ j,x j∈cascade18_0Y j := by
  let i:Fin 18:=17
  have hg:∀ j:Fin 18,j≠i→∀ d∈cascade18_0X j,(78363605373986:ℤ)∣rank1269Weight d-rank1269Weight (cascade18_0ref j):=by decide +kernel
  have hd:=complementary_rank_filter x cascade18_0ref rank1269Weight i 78363605373986 rank1269Target hm (fun j hj=>hg j hj (x j) (hX j))
  have hcert:∀ d∈cascade18_0X i,(78363605373986:ℤ)∣rank1269Target-rank1269Weight d-∑ j∈Finset.univ.erase i,rank1269Weight (cascade18_0ref j)→d∈cascade18_0Y i:=by decide +kernel
  have hn:∀ j:Fin 18,j≠i→∀ d∈cascade18_0X j,d∈cascade18_0Y j:=by decide +kernel
  intro j
  by_cases he:j=i
  · subst j;exact hcert (x i) (hX i) hd
  · exact hn j he (x j) (hX j)
def cascade18_1In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55, 56, 57], [55, 56, 57, 63], [64]]
def cascade18_1Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55, 56, 57], [55, 56, 57], [64]]
def cascade18_1X (j:Fin 18):List ℕ:=cascade18_1In[j.val]'(by simp [cascade18_1In])
def cascade18_1Y (j:Fin 18):List ℕ:=cascade18_1Out[j.val]'(by simp [cascade18_1Out])

theorem cascade18_1_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_1X j):∀ j,x j∈cascade18_1Y j := by
  apply adjacent_menu_list_sound 18 cascade18_1X cascade18_1Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_2In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55, 56, 57], [55, 56, 57], [64]]
def cascade18_2Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55], [55, 56, 57], [64]]
def cascade18_2X (j:Fin 18):List ℕ:=cascade18_2In[j.val]'(by simp [cascade18_2In])
def cascade18_2Y (j:Fin 18):List ℕ:=cascade18_2Out[j.val]'(by simp [cascade18_2Out])

theorem cascade18_2_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_2X j):∀ j,x j∈cascade18_2Y j := by
  apply adjacent_menu_list_sound 18 cascade18_2X cascade18_2Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_3In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55], [55, 56, 57], [64]]
def cascade18_3Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_3X (j:Fin 18):List ℕ:=cascade18_3In[j.val]'(by simp [cascade18_3In])
def cascade18_3Y (j:Fin 18):List ℕ:=cascade18_3Out[j.val]'(by simp [cascade18_3Out])

theorem cascade18_3_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_3X j):∀ j,x j∈cascade18_3Y j := by
  apply adjacent_menu_list_sound 18 cascade18_3X cascade18_3Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_4In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_4Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_4X (j:Fin 18):List ℕ:=cascade18_4In[j.val]'(by simp [cascade18_4In])
def cascade18_4Y (j:Fin 18):List ℕ:=cascade18_4Out[j.val]'(by simp [cascade18_4Out])

theorem cascade18_4_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_4X j):∀ j,x j∈cascade18_4Y j := by
  apply adjacent_menu_list_sound 18 cascade18_4X cascade18_4Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_5In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_5Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_5X (j:Fin 18):List ℕ:=cascade18_5In[j.val]'(by simp [cascade18_5In])
def cascade18_5Y (j:Fin 18):List ℕ:=cascade18_5Out[j.val]'(by simp [cascade18_5Out])

theorem cascade18_5_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_5X j):∀ j,x j∈cascade18_5Y j := by
  apply adjacent_menu_list_sound 18 cascade18_5X cascade18_5Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_6In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_6Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_6X (j:Fin 18):List ℕ:=cascade18_6In[j.val]'(by simp [cascade18_6In])
def cascade18_6Y (j:Fin 18):List ℕ:=cascade18_6Out[j.val]'(by simp [cascade18_6Out])

theorem cascade18_6_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_6X j):∀ j,x j∈cascade18_6Y j := by
  apply adjacent_menu_list_sound 18 cascade18_6X cascade18_6Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_7In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_7Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_7X (j:Fin 18):List ℕ:=cascade18_7In[j.val]'(by simp [cascade18_7In])
def cascade18_7Y (j:Fin 18):List ℕ:=cascade18_7Out[j.val]'(by simp [cascade18_7Out])

theorem cascade18_7_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_7X j):∀ j,x j∈cascade18_7Y j := by
  apply adjacent_menu_list_sound 18 cascade18_7X cascade18_7Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_8In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_8Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_8X (j:Fin 18):List ℕ:=cascade18_8In[j.val]'(by simp [cascade18_8In])
def cascade18_8Y (j:Fin 18):List ℕ:=cascade18_8Out[j.val]'(by simp [cascade18_8Out])

theorem cascade18_8_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_8X j):∀ j,x j∈cascade18_8Y j := by
  apply adjacent_menu_list_sound 18 cascade18_8X cascade18_8Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_9In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_9Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_9X (j:Fin 18):List ℕ:=cascade18_9In[j.val]'(by simp [cascade18_9In])
def cascade18_9Y (j:Fin 18):List ℕ:=cascade18_9Out[j.val]'(by simp [cascade18_9Out])

theorem cascade18_9_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_9X j):∀ j,x j∈cascade18_9Y j := by
  apply adjacent_menu_list_sound 18 cascade18_9X cascade18_9Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_10In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_10Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [32], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_10X (j:Fin 18):List ℕ:=cascade18_10In[j.val]'(by simp [cascade18_10In])
def cascade18_10Y (j:Fin 18):List ℕ:=cascade18_10Out[j.val]'(by simp [cascade18_10Out])

def cascade18_10ref (j:Fin 18):ℕ:=([13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 39, 45, 49, 51, 55, 64]:List ℕ)[j.val]'(by simpa using j.isLt)
theorem cascade18_10_step (x:Fin 18→ℕ)
    (hX:∀ j,x j∈cascade18_10X j) (hm:∑ j,rank1269Weight (x j)=rank1269Target):
    ∀ j,x j∈cascade18_10Y j := by
  let i:Fin 18:=9
  have hg:∀ j:Fin 18,j≠i→∀ d∈cascade18_10X j,(156727210747972:ℤ)∣rank1269Weight d-rank1269Weight (cascade18_10ref j):=by decide +kernel
  have hd:=complementary_rank_filter x cascade18_10ref rank1269Weight i 156727210747972 rank1269Target hm (fun j hj=>hg j hj (x j) (hX j))
  have hcert:∀ d∈cascade18_10X i,(156727210747972:ℤ)∣rank1269Target-rank1269Weight d-∑ j∈Finset.univ.erase i,rank1269Weight (cascade18_10ref j)→d∈cascade18_10Y i:=by decide +kernel
  have hn:∀ j:Fin 18,j≠i→∀ d∈cascade18_10X j,d∈cascade18_10Y j:=by decide +kernel
  intro j
  by_cases he:j=i
  · subst j;exact hcert (x i) (hX i) hd
  · exact hn j he (x j) (hX j)
def cascade18_11In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [32], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_11Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30], [32], [34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_11X (j:Fin 18):List ℕ:=cascade18_11In[j.val]'(by simp [cascade18_11In])
def cascade18_11Y (j:Fin 18):List ℕ:=cascade18_11Out[j.val]'(by simp [cascade18_11Out])

theorem cascade18_11_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_11X j):∀ j,x j∈cascade18_11Y j := by
  apply adjacent_menu_list_sound 18 cascade18_11X cascade18_11Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_12In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30], [32], [34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_12Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28], [29, 30], [32], [34, 35], [39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_12X (j:Fin 18):List ℕ:=cascade18_12In[j.val]'(by simp [cascade18_12In])
def cascade18_12Y (j:Fin 18):List ℕ:=cascade18_12Out[j.val]'(by simp [cascade18_12Out])

theorem cascade18_12_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_12X j):∀ j,x j∈cascade18_12Y j := by
  apply adjacent_menu_list_sound 18 cascade18_12X cascade18_12Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_13In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28], [29, 30], [32], [34, 35], [39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_13Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_13X (j:Fin 18):List ℕ:=cascade18_13In[j.val]'(by simp [cascade18_13In])
def cascade18_13Y (j:Fin 18):List ℕ:=cascade18_13Out[j.val]'(by simp [cascade18_13Out])

theorem cascade18_13_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_13X j):∀ j,x j∈cascade18_13Y j := by
  apply adjacent_menu_list_sound 18 cascade18_13X cascade18_13Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_14In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_14Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_14X (j:Fin 18):List ℕ:=cascade18_14In[j.val]'(by simp [cascade18_14In])
def cascade18_14Y (j:Fin 18):List ℕ:=cascade18_14Out[j.val]'(by simp [cascade18_14Out])

theorem cascade18_14_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_14X j):∀ j,x j∈cascade18_14Y j := by
  apply adjacent_menu_list_sound 18 cascade18_14X cascade18_14Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_15In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [49], [49, 50, 51], [51, 55], [55, 56, 57], [64]]
def cascade18_15Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22], [23, 24], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [49], [51], [51, 55], [55, 56, 57], [64]]
def cascade18_15X (j:Fin 18):List ℕ:=cascade18_15In[j.val]'(by simp [cascade18_15In])
def cascade18_15Y (j:Fin 18):List ℕ:=cascade18_15Out[j.val]'(by simp [cascade18_15Out])

theorem cascade18_15_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_15X j):∀ j,x j∈cascade18_15Y j := by
  apply adjacent_menu_list_sound 18 cascade18_15X cascade18_15Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_16In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22], [23, 24], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [49], [51], [51, 55], [55, 56, 57], [64]]
def cascade18_16Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20], [21, 22], [23, 24], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [49], [51], [55], [55, 56, 57], [64]]
def cascade18_16X (j:Fin 18):List ℕ:=cascade18_16In[j.val]'(by simp [cascade18_16In])
def cascade18_16Y (j:Fin 18):List ℕ:=cascade18_16Out[j.val]'(by simp [cascade18_16Out])

theorem cascade18_16_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_16X j):∀ j,x j∈cascade18_16Y j := by
  apply adjacent_menu_list_sound 18 cascade18_16X cascade18_16Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_17In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20], [21, 22], [23, 24], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [49], [51], [55], [55, 56, 57], [64]]
def cascade18_17Out : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20], [21, 22], [23, 24], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [49], [51], [55], [57], [64]]
def cascade18_17X (j:Fin 18):List ℕ:=cascade18_17In[j.val]'(by simp [cascade18_17In])
def cascade18_17Y (j:Fin 18):List ℕ:=cascade18_17Out[j.val]'(by simp [cascade18_17Out])

theorem cascade18_17_step (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hX:∀ j,x j∈cascade18_17X j):∀ j,x j∈cascade18_17Y j := by
  apply adjacent_menu_list_sound 18 cascade18_17X cascade18_17Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade18_18In : List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20], [21, 22], [23, 24], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [49], [51], [55], [57], [64]]
def cascade18_18Out : List (List ℕ):=[[], [15, 16], [17, 18], [19, 20], [21, 22], [23, 24], [25, 26], [27, 28], [29, 30], [32], [34, 35], [39], [45], [49], [51], [55], [57], [64]]
def cascade18_18X (j:Fin 18):List ℕ:=cascade18_18In[j.val]'(by simp [cascade18_18In])
def cascade18_18Y (j:Fin 18):List ℕ:=cascade18_18Out[j.val]'(by simp [cascade18_18Out])

def cascade18_18ref (j:Fin 18):ℕ:=([13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 34, 39, 45, 49, 51, 55, 57, 64]:List ℕ)[j.val]'(by simpa using j.isLt)
theorem cascade18_18_step (x:Fin 18→ℕ)
    (hX:∀ j,x j∈cascade18_18X j) (hm:∑ j,rank1269Weight (x j)=rank1269Target):
    ∀ j,x j∈cascade18_18Y j := by
  let i:Fin 18:=0
  have hg:∀ j:Fin 18,j≠i→∀ d∈cascade18_18X j,(34009804732309924:ℤ)∣rank1269Weight d-rank1269Weight (cascade18_18ref j):=by decide +kernel
  have hd:=complementary_rank_filter x cascade18_18ref rank1269Weight i 34009804732309924 rank1269Target hm (fun j hj=>hg j hj (x j) (hX j))
  have hcert:∀ d∈cascade18_18X i,(34009804732309924:ℤ)∣rank1269Target-rank1269Weight d-∑ j∈Finset.univ.erase i,rank1269Weight (cascade18_18ref j)→d∈cascade18_18Y i:=by decide +kernel
  have hn:∀ j:Fin 18,j≠i→∀ d∈cascade18_18X j,d∈cascade18_18Y j:=by decide +kernel
  intro j
  by_cases he:j=i
  · subst j;exact hcert (x i) (hX i) hd
  · exact hn j he (x j) (hX j)

theorem cascade18_excludes (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hm:∑ j,rank1269Weight (x j)=rank1269Target):False:=by
  have h0:∀ j,x j∈cascade18_0X j:=rank1269_actual_menus18 x hx hm.ge
  have h1:=cascade18_0_step x h0 hm
  have h2:=cascade18_1_step x hx h1
  have h3:=cascade18_2_step x hx h2
  have h4:=cascade18_3_step x hx h3
  have h5:=cascade18_4_step x hx h4
  have h6:=cascade18_5_step x hx h5
  have h7:=cascade18_6_step x hx h6
  have h8:=cascade18_7_step x hx h7
  have h9:=cascade18_8_step x hx h8
  have h10:=cascade18_9_step x hx h9
  have h11:=cascade18_10_step x h10 hm
  have h12:=cascade18_11_step x hx h11
  have h13:=cascade18_12_step x hx h12
  have h14:=cascade18_13_step x hx h13
  have h15:=cascade18_14_step x hx h14
  have h16:=cascade18_15_step x hx h15
  have h17:=cascade18_16_step x hx h16
  have h18:=cascade18_17_step x hx h17
  have h19:=cascade18_18_step x h18 hm
  have hbad:∀ d:ℕ,d∉cascade18_18Y (0:Fin 18):=by simp [cascade18_18Y,cascade18_18Out]
  exact hbad (x 0) (h19 0)
#print axioms cascade18_excludes
def cascade19_0In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [57, 63], [63, 64, 65]]
def cascade19_0Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [57, 63], [64]]
def cascade19_0X (j:Fin 19):List ℕ:=cascade19_0In[j.val]'(by simp [cascade19_0In])
def cascade19_0Y (j:Fin 19):List ℕ:=cascade19_0Out[j.val]'(by simp [cascade19_0Out])

def cascade19_0ref (j:Fin 19):ℕ:=([13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 39, 45, 49, 51, 55, 57, 63]:List ℕ)[j.val]'(by simpa using j.isLt)
theorem cascade19_0_step (x:Fin 19→ℕ)
    (hX:∀ j,x j∈cascade19_0X j) (hm:∑ j,rank1269Weight (x j)=rank1269Target):
    ∀ j,x j∈cascade19_0Y j := by
  let i:Fin 19:=18
  have hg:∀ j:Fin 19,j≠i→∀ d∈cascade19_0X j,(78363605373986:ℤ)∣rank1269Weight d-rank1269Weight (cascade19_0ref j):=by decide +kernel
  have hd:=complementary_rank_filter x cascade19_0ref rank1269Weight i 78363605373986 rank1269Target hm (fun j hj=>hg j hj (x j) (hX j))
  have hcert:∀ d∈cascade19_0X i,(78363605373986:ℤ)∣rank1269Target-rank1269Weight d-∑ j∈Finset.univ.erase i,rank1269Weight (cascade19_0ref j)→d∈cascade19_0Y i:=by decide +kernel
  have hn:∀ j:Fin 19,j≠i→∀ d∈cascade19_0X j,d∈cascade19_0Y j:=by decide +kernel
  intro j
  by_cases he:j=i
  · subst j;exact hcert (x i) (hX i) hd
  · exact hn j he (x j) (hX j)
def cascade19_1In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [57, 63], [64]]
def cascade19_1Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [57], [64]]
def cascade19_1X (j:Fin 19):List ℕ:=cascade19_1In[j.val]'(by simp [cascade19_1In])
def cascade19_1Y (j:Fin 19):List ℕ:=cascade19_1Out[j.val]'(by simp [cascade19_1Out])

theorem cascade19_1_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_1X j):∀ j,x j∈cascade19_1Y j := by
  apply adjacent_menu_list_sound 19 cascade19_1X cascade19_1Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_2In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [57], [64]]
def cascade19_2Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55], [57], [64]]
def cascade19_2X (j:Fin 19):List ℕ:=cascade19_2In[j.val]'(by simp [cascade19_2In])
def cascade19_2Y (j:Fin 19):List ℕ:=cascade19_2Out[j.val]'(by simp [cascade19_2Out])

theorem cascade19_2_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_2X j):∀ j,x j∈cascade19_2Y j := by
  apply adjacent_menu_list_sound 19 cascade19_2X cascade19_2Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_3In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55], [57], [64]]
def cascade19_3Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51], [55], [57], [64]]
def cascade19_3X (j:Fin 19):List ℕ:=cascade19_3In[j.val]'(by simp [cascade19_3In])
def cascade19_3Y (j:Fin 19):List ℕ:=cascade19_3Out[j.val]'(by simp [cascade19_3Out])

theorem cascade19_3_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_3X j):∀ j,x j∈cascade19_3Y j := by
  apply adjacent_menu_list_sound 19 cascade19_3X cascade19_3Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_4In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51], [55], [57], [64]]
def cascade19_4Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49], [51], [55], [57], [64]]
def cascade19_4X (j:Fin 19):List ℕ:=cascade19_4In[j.val]'(by simp [cascade19_4In])
def cascade19_4Y (j:Fin 19):List ℕ:=cascade19_4Out[j.val]'(by simp [cascade19_4Out])

theorem cascade19_4_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_4X j):∀ j,x j∈cascade19_4Y j := by
  apply adjacent_menu_list_sound 19 cascade19_4X cascade19_4Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_5In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49], [51], [55], [57], [64]]
def cascade19_5Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45], [49], [51], [55], [57], [64]]
def cascade19_5X (j:Fin 19):List ℕ:=cascade19_5In[j.val]'(by simp [cascade19_5In])
def cascade19_5Y (j:Fin 19):List ℕ:=cascade19_5Out[j.val]'(by simp [cascade19_5Out])

theorem cascade19_5_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_5X j):∀ j,x j∈cascade19_5Y j := by
  apply adjacent_menu_list_sound 19 cascade19_5X cascade19_5Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_6In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45], [49], [51], [55], [57], [64]]
def cascade19_6Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_6X (j:Fin 19):List ℕ:=cascade19_6In[j.val]'(by simp [cascade19_6In])
def cascade19_6Y (j:Fin 19):List ℕ:=cascade19_6Out[j.val]'(by simp [cascade19_6Out])

theorem cascade19_6_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_6X j):∀ j,x j∈cascade19_6Y j := by
  apply adjacent_menu_list_sound 19 cascade19_6X cascade19_6Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_7In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_7Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_7X (j:Fin 19):List ℕ:=cascade19_7In[j.val]'(by simp [cascade19_7In])
def cascade19_7Y (j:Fin 19):List ℕ:=cascade19_7Out[j.val]'(by simp [cascade19_7Out])

theorem cascade19_7_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_7X j):∀ j,x j∈cascade19_7Y j := by
  apply adjacent_menu_list_sound 19 cascade19_7X cascade19_7Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_8In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_8Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_8X (j:Fin 19):List ℕ:=cascade19_8In[j.val]'(by simp [cascade19_8In])
def cascade19_8Y (j:Fin 19):List ℕ:=cascade19_8Out[j.val]'(by simp [cascade19_8Out])

theorem cascade19_8_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_8X j):∀ j,x j∈cascade19_8Y j := by
  apply adjacent_menu_list_sound 19 cascade19_8X cascade19_8Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_9In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_9Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_9X (j:Fin 19):List ℕ:=cascade19_9In[j.val]'(by simp [cascade19_9In])
def cascade19_9Y (j:Fin 19):List ℕ:=cascade19_9Out[j.val]'(by simp [cascade19_9Out])

theorem cascade19_9_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_9X j):∀ j,x j∈cascade19_9Y j := by
  apply adjacent_menu_list_sound 19 cascade19_9X cascade19_9Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_10In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_10Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_10X (j:Fin 19):List ℕ:=cascade19_10In[j.val]'(by simp [cascade19_10In])
def cascade19_10Y (j:Fin 19):List ℕ:=cascade19_10Out[j.val]'(by simp [cascade19_10Out])

theorem cascade19_10_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_10X j):∀ j,x j∈cascade19_10Y j := by
  apply adjacent_menu_list_sound 19 cascade19_10X cascade19_10Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_11In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_11Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_11X (j:Fin 19):List ℕ:=cascade19_11In[j.val]'(by simp [cascade19_11In])
def cascade19_11Y (j:Fin 19):List ℕ:=cascade19_11Out[j.val]'(by simp [cascade19_11Out])

theorem cascade19_11_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_11X j):∀ j,x j∈cascade19_11Y j := by
  apply adjacent_menu_list_sound 19 cascade19_11X cascade19_11Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_12In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_12Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_12X (j:Fin 19):List ℕ:=cascade19_12In[j.val]'(by simp [cascade19_12In])
def cascade19_12Y (j:Fin 19):List ℕ:=cascade19_12Out[j.val]'(by simp [cascade19_12Out])

theorem cascade19_12_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_12X j):∀ j,x j∈cascade19_12Y j := by
  apply adjacent_menu_list_sound 19 cascade19_12X cascade19_12Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_13In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_13Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_13X (j:Fin 19):List ℕ:=cascade19_13In[j.val]'(by simp [cascade19_13In])
def cascade19_13Y (j:Fin 19):List ℕ:=cascade19_13Out[j.val]'(by simp [cascade19_13Out])

theorem cascade19_13_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_13X j):∀ j,x j∈cascade19_13Y j := by
  apply adjacent_menu_list_sound 19 cascade19_13X cascade19_13Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_14In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_14Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_14X (j:Fin 19):List ℕ:=cascade19_14In[j.val]'(by simp [cascade19_14In])
def cascade19_14Y (j:Fin 19):List ℕ:=cascade19_14Out[j.val]'(by simp [cascade19_14Out])

theorem cascade19_14_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_14X j):∀ j,x j∈cascade19_14Y j := by
  apply adjacent_menu_list_sound 19 cascade19_14X cascade19_14Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_15In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_15Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_15X (j:Fin 19):List ℕ:=cascade19_15In[j.val]'(by simp [cascade19_15In])
def cascade19_15Y (j:Fin 19):List ℕ:=cascade19_15Out[j.val]'(by simp [cascade19_15Out])

theorem cascade19_15_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_15X j):∀ j,x j∈cascade19_15Y j := by
  apply adjacent_menu_list_sound 19 cascade19_15X cascade19_15Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_16In : List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_16Out : List (List ℕ):=[[13, 14], [15, 16, 17], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_16X (j:Fin 19):List ℕ:=cascade19_16In[j.val]'(by simp [cascade19_16In])
def cascade19_16Y (j:Fin 19):List ℕ:=cascade19_16Out[j.val]'(by simp [cascade19_16Out])

theorem cascade19_16_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_16X j):∀ j,x j∈cascade19_16Y j := by
  apply adjacent_menu_list_sound 19 cascade19_16X cascade19_16Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_17In : List (List ℕ):=[[13, 14], [15, 16, 17], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_17Out : List (List ℕ):=[[13, 14], [15], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_17X (j:Fin 19):List ℕ:=cascade19_17In[j.val]'(by simp [cascade19_17In])
def cascade19_17Y (j:Fin 19):List ℕ:=cascade19_17Out[j.val]'(by simp [cascade19_17Out])

theorem cascade19_17_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_17X j):∀ j,x j∈cascade19_17Y j := by
  apply adjacent_menu_list_sound 19 cascade19_17X cascade19_17Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_18In : List (List ℕ):=[[13, 14], [15], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_18Out : List (List ℕ):=[[13], [15], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_18X (j:Fin 19):List ℕ:=cascade19_18In[j.val]'(by simp [cascade19_18In])
def cascade19_18Y (j:Fin 19):List ℕ:=cascade19_18Out[j.val]'(by simp [cascade19_18Out])

theorem cascade19_18_step (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hX:∀ j,x j∈cascade19_18X j):∀ j,x j∈cascade19_18Y j := by
  apply adjacent_menu_list_sound 19 cascade19_18X cascade19_18Y x rank1269U hx hX
  intro i
  fin_cases i <;> decide +kernel
def cascade19_19In : List (List ℕ):=[[13], [15], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_19Out : List (List ℕ):=[[], [15], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51], [55], [57], [64]]
def cascade19_19X (j:Fin 19):List ℕ:=cascade19_19In[j.val]'(by simp [cascade19_19In])
def cascade19_19Y (j:Fin 19):List ℕ:=cascade19_19Out[j.val]'(by simp [cascade19_19Out])

def cascade19_19ref (j:Fin 19):ℕ:=([13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 39, 45, 49, 51, 55, 57, 64]:List ℕ)[j.val]'(by simpa using j.isLt)
theorem cascade19_19_step (x:Fin 19→ℕ)
    (hX:∀ j,x j∈cascade19_19X j) (hm:∑ j,rank1269Weight (x j)=rank1269Target):
    ∀ j,x j∈cascade19_19Y j := by
  let i:Fin 19:=0
  have hg:∀ j:Fin 19,j≠i→∀ d∈cascade19_19X j,(0:ℤ)∣rank1269Weight d-rank1269Weight (cascade19_19ref j):=by decide +kernel
  have hd:=complementary_rank_filter x cascade19_19ref rank1269Weight i 0 rank1269Target hm (fun j hj=>hg j hj (x j) (hX j))
  have hcert:∀ d∈cascade19_19X i,(0:ℤ)∣rank1269Target-rank1269Weight d-∑ j∈Finset.univ.erase i,rank1269Weight (cascade19_19ref j)→d∈cascade19_19Y i:=by decide +kernel
  have hn:∀ j:Fin 19,j≠i→∀ d∈cascade19_19X j,d∈cascade19_19Y j:=by decide +kernel
  intro j
  by_cases he:j=i
  · subst j;exact hcert (x i) (hX i) hd
  · exact hn j he (x j) (hX j)

theorem cascade19_excludes (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hm:∑ j,rank1269Weight (x j)=rank1269Target):False:=by
  have h0:∀ j,x j∈cascade19_0X j:=rank1269_actual_menus19 x hx hm.ge
  have h1:=cascade19_0_step x h0 hm
  have h2:=cascade19_1_step x hx h1
  have h3:=cascade19_2_step x hx h2
  have h4:=cascade19_3_step x hx h3
  have h5:=cascade19_4_step x hx h4
  have h6:=cascade19_5_step x hx h5
  have h7:=cascade19_6_step x hx h6
  have h8:=cascade19_7_step x hx h7
  have h9:=cascade19_8_step x hx h8
  have h10:=cascade19_9_step x hx h9
  have h11:=cascade19_10_step x hx h10
  have h12:=cascade19_11_step x hx h11
  have h13:=cascade19_12_step x hx h12
  have h14:=cascade19_13_step x hx h13
  have h15:=cascade19_14_step x hx h14
  have h16:=cascade19_15_step x hx h15
  have h17:=cascade19_16_step x hx h16
  have h18:=cascade19_17_step x hx h17
  have h19:=cascade19_18_step x hx h18
  have h20:=cascade19_19_step x h19 hm
  have hbad:∀ d:ℕ,d∉cascade19_19Y (0:Fin 19):=by simp [cascade19_19Y,cascade19_19Out]
  exact hbad (x 0) (h20 0)
#print axioms cascade19_excludes
end Erdos287
