import AffineCutGrid
import SharedGridFamilyPeeling
import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
set_option maxRecDepth 100000
/-- A genuine fixed-background sum-one branch: endpoints 3 and 10.
    The gap rule implies lower bounds for both cut masses, while
    their LCM grids imply a congruence incompatible with those bounds. -/
theorem sum_one_affine_cut_3_10 (A:Finset ℕ)
    (hA:A⊆Finset.Icc 3 10) (hg:gapSafe A 3 10) :
    (∑ n∈A,(1:ℚ)/n)≠1 := by
  intro hmass
  let U := A∩{5,6,9}
  let V := A∩{4,7,8}
  let x := ∑ n∈U,(1:ℚ)/n
  let y := ∑ n∈V,(1:ℚ)/n
  have hd:Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp [U,V] at hn hm
    omega
  have hE : Disjoint ({3,10}:Finset ℕ) (U∪V) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp [U,V] at hn hm
    omega
  have hsplit : ({3,10}:Finset ℕ)∪(U∪V)=A := by
    ext n
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton, U,V,Finset.mem_inter]
    constructor
    · intro h
      rcases h with h|h
      · rcases h with rfl|rfl
        · exact hg.1
        · exact hg.2.1
      · tauto
    · intro hn
      have hr := Finset.mem_Icc.mp (hA hn)
      have hcases : n=3 ∨ n=10 ∨ n=5 ∨ n=6 ∨ n=9 ∨ n=4 ∨ n=7 ∨ n=8 := by omega
      tauto
  have he := Finset.sum_union (f:=fun n:ℕ=>(1:ℚ)/n) hE
  rw [hsplit,Finset.sum_union hd,hmass] at he
  change 1=(∑ n∈({3,10}:Finset ℕ),(1:ℚ)/n)+(x+y) at he
  norm_num at he
  have htarget : x+y=17/30 := by linarith
  have hx : x.den∣90 := by
    apply sum_den_dvd_common U _ _
    intro n hn
    have hh := (Finset.mem_inter.mp hn).2
    simp at hh
    rcases hh with rfl|rfl|rfl <;> decide +kernel
  have hy : y.den∣56 := by
    apply sum_den_dvd_common V _ _
    intro n hn
    have hh := (Finset.mem_inter.mp hn).2
    simp at hh
    rcases hh with rfl|rfl|rfl <;> decide +kernel
  have hxlo : (1:ℚ)/6≤x := by
    have h := hg.2.2 5 (by decide) (by decide)
    rcases h with h|h
    · have hs : 5∈U := by simp [U,h]
      have hh := Finset.single_le_sum (f:=fun n:ℕ=>(1:ℚ)/n) (fun i hi=>by positivity) hs
      change (1:ℚ)/5≤x at hh
      linarith
    · have hs : 6∈U := by simp [U,h]
      exact Finset.single_le_sum (f:=fun n:ℕ=>(1:ℚ)/n) (fun i hi=>by positivity) hs
  have hylo : (1:ℚ)/8≤y := by
    have h := hg.2.2 7 (by decide) (by decide)
    rcases h with h|h
    · have hs : 7∈V := by simp [V,h]
      have hh := Finset.single_le_sum (f:=fun n:ℕ=>(1:ℚ)/n) (fun i hi=>by positivity) hs
      change (1:ℚ)/7≤y at hh
      linarith
    · have hs : 8∈V := by simp [V,h]
      exact Finset.single_le_sum (f:=fun n:ℕ=>(1:ℚ)/n) (fun i hi=>by positivity) hs
  obtain ⟨t,ht,⟨u,hu⟩⟩ := affine_cut_congruence 2 45 28 x (17/30) 1428
    (by decide) (by decide) (by decide) (by exact hx)
    (by rw [show (17:ℚ)/30-x=y by linarith]; exact hy)
    (by norm_num)
  norm_num at ht hu
  have htlo : (15:ℤ)≤t := by
    have hh : (15:ℚ)≤t := by rw [ht] at hxlo; linarith
    exact_mod_cast hh
  have hthi : t≤39 := by
    have hh : (t:ℚ)≤(159:ℚ)/4 := by rw [ht] at htarget; linarith
    have hh' : t*4≤(159:ℤ) := by
      exact_mod_cast (show (t:ℚ)*4≤159 by linarith)
    omega
  omega
#print axioms sum_one_affine_cut_3_10
end Erdos287
