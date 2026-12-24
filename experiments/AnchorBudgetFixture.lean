module
public import AnchorDisplacement
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Enumerate paths with fixed length and a small total displacement,
pruning as soon as the nonnegative prefix budget would be exceeded. -/
def budgetWalk (f : List Nat) (prev budget : Nat) : List (List Nat) :=
  match f with
  | [] => [[]]
  | z::zs =>
    ([prev+1,prev+2].filter (fun x=>x≤z ∧ z-x≤budget)).flatMap
      (fun x=>(budgetWalk zs x (budget-(z-x))).map (x::·))

theorem budgetWalk_complete (f xs : List Nat) (prev budget : Nat)
    (hg : smallGaps (prev::xs)) (hlen : f.length=xs.length)
    (hdom : ∀ i (hi : i<xs.length), xs[i]≤f[i]'(by omega))
    (hbudget : ∑ i : Fin xs.length, (f[i.val]'(by omega)-xs[i.val]) ≤ budget) :
    xs∈budgetWalk f prev budget := by
  induction f generalizing xs prev budget with
  | nil =>
    have hx : xs=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst xs
    simp [budgetWalk]
  | cons z zs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xt =>
      have hlen' : zs.length=xt.length := by simpa using hlen
      have hdom' : ∀ i (hi : i<xt.length),xt[i]≤zs[i]'(by omega) := by
        intro i hi
        exact hdom (i+1) (by simp;omega)
      have hzx : x≤z := hdom 0 (by simp)
      have hb : (z-x)+∑ i : Fin xt.length,(zs[i.val]'(by omega)-xt[i.val])≤budget := by
        have hh := hbudget
        change (∑ i : Fin (xt.length+1), ((z::zs)[i.val]'(by simp at hlen ⊢;omega)-(x::xt)[i.val]'(by have := i.isLt; simp; omega)))≤budget at hh
        rw [Fin.sum_univ_succ] at hh
        simpa [List.getElem_cons_succ] using hh
      have hx : x=prev+1∨x=prev+2 := by
        obtain ⟨h1,h2,_⟩ := hg
        omega
      have hmem := ih xt x (budget-(z-x)) hg.2.2 hlen' hdom' (by omega)
      unfold budgetWalk
      apply List.mem_flatMap.mpr
      refine ⟨x,?_,List.mem_map.mpr ⟨xt,hmem,rfl⟩⟩
      simp [hx,hzx]; omega

def minTail (a b k : Nat) : List Nat :=
  (List.range k).map (fun i=>sizeExtreme false a b (k+1) (i+1))

theorem budget_fixture_6_28 (ys : List Nat)
    (hp : ∀ d∈6::ys,0<d) (hg : smallGaps (6::ys))
    (hm : (6::ys).getLast (by simp)=28)
    (hn : ys.length=14) (he : unitSum (6::ys)=1) : False := by
  have hbud := anchor_min_displacement_budget 6 28 ys (by decide) hp hg hm
  have hsum : ∑ i : Fin (6::ys).length,(sizeExtreme false 6 28 (6::ys).length i.val-(6::ys)[i.val]:Nat) ≤ 2 := by
    by_contra hh
    have hge : (3:ℚ)≤((∑ i : Fin (6::ys).length,(sizeExtreme false 6 28 (6::ys).length i.val-(6::ys)[i.val]:Nat)):Nat) := by
      exact_mod_cast (show 3≤∑ i : Fin (6::ys).length,(sizeExtreme false 6 28 (6::ys).length i.val-(6::ys)[i.val]:Nat) by omega)
    rw [he] at hbud
    have hv : sizeMinMass 6 28 (6::ys).length=sizeMinMass 6 28 15 := by simp [hn]
    rw [hv] at hbud
    have hnum : 1<sizeMinMass 6 28 15+3/((27:ℚ)*26) := by decide +kernel
    have hge' : (3:ℚ)≤∑ i : Fin (6::ys).length, ((sizeExtreme false 6 28 (6::ys).length i.val-(6::ys)[i.val]:Nat):ℚ) := by exact_mod_cast hge
    norm_num at hbud hge'
    linarith
  have hl : (minTail 6 28 14).length=ys.length := by simp [minTail,hn]
  have hdom : ∀ i (hi : i<ys.length), ys[i]≤(minTail 6 28 14)[i]'(by omega) := by
    intro i hi
    have h1 := gap_index_distance (6::ys) hg 0 (i+1) (by omega) (by simp;omega)
    have h2 := gap_index_distance (6::ys) hg (i+1) ys.length (by omega) (by simp)
    have hlast : (6::ys)[ys.length]'(by simp)=28 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=6::ys) (by simp)
      simpa using hh.trans hm
    rw [hlast] at h2
    simp [List.getElem_cons_succ] at h1 h2
    simp [minTail,sizeExtreme]
    omega
  have htail : ∑ i : Fin ys.length, ((minTail 6 28 14)[i.val]'(by omega)-ys[i.val])≤2 := by
    change (∑ i : Fin (ys.length+1), (sizeExtreme false 6 28 (ys.length+1) i.val-(6::ys)[i.val]'(by have := i.isLt; simp; omega)))≤2 at hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ] at hsum
    have hf : ∀ i : Fin ys.length, (minTail 6 28 14)[i.val]'(by omega)=sizeExtreme false 6 28 (ys.length+1) (i.val+1) := by
      intro i
      simp [minTail,hn]
    simp_rw [hf]
    omega
  have hmem := budgetWalk_complete (minTail 6 28 14) ys 6 2 hg hl hdom htail
  have hcheck : ∀ zs∈budgetWalk (minTail 6 28 14) 6 2, (6::zs).getLast (by simp)=28 → unitSum (6::zs)≠1 := by decide +kernel
  exact hcheck ys hmem hm he
#print axioms budgetWalk_complete
#print axioms budget_fixture_6_28
end Erdos287
