module
public import AnchorBudgetFixture
public import RequestBitset
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- A table for each suffix, indexed by total remaining budget and
current displacement from the reference path. A bit stores a possible
sum residue. The endpoint is enforced in the empty suffix. -/
def budgetResidueBits (m D endpoint : Nat) : List Nat → Nat → Nat → Nat
  | [],prev,_ => if prev=endpoint then 1 else 0
  | z::zs,prev,budget =>
    ([prev+1,prev+2].filter (fun x=>x≤z ∧ z-x≤budget)).foldl
      (fun acc x=>acc ||| rotateResidues m (D/x) (budgetResidueBits m D endpoint zs x (budget-(z-x)))) 0

theorem budget_bits_fold_mem (m D e : Nat) (zs : List Nat) (z B : Nat)
    (L : List Nat) (x v acc : Nat) (hx : x∈L)
    (hv : (rotateResidues m (D/x) (budgetResidueBits m D e zs x (B-(z-x)))).testBit v=true) :
    ((L.foldl (fun acc x=>acc ||| rotateResidues m (D/x) (budgetResidueBits m D e zs x (B-(z-x)))) acc)).testBit v=true := by
  have keep (K : List Nat) (r : Nat) (hr : r.testBit v=true) :
      (K.foldl (fun acc x=>acc ||| rotateResidues m (D/x) (budgetResidueBits m D e zs x (B-(z-x)))) r).testBit v=true := by
    induction K generalizing r with
    | nil => exact hr
    | cons d ds ih =>
      apply ih
      simp [Nat.testBit_or,hr]
  induction L generalizing acc with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|hy
    · simp only [List.foldl_cons]
      apply keep
      simp [Nat.testBit_or,hv]
    · exact ih _ hy

theorem budgetResidueBits_complete (m D e : Nat) (hm : 0<m) (f xs : List Nat)
    (prev B : Nat) (hx : xs∈budgetWalk f prev B)
    (he : (prev::xs).getLast (by simp)=e) :
    (budgetResidueBits m D e f prev B).testBit ((xs.map (fun x=>D/x)).sum%m)=true := by
  induction f generalizing xs prev B with
  | nil =>
    simp [budgetWalk] at hx
    subst xs
    have hp : prev=e := by simpa using he
    simp [budgetResidueBits,hp,Nat.testBit_zero]
  | cons z zs ih =>
    rw [budgetWalk] at hx
    obtain ⟨x,hxm,hs⟩ := List.mem_flatMap.mp hx
    obtain ⟨xt,hxt,rfl⟩ := List.mem_map.mp hs
    have ht := ih xt x (B-(z-x)) hxt (by simpa using he)
    have hw := rotateResidues_complete m (D/x) _ _ hm (Nat.mod_lt _ hm) ht
    rw [Nat.add_mod_mod] at hw
    simp only [List.map_cons,List.sum_cons,budgetResidueBits]
    exact budget_bits_fold_mem m D e zs z B _ x _ 0 hxm hw

#print axioms budgetResidueBits_complete
end Erdos287

namespace Erdos287
/-- Bottom-up tabulation of the suffix recursion. No individual
denominator paths are constructed, and each state is evaluated once. -/
def budgetTable (m D e P B : Nat) : List Nat → Array (Array Nat)
  | [] => Array.ofFn (fun (p : Fin (P+1))=>Array.ofFn (fun (_ : Fin (B+1))=>if p.val=e then 1 else 0))
  | z::zs =>
    let T := budgetTable m D e P B zs
    Array.ofFn (fun (p : Fin (P+1))=>Array.ofFn (fun (b : Fin (B+1))=>
      ([p.val+1,p.val+2].filter (fun x=>x≤z ∧ z-x≤b.val)).foldl
        (fun acc x=>acc ||| rotateResidues m (D/x) ((T[x]?).getD #[])[b.val-(z-x)]!) 0))

theorem budgetTable_shape (m D e P B : Nat) (f : List Nat) :
    (budgetTable m D e P B f).size=P+1 ∧
      ∀ p (hp : p<(budgetTable m D e P B f).size), ((budgetTable m D e P B f)[p]).size=B+1 := by
  cases f <;> simp [budgetTable]

theorem budget_fold_congr (L : List Nat) (u v : Nat→Nat→Nat) (a : Nat)
    (h : ∀ r x, x∈L→u r x=v r x) : L.foldl u a=L.foldl v a := by
  induction L generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h a x (by simp)]
    exact ih _ (fun r y hy=>h r y (by simp [hy]))

theorem budgetTable_correct (m D e P B : Nat) (f : List Nat)
    (hf : ∀ z∈f,z≤P) (p b : Nat) (hp : p≤P) (hb : b≤B) :
    ((budgetTable m D e P B f)[p]!).getD b 0=budgetResidueBits m D e f p b := by
  induction f generalizing p b with
  | nil => simp [budgetTable,budgetResidueBits,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hp,hb]
  | cons z zs ih =>
    have hz := hf z (by simp)
    have hzs : ∀ x∈zs,x≤P := fun x hx=>hf x (by simp [hx])
    simp only [budgetTable,budgetResidueBits]
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hp,hb]
    apply budget_fold_congr
    intro acc x hmem
    have hxz : x≤z := by have hh := (List.mem_filter.mp hmem).2; simp at hh; omega
    have hx : x≤P := hxz.trans hz
    have hbx : b-(z-x)≤B := (Nat.sub_le _ _).trans hb
    have hshape := budgetTable_shape m D e P B zs
    have hidx : x<(budgetTable m D e P B zs).size := by omega
    have hrow := hshape.2 x hidx
    have hj := ih hzs x (b-(z-x)) hx hbx
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hidx,Option.getD_some] at hj
    rw [Array.getElem?_eq_getElem (by omega),Option.getD_some] at hj
    rw [Array.getElem?_eq_getElem hidx,Option.getD_some]
    rw [Array.getElem?_eq_getElem (by omega),Option.getD_some]
    rw [hj]

#print axioms budgetTable_correct
end Erdos287
