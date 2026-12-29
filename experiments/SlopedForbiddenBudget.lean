import ForbiddenPairBudget
open scoped BigOperators
namespace Erdos287
/-- Count only previously reserved sites that lie on the relevant
multiplication slope. This can be far smaller than the total reserved set. -/
theorem multiplier_forbidden_divisible_card (E S :Finset ℕ) (a:ℕ) (ha:0<a):
    (E.filter (fun s=>a*s∈S)).card≤(S.filter (fun x=>a∣x)).card := by
  classical
  let T:=E.filter (fun s=>a*s∈S)
  have hinj:Function.Injective (fun s:ℕ=>a*s):=fun x y h=>Nat.eq_of_mul_eq_mul_left ha h
  have hsub:T.image (fun s=>a*s)⊆S.filter (fun x=>a∣x):=by
    intro x hx
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).2,dvd_mul_right a s⟩
  rw [←Finset.card_image_of_injective T hinj]
  exact Finset.card_le_card hsub

theorem multiplier_neighbor_forbidden_card (E S :Finset ℕ) (a:ℕ) (ha:0<a):
    (E.filter (fun s=>a*s+1∈S)).card≤(S.filter (fun x=>a∣x-1)).card := by
  classical
  let T:=E.filter (fun s=>a*s+1∈S)
  have hinj:Function.Injective (fun s:ℕ=>a*s+1):=by
    intro x y h
    change a*x+1=a*y+1 at h
    exact Nat.eq_of_mul_eq_mul_left ha (by omega)
  have hsub:T.image (fun s=>a*s+1)⊆S.filter (fun x=>a∣x-1):=by
    intro x hx
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).2,by simp⟩
  rw [←Finset.card_image_of_injective T hinj]
  exact Finset.card_le_card hsub

theorem multiplier_prev_neighbor_forbidden_card (E S :Finset ℕ) (a:ℕ) (ha:0<a)
    (hE:∀ s∈E,0<s):
    (E.filter (fun s=>a*s-1∈S)).card≤(S.filter (fun x=>a∣x+1)).card := by
  classical
  let T:=E.filter (fun s=>a*s-1∈S)
  have hinj:Set.InjOn (fun s:ℕ=>a*s-1) ↑T:=by
    intro x hx y hy h
    change a*x-1=a*y-1 at h
    have hx0:0<x:=hE x (Finset.mem_filter.mp hx).1
    have hy0:0<y:=hE y (Finset.mem_filter.mp hy).1
    have hax:0<a*x:=Nat.mul_pos ha hx0
    have hay:0<a*y:=Nat.mul_pos ha hy0
    exact Nat.eq_of_mul_eq_mul_left ha (by omega)
  have hsub:T.image (fun s=>a*s-1)⊆S.filter (fun x=>a∣x+1):=by
    intro x hx
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hx
    have hpos:0<a*s:=Nat.mul_pos ha (hE s (Finset.mem_filter.mp hs).1)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).2,by rw [show a*s-1+1=a*s by omega];exact dvd_mul_right a s⟩
  rw [←Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub
#print axioms multiplier_forbidden_divisible_card
#print axioms multiplier_neighbor_forbidden_card
#print axioms multiplier_prev_neighbor_forbidden_card
end Erdos287
