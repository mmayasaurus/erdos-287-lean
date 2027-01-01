import PengWidth119Strict
namespace Erdos287
set_option maxHeartbeats 0
/-- Scaling the exact eight-label width obstruction gives a
uniform improved lower bound for every larger complete template. -/
theorem peng_width_scaled120 (A:Finset ℕ) (u H:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤H) (hcard:8≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):
    120*2^(A.card-8)≤H := by
  classical
  let k:=A.card-8
  let q:ℕ:=2^k
  have hq:0<q:=by dsimp [q];positivity
  let f:=fun a:ℕ=>(u+a).factorization 2
  let B:=A.filter (fun a=>k≤f a)
  let L:=A.filter (fun a=>f a<k)
  have hpart:L∪B=A:=by
    ext a
    simp only [L,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro ha
      by_cases h:f a<k
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨ha,by omega⟩
  have hd:Disjoint L B:=Finset.disjoint_left.mpr (fun a hl hb=>by
    have h1:f a<k:=(Finset.mem_filter.mp hl).2
    have h2:k≤f a:=(Finset.mem_filter.mp hb).2
    omega)
  have hfi:Set.InjOn f L:=by
    intro a ha b hb he
    have haA:a∈A:=(Finset.mem_filter.mp ha).1
    have hbA:b∈A:=(Finset.mem_filter.mp hb).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab|hba
    · exact peng_distinct_dyadic_levels (u+a) (u+b) (by omega) (by omega)
        (by rw [show u+b-(u+a)=b-a by omega];exact hdiv a haA b hbA hab) he
    · exact peng_distinct_dyadic_levels (u+b) (u+a) (by omega) (by omega)
        (by rw [show u+a-(u+b)=a-b by omega];exact hdiv b hbA a haA hba) he.symm
  have hsub:L.image f⊆Finset.range k:=by
    intro n hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  have hL:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hfi,Finset.card_range] at hL
  have hCards:=Finset.card_union_of_disjoint hd
  rw [hpart] at hCards
  have hB:8≤B.card:=by dsimp [k] at hL;omega
  have hn:B.Nonempty:=Finset.card_pos.mp (by omega)
  let m:=B.min' hn
  have hm:m∈B:=Finset.min'_mem _ _
  have hmin:∀ a∈B,m≤a:=fun a ha=>Finset.min'_le _ _ ha
  have huD:q∣u+m:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega:u+m≠0)).mpr (Finset.mem_filter.mp hm).2
  have hdif (a:ℕ) (ha:a∈B):q∣a-m:=by
    have hda:q∣u+a:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega:u+a≠0)).mpr (Finset.mem_filter.mp ha).2
    rw [show a-m=(u+a)-(u+m) by omega]
    exact Nat.dvd_sub hda huD
  let C:=B.image (fun a=>(a-m)/q)
  have heq (a:ℕ) (ha:a∈B):a=m+q*((a-m)/q):=by
    have hle:=hmin a ha
    have h:=Nat.div_mul_cancel (hdif a ha)
    rw [mul_comm] at h
    omega
  have hi:Set.InjOn (fun a:ℕ=>(a-m)/q) B:=by
    intro a ha b hb he
    change (a-m)/q=(b-m)/q at he
    rw [heq a ha,heq b hb,he]
  have hC:8≤C.card:=by rwa [Finset.card_image_of_injOn hi]
  by_contra hh
  have hH:H<120*q:=by dsimp [q,k];omega
  have hCmax:∀ a∈C,a≤119:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    have hxmax:=hmax x (Finset.mem_filter.mp hx).1
    have hc:(x-m)/q<120:=(Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    omega
  have hU:u+m=q*((u+m)/q):=by rw [mul_comm,Nat.div_mul_cancel huD]
  have hUpos:0<(u+m)/q:=Nat.div_pos (Nat.le_of_dvd (by omega) huD) hq
  have hCdiv:∀ a∈C,∀ b∈C,a<b→b-a∣(u+m)/q+a:=by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
    have hxy:x<y:=by
      rw [heq x hx,heq y hy]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hab hq) _
    have h:=hdiv x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    have hl:y-x=q*((y-m)/q-(x-m)/q):=by
      rw [Nat.mul_sub_left_distrib]
      have hx':=heq x hx
      have hy':=heq y hy
      omega
    have hr:u+x=q*((u+m)/q+(x-m)/q):=by
      rw [Nat.mul_add]
      have hx':=heq x hx
      omega
    rw [hl,hr] at h
    exact Nat.dvd_of_mul_dvd_mul_left hq h
  exact peng_width119_no_eight C ((u+m)/q) hUpos hCmax hC hCdiv
#print axioms peng_width_scaled120
end Erdos287
