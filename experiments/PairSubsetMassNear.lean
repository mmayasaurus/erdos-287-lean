import SparseReserveFineMass
open scoped BigOperators
namespace Erdos287
theorem pair_subset_mass_near (E:Finset (ℕ×ℕ)) (w:ℕ×ℕ→ℚ) (T e:ℚ)
    (he0:0≤e) (hlo:0≤T) (hb:∀ q∈E,0≤w q∧w q≤e)
    (hhi:T≤∑ q∈E,w q):
    ∃ F⊆E,0≤T-(∑ q∈F,w q)∧T-(∑ q∈F,w q)≤e := by
  classical
  let f:ℕ×ℕ→ℕ:=fun q=>Nat.pair q.1 q.2
  have hinj:Function.Injective f:=by intro x y h;have hh:=congrArg Nat.unpair h; simpa [f] using hh
  let g:ℕ→ℚ:=fun n=>w (Nat.unpair n)
  have hg':∀ q,g (f q)=w q:=by intro q;cases q;simp [g,f]
  have hfull:(∑ d∈E.image f,g d)=∑ q∈E,w q:=by rw [Finset.sum_image hinj.injOn];exact Finset.sum_congr rfl (fun q hq=>hg' q)
  obtain ⟨U,hU,hu1,hu2⟩:=subset_mass_near (E.image f) g T e he0 hlo (fun d hd=>by
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
    rw [hg']
    exact hb q hq) (by rw [hfull];exact hhi)
  let F:=E.filter (fun q=>f q∈U)
  have hf:F.image f=U:=by
    ext d
    constructor
    · intro hd
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp hq).2
    · intro hd
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (hU hd)
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hd⟩,rfl⟩
  have he:∑ q∈F,w q=∑ d∈U,g d:=by rw [←hf,Finset.sum_image hinj.injOn];exact Finset.sum_congr rfl (fun q hq=>(hg' q).symm)
  exact ⟨F,Finset.filter_subset _ _,by rwa [he],by rwa [he]⟩
#print axioms pair_subset_mass_near
end Erdos287
