import PengWidth64Strict
open scoped BigOperators
namespace Erdos287
/-- A tight power-width template at any k≥6 would contain a
scaled tight eight-label template. Thus the obstruction at
width 64 propagates to every larger power of two. -/
theorem peng_power_width_strict (A:Finset ℕ) (u k:ℕ)
    (hu:0<u) (hk:6≤k) (hmax:∀ a∈A,a≤2^k)
    (hcard:k+2≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):False := by
  classical
  obtain ⟨h0,hK,huK⟩:=peng_power_width_forces_endpoints A u k hu hmax hcard hdiv
  have hlow:=peng_power_width_low_colors A u k hu hmax hcard hdiv
  let q:ℕ:=2^(k-6)
  have hq:0<q:=by dsimp [q];positivity
  have hKq:2^k=q*64:=by
    dsimp [q]
    rw [←show k-6+6=k by omega,Nat.pow_add]
    norm_num
  let B:=A.filter (fun a=>q∣a)
  let C:=B.image (fun a=>a/q)
  have huq:q∣u:=(Nat.pow_dvd_pow 2 (by omega : k-6≤k)).trans huK
  have hB (a:ℕ) (ha:a∈A) (hv:k-6≤(u+a).factorization 2):a∈B:=by
    have hda:q∣u+a:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+a≠0)).mpr hv
    refine Finset.mem_filter.mpr ⟨ha,?_⟩
    simpa using Nat.dvd_sub hda huq
  let D:=B.filter (fun a=> (u+a).factorization 2<k)
  let f:=fun a:ℕ=>(u+a).factorization 2
  have hcover:Finset.Ico (k-6) k⊆D.image f:=by
    intro c hc
    obtain ⟨hcl,hch⟩:=Finset.mem_Ico.mp hc
    obtain ⟨a,ha,hv⟩:=hlow c hch
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨hB a ha (by omega),by omega⟩,hv⟩
  have hdcard:6≤D.card:=by
    have h:=Finset.card_le_card hcover
    rw [Nat.card_Ico] at h
    have h1: k-(k-6)=6:=by omega
    rw [h1] at h
    exact h.trans Finset.card_image_le
  have h0B:0∈B:=Finset.mem_filter.mpr ⟨h0,dvd_zero _⟩
  have hKB:2^k∈B:=Finset.mem_filter.mpr ⟨hK,Nat.pow_dvd_pow 2 (by omega)⟩
  have h0D:0∉D:=by
    intro hh
    have hv:=(Finset.mem_filter.mp hh).2
    have h:= (Nat.prime_two.pow_dvd_iff_le_factorization hu.ne').mp huK
    simp at hv
    omega
  have hKD:2^k∉D:=by
    intro hh
    have hv:=(Finset.mem_filter.mp hh).2
    have h:= (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+2^k≠0)).mp (dvd_add huK (dvd_refl _))
    omega
  have hBcard:8≤B.card:=by
    have hsub:insert 0 (insert (2^k) D)⊆B:=
      Finset.insert_subset_iff.mpr ⟨h0B,Finset.insert_subset_iff.mpr ⟨hKB,Finset.filter_subset _ _⟩⟩
    have hc:=Finset.card_le_card hsub
    have h0':0∉insert (2^k) D:=by simp [h0D,show (0:ℕ)≠2^k by positivity]
    rw [Finset.card_insert_of_notMem h0',Finset.card_insert_of_notMem hKD] at hc
    omega
  have hi:Set.InjOn (fun a:ℕ=>a/q) B:=by
    intro a ha b hb he
    change a/q=b/q at he
    have ha':a/q*q=a:=Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
    have hb':b/q*q=b:=Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
    rw [he,hb'] at ha'
    exact ha'.symm
  have hCcard:8≤C.card:=by rwa [Finset.card_image_of_injOn hi]
  have hCmax:∀ c∈C,c≤64:=by
    intro c hc
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hc
    have haA: a∈A:=(Finset.mem_filter.mp ha).1
    have hm:=hmax a haA
    rw [hKq] at hm
    exact (Nat.div_le_iff_le_mul_add_pred hq).mpr (by rw [mul_comm];omega)
  have hCdiv:∀ a∈C,∀ b∈C,a<b→b-a∣u/q+a:=by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
    have hxa:x=q*(x/q):=by rw [mul_comm,Nat.div_mul_cancel (Finset.mem_filter.mp hx).2]
    have hya:y=q*(y/q):=by rw [mul_comm,Nat.div_mul_cancel (Finset.mem_filter.mp hy).2]
    have hua:u=q*(u/q):=by rw [mul_comm,Nat.div_mul_cancel huq]
    have hxy:x<y:=by
      calc
        x=q*(x/q):=hxa
        _<q*(y/q):=Nat.mul_lt_mul_of_pos_left hab hq
        _=y:=hya.symm
    have h:=hdiv x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    conv at h => lhs; rw [hxa,hya,←Nat.mul_sub_left_distrib]
    conv at h => rhs; rw [hua,hxa,←Nat.mul_add]
    exact Nat.dvd_of_mul_dvd_mul_left hq h
  have hupos:0<u/q:=Nat.div_pos (Nat.le_of_dvd hu huq) hq
  exact peng_width64_no_eight C (u/q) hupos hCmax hCcard hCdiv
#print axioms peng_power_width_strict
end Erdos287
