import CompactShiftedEndpointLogSharp
import CompactAllCofactorTrim
import CompactShiftedLargeJump
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- On arbitrarily large scales a finite collection of prime rows
has completely separated maximal-power carrier sets, with an
explicit polynomial-sized block of geometric endpoint candidates. -/
theorem separated_multi_shifted_endpoints_all_cofactor (I:Finset ℕ) (H B₀ C m X Y K:ℕ) (R:ℕ→ℕ)
    (hH:2≤H) (hP:∀ p∈I,p.Prime∧2*p*(K+1)≤H)
    (hm:(I.product I).card<m)
    (hB:0<B₀) (hC:C≤B₀) (hR:∀ p∈I,R p≤Nat.log p (B₀+C)) (hY:2*K*Y<X*X) (hK:∀ p∈I,p^R p≤K) (hL:∀ p∈I,X≤p^(Nat.log p (B₀+C)-R p+1)) (hU:∀ p∈I,∀ i<m,p^(Nat.log p (B₀*H^i+C)-R p+1)≤Y)
    (hsmall:H≤B₀):
    ∃ i<m,∀ d∈I.biUnion (fun p=>multiTopTrim 1 (B₀*H^i+C) p (R p)),d+1∉I.biUnion (fun p=>multiTopTrim 1 (B₀*H^i+C) p (R p)) := by
  let E:=fun p=>Nat.log p (B₀+C)-R p+1
  let a:=fun p i=>Nat.log p (B₀*H^i+C)-Nat.log p (B₀+C)
  have hblock:∀ p∈I,(∀ i<m,a p i≤m*(Nat.log 2 H+1)) ∧ Set.InjOn (a p) (↑(Finset.range m):Set ℕ) ∧
    ∀ i<m,Nat.log p (B₀*H^i+C)-R p+1=E p+a p i:=by
    intro p hp
    obtain ⟨h1,h2,h3⟩:=shifted_endpoint_log_block_sharp H B₀ C m p hH hB hC (hP p hp).1.two_le (by have :=(hP p hp).2; nlinarith : 2*p≤H)
    refine ⟨h1,h2,?_⟩
    intro i hi
    have hh:=h3 i hi
    have hr:=hR p hp
    change Nat.log p (B₀*H^i+C)=Nat.log p (B₀+C)+(Nat.log p (B₀*H^i+C)-Nat.log p (B₀+C)) at hh
    dsimp [E,a]
    omega
  obtain ⟨i,hi,havoid⟩:=finite_multi_trim_contact_avoid_all_cofactor I m X Y K E R a (fun p hp=>(hP p hp).1)
    hY hK (by intro p hp i hi; exact (hL p hp).trans (Nat.pow_le_pow_right (hP p hp).1.pos (by dsimp [E];omega)))
    (by intro p hp i hi; rw [←(hblock p hp).2.2 i hi]; exact hU p hp i hi) (by
      intro p hp i hi j hj hij
      have hh:=shifted_endpoint_large_jump H B₀ C p K i j hH hB hC (hP p hp).1.two_le (hP p hp).2 hij
      have hi' := (hblock p hp).2.2 i hi
      have hj' := (hblock p hp).2.2 j hj
      have hmono:∀ w:ℕ,Nat.log p (B₀+C)≤Nat.log p (B₀*H^w+C):=by
        intro w
        apply Nat.log_mono_right
        have h:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow w H (by omega))
        omega
      have heq:a p j-a p i=Nat.log p (B₀*H^j+C)-Nat.log p (B₀*H^i+C):=by
        dsimp [a]
        have :=hmono i
        have :=hmono j
        omega
      refine ⟨by rw [heq];exact hh.1,?_⟩
      dsimp [a]
      have :=hmono i
      have :=hmono j
      have hh' :=hh.2
      omega) hm
  refine ⟨i,hi,?_⟩
  intro d hd hn
  let B:=B₀*H^i+C
  have hB0:B₀≤B:=by
    have hh:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow i H (by omega))
    dsimp [B];omega
  obtain ⟨p,hp,hpd⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨q,hq,hqd⟩:=Finset.mem_biUnion.mp hn
  have hRp:R p≤Nat.log p B:=by
    have hh:=Nat.log_mono_right (show B₀+C≤B by dsimp [B];have hh:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow i H (by omega));omega) (b:=p)
    exact (hR p hp).trans hh
  have hRq:R q≤Nat.log q B:=by
    have hh:=Nat.log_mono_right (show B₀+C≤B by dsimp [B];have hh:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow i H (by omega));omega) (b:=q)
    exact (hR q hq).trans hh
  obtain ⟨k,hk,hkp,hdk⟩:=multi_top_trim_cofactor 1 B p (R p) d (hP p hp).1 (by decide) hRp hpd
  obtain ⟨l,hl,hlq,hdl⟩:=multi_top_trim_cofactor 1 B q (R q) (d+1) (hP q hq).1 (by decide) hRq hqd
  by_cases hpq:p=q
  · subst q
    have he:0<Nat.log p B:=Nat.log_pos (hP p hp).1.one_lt ((show p≤H by have :=(hP p hp).2;nlinarith).trans (hsmall.trans hB0))
    change d∈multiTopTrim 1 B p (R p) at hpd
    change d+1∈multiTopTrim 1 B p (R p) at hqd
    have hp0:p∣d:=dvd_trans (dvd_pow_self p (show Nat.log p B-R p+1≠0 from by omega)) (Finset.mem_filter.mp hpd).2
    have hp1:p∣d+1:=dvd_trans (dvd_pow_self p (show Nat.log p B-R p+1≠0 from by omega)) (Finset.mem_filter.mp hqd).2
    have h0:=Nat.mod_eq_zero_of_dvd hp0
    have h1:=Nat.mod_eq_zero_of_dvd hp1
    have hprime:1<p:=(hP p hp).1.one_lt
    rw [Nat.add_mod,h0,zero_add,Nat.mod_eq_of_lt hprime,Nat.mod_eq_of_lt hprime] at h1
    omega
  · have hk':k∈Finset.Icc 1 (p^R p-1):=Finset.mem_Icc.mpr ⟨hk,by omega⟩
    have hl':l∈Finset.Icc 1 (q^R q-1):=Finset.mem_Icc.mpr ⟨hl,by omega⟩
    have hq' := (havoid p hp q hq hpq k hk' l hl').2
    have h1: (d:ℤ)=(k:ℤ)*p^(E p+a p i):=by
      rw [←(hblock p hp).2.2 i hi]
      exact_mod_cast (hdk.trans (Nat.mul_comm _ _))
    have h2: (d:ℤ)+1=(l:ℤ)*q^(E q+a q i):=by
      rw [←(hblock q hq).2.2 i hi]
      exact_mod_cast (hdl.trans (Nat.mul_comm _ _))
    apply hq'
    linarith
#print axioms separated_multi_shifted_endpoints_all_cofactor
end Erdos287.FreeLayerLift
