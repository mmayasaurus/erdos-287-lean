import CompactShiftedEndpointLog
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- On arbitrarily large scales a finite collection of prime rows
has completely separated maximal-power carrier sets, with an
explicit polynomial-sized block of geometric endpoint candidates. -/
theorem separated_shifted_endpoints (I:Finset ℕ) (H B₀ C m:ℕ)
    (hH:2≤H) (hP:∀ p∈I,p.Prime∧2*p≤H)
    (hm:∑ t∈I.product I,2*(t.1-1)*(t.2-1)<m)
    (hB:0<B₀) (hC:C≤B₀) (hbig:∀ p∈I,∀ q∈I,p≠q→q^(m*H)+1<p^(Nat.log p (B₀+C)))
    (hsmall:H≤B₀):
    ∃ i<m,∀ d∈I.biUnion (oddTopTrim 1 (B₀*H^i+C)),d+1∉I.biUnion (oddTopTrim 1 (B₀*H^i+C)) := by
  let E:=fun p=>Nat.log p (B₀+C)
  let a:=fun p i=>Nat.log p (B₀*H^i+C)-E p
  have hblock:∀ p∈I,(∀ i<m,a p i≤m*H) ∧ Set.InjOn (a p) (↑(Finset.range m):Set ℕ) ∧
    ∀ i<m,Nat.log p (B₀*H^i+C)=E p+a p i:=by
    intro p hp
    exact shifted_endpoint_log_block H B₀ C m p hH hB hC (hP p hp).1.two_le (hP p hp).2
  obtain ⟨i,hi,havoid⟩:=finite_top_trim_contact_avoid I m (m*H) E a (fun p hp=>(hP p hp).1)
    hbig (fun p hp=>(hblock p hp).1) (fun p hp=>(hblock p hp).2.1) hm
  refine ⟨i,hi,?_⟩
  intro d hd hn
  let B:=B₀*H^i+C
  have hB0:B₀≤B:=by
    have hh:=Nat.mul_le_mul_left B₀ (Nat.one_le_pow i H (by omega))
    dsimp [B];omega
  obtain ⟨p,hp,hpd⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨q,hq,hqd⟩:=Finset.mem_biUnion.mp hn
  obtain ⟨k,hk,hkp,hdk⟩:=odd_top_trim_cofactor 1 B p d (hP p hp).1 (by decide) hpd
  obtain ⟨l,hl,hlq,hdl⟩:=odd_top_trim_cofactor 1 B q (d+1) (hP q hq).1 (by decide) hqd
  by_cases hpq:p=q
  · subst q
    have he:0<Nat.log p B:=Nat.log_pos (hP p hp).1.one_lt ((show p≤H by have :=(hP p hp).2;omega).trans (hsmall.trans hB0))
    change d∈oddTopTrim 1 B p at hpd
    change d+1∈oddTopTrim 1 B p at hqd
    have hp0:p∣d:=dvd_trans (dvd_pow_self p (show Nat.log p B≠0 from he.ne')) (Finset.mem_filter.mp hpd).2
    have hp1:p∣d+1:=dvd_trans (dvd_pow_self p (show Nat.log p B≠0 from he.ne')) (Finset.mem_filter.mp hqd).2
    have h0:=Nat.mod_eq_zero_of_dvd hp0
    have h1:=Nat.mod_eq_zero_of_dvd hp1
    have hprime:1<p:=(hP p hp).1.one_lt
    rw [Nat.add_mod,h0,zero_add,Nat.mod_eq_of_lt hprime,Nat.mod_eq_of_lt hprime] at h1
    omega
  · have hk':k∈Finset.Icc 1 (p-1):=Finset.mem_Icc.mpr ⟨hk,by omega⟩
    have hl':l∈Finset.Icc 1 (q-1):=Finset.mem_Icc.mpr ⟨hl,by omega⟩
    have hq' := (havoid p hp q hq hpq k hk' l hl').2
    have h1: (d:ℤ)=(k:ℤ)*p^(E p+a p i):=by
      rw [←(hblock p hp).2.2 i hi]
      exact_mod_cast (hdk.trans (Nat.mul_comm _ _))
    have h2: (d:ℤ)+1=(l:ℤ)*q^(E q+a q i):=by
      rw [←(hblock q hq).2.2 i hi]
      exact_mod_cast (hdl.trans (Nat.mul_comm _ _))
    apply hq'
    linarith
#print axioms separated_shifted_endpoints
end Erdos287.FreeLayerLift
