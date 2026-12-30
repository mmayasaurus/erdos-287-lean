import CompactUnalignedWholeRow
import TerminalTopRowCoverage
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

def oddTopTrim (A B p:ℕ):Finset ℕ :=
  (Finset.Icc A B).filter (fun d=>p^(Nat.log p B)∣d)

theorem odd_top_trim_cofactor (A B p d:ℕ) (hp:p.Prime) (hA:0<A)
    (hd:d∈oddTopTrim A B p):
    ∃ k,0<k∧k<p∧d=p^(Nat.log p B)*k := by
  obtain ⟨hI,hdiv⟩:=Finset.mem_filter.mp hd
  obtain ⟨k,hk⟩:=hdiv
  have hi:=Finset.mem_Icc.mp hI
  have ht:0<p^(Nat.log p B):=pow_pos hp.pos _
  have hlt:B<p^(Nat.log p B+1):=Nat.lt_pow_succ_log_self hp.one_lt B
  refine ⟨k,?_,?_,hk⟩
  · by_contra! h
    have hz:k=0:=by omega
    simp [hz] at hk
    omega
  · by_contra! h
    have hh:=Nat.mul_le_mul_left (p^(Nat.log p B)) h
    rw [pow_succ] at hlt
    omega

/-- When the smaller prime power is 1 modulo the larger prime,
the only possible neighboring top carriers have cofactor 1 on
the smaller prime and lie immediately to its left. -/
theorem odd_top_contact_congruence (p q e f k l:ℕ) (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hf:0<f) (hk:0<k) (hkp:k<p)
    (hphase: p^e % q=1)
    (hcontact:p^e*k+1=q^f*l∨q^f*l+1=p^e*k):
    k=1∧q^f*l+1=p^e*k := by
  have hqdiv:q∣q^f*l:=dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
  have hqmod:q^f*l%q=0:=Nat.mod_eq_zero_of_dvd hqdiv
  have hkq:k<q:=hkp.trans hpq
  have hmul:p^e*k%q=k:=by
    rw [Nat.mul_mod,hphase,Nat.mod_eq_of_lt hkq,one_mul,Nat.mod_eq_of_lt hkq]
  rcases hcontact with h|h
  · have :=congrArg (fun n:ℕ=>n%q) h
    rw [Nat.add_mod,hmul,hqmod,Nat.mod_eq_of_lt hq.one_lt] at this
    rw [Nat.mod_eq_of_lt (by omega:k+1<q)] at this
    omega
  · have h' :=congrArg (fun n:ℕ=>n%q) h
    rw [Nat.add_mod,hqmod,hmul,zero_add,Nat.mod_eq_of_lt hq.one_lt,Nat.mod_eq_of_lt hq.one_lt] at h'
    exact ⟨h'.symm,h⟩

theorem odd_top_trim_disjoint_neighbors (A B:ℕ) (I:Finset ℕ)
    (hA:0<A) (hI:∀ p∈I,p.Prime∧p≤B∧p^Nat.log p B<A)
    (hphase:∀ p∈I,∀ q∈I,p<q→p^(Nat.log p B)%q=1):
    ∀ d∈I.biUnion (oddTopTrim A B),d+1∉I.biUnion (oddTopTrim A B) := by
  intro d hd hn
  obtain ⟨p,hp,hpd⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨q,hq,hqn⟩:=Finset.mem_biUnion.mp hn
  obtain ⟨hp',hpB,hpA⟩:=hI p hp
  obtain ⟨hq',hqB,hqA⟩:=hI q hq
  obtain ⟨k,hk,hkp,hdk⟩:=odd_top_trim_cofactor A B p d hp' hA hpd
  obtain ⟨l,hl,hlq,hdl⟩:=odd_top_trim_cofactor A B q (d+1) hq' hA hqn
  have he:0<Nat.log p B:=Nat.log_pos hp'.one_lt hpB
  have hf:0<Nat.log q B:=Nat.log_pos hq'.one_lt hqB
  rcases lt_trichotomy p q with hh|rfl|hh
  · obtain ⟨hk1,_⟩:=odd_top_contact_congruence p q (Nat.log p B) (Nat.log q B) k l hp' hq' hh hf hk hkp (hphase p hp q hq hh) (Or.inl (by omega))
    have hA':A≤d:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hpd).1).1
    rw [hk1,mul_one] at hdk
    omega
  · have hp0:p∣d:=dvd_trans (dvd_pow_self p (by omega)) (Finset.mem_filter.mp hpd).2
    have hp1:p∣d+1:=dvd_trans (dvd_pow_self p (by omega)) (Finset.mem_filter.mp hqn).2
    have hone:p∣1:=by
      have h0:=Nat.mod_eq_zero_of_dvd hp0
      have h1:=Nat.mod_eq_zero_of_dvd hp1
      rw [Nat.add_mod,h0,zero_add,Nat.mod_eq_of_lt hp'.one_lt,Nat.mod_eq_of_lt hp'.one_lt] at h1
      omega
    exact hp'.not_dvd_one hone
  · obtain ⟨hl1,_⟩:=odd_top_contact_congruence q p (Nat.log q B) (Nat.log p B) l k hq' hp' hh he hl hlq (hphase q hq p hp hh) (Or.inr (by omega))
    have hA':A≤d+1:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hqn).1).1
    rw [hl1,mul_one] at hdl
    omega

#print axioms odd_top_trim_cofactor
#print axioms odd_top_contact_congruence
#print axioms odd_top_trim_disjoint_neighbors
end Erdos287.FreeLayerLift
