import CompactFreeLayerLift
open scoped BigOperators
namespace Erdos287.FreeLayerLift
/-- A full top-power block supplies p-1 distinct sites of every lower valuation. -/
theorem full_block_layer (p E j a M k:ℕ) (hp:p.Prime) (hj:j<E)
    (ha:a≤p^E*k) (hM:p^E*(k+1)≤M) :
    p-1≤((Finset.Icc a M).filter (fun d=>0<d∧d.factorization p=j)).card := by
  classical
  let f:=fun r:ℕ=>p^E*k+p^j*r
  let C:=Finset.Icc 1 (p-1)
  have hpos:0<p^j:=pow_pos hp.pos _
  have hinj:Set.InjOn f C:=by
    intro r hr t ht he
    dsimp [f] at he
    exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel he)
  have hsub:C.image f⊆(Finset.Icc a M).filter (fun d=>0<d∧d.factorization p=j):=by
    intro d hd
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨hr1,hr2⟩:=Finset.mem_Icc.mp hr
    have hrp:r<p:=by omega
    have hpow:p^(j+1)≤p^E:=Nat.pow_le_pow_right hp.one_lt.le (by omega)
    have hlt:p^j*r<p^E:=lt_of_lt_of_le
      (by rw [pow_succ];exact Nat.mul_lt_mul_of_pos_left hrp hpos) hpow
    have hf0:0<f r:=by dsimp [f];positivity
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,hf0,?_⟩
    · dsimp [f];omega
    · dsimp [f]; rw [Nat.mul_succ] at hM;omega
    have hE:E=j+(E-j):=by omega
    have hsplit:f r=p^j*(p^(E-j)*k+r):=by
      dsimp [f]
      nth_rewrite 1 [hE]
      rw [pow_add]
      ring
    have hco:¬p∣p^(E-j)*k+r:=by
      intro hh
      have hd:p∣p^(E-j)*k:=dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact (not_le_of_gt hrp) (Nat.le_of_dvd hr1 ((Nat.dvd_add_iff_right hd).mpr hh))
    rw [hsplit,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by positivity),Finsupp.add_apply,
      Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hco,add_zero]
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  simpa [C,Nat.card_Icc] using hc
#print axioms full_block_layer

/-- An interval containing a complete top-power block has full
single-prime digit extension from every numerator divisible by p. -/
theorem block_free_lift (D p e a M k:ℕ) (hp:p.Prime) (hD:0<D)
    (hv:D.factorization p=e+1)
    (ha:a≤p^(e+1)*k) (hM:p^(e+1)*(k+1)≤M)
    (hdiv:∀ d∈Finset.Icc a M,0<d→d∣D)
    (N:ℤ) (hN:(p:ℤ)∣N) :
    ∃ S⊆Finset.Icc a M,
      (∀ d∈S,d.factorization p<e+1)∧
      (p:ℤ)^(e+1)∣N+∑ d∈S,((D/d:ℕ):ℤ) := by
  let R:=fun i=>(Finset.Icc a M).filter (fun d=>0<d∧d.factorization p=e-i)
  have hR:∀ i<e,∀ d∈R i,0<d∧d∣D∧d.factorization p=e-i:=by
    intro i hi d hd
    obtain ⟨hI,hp,hv⟩:=Finset.mem_filter.mp hd
    exact ⟨hp,hdiv d hI hp,hv⟩
  have hcard:∀ i<e,p≤(R i).card+1:=by
    intro i hi
    have h:=full_block_layer p (e+1) (e-i) a M k hp (by omega) ha hM
    change p-1≤(R i).card at h
    omega
  obtain ⟨S,hS,h⟩:=actual_free_layers D p e hp hD hv R N hN hcard hR
  refine ⟨S,?_,?_,h⟩
  · intro n hn
    obtain ⟨i,hi,hr⟩:=Finset.mem_biUnion.mp (hS hn)
    exact (Finset.mem_filter.mp hr).1
  · intro n hn
    obtain ⟨i,hi,hr⟩:=Finset.mem_biUnion.mp (hS hn)
    have hv: n.factorization p=e-i:=(Finset.mem_filter.mp hr).2.2
    omega
#print axioms block_free_lift
end Erdos287.FreeLayerLift
