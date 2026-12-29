import CompactSparseOrdinal
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0

def ordinalPrimeReserve (L:ℕ):Set ℕ := {p | p.Prime ∧ L<p ∧ ordinalReserve (Nat.primeCounting' p)}

theorem ordinal_prime_count_lower (L p a b:ℕ)
    (ha:∀ j∈Finset.Ioc a b, L<Nat.nth Nat.Prime j ∧
      13*p≤100*Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j≤45*p/100)
    (hab:a≤b):
    b/ordinalStep b-a/ordinalStep b≤(reserveMenu (ordinalPrimeReserve L) p).card := by
  classical
  let T:Finset ℕ:=(Finset.Ioc a b).filter ordinalReserve
  have hsub:T.image (Nat.nth Nat.Prime)⊆reservePrimes (ordinalPrimeReserve L) p:=by
    intro q hq
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨hj1,hj2⟩:=Finset.mem_filter.mp hj
    obtain ⟨hl,hlo,hhi⟩:=ha j hj1
    unfold reservePrimes
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨hhi,Nat.prime_nth_prime j⟩,?_,hlo⟩
    exact ⟨Nat.prime_nth_prime _,hl,by simpa using hj2⟩
  have hc:(T.image (Nat.nth Nat.Prime)).card=T.card:=
    Finset.card_image_of_injOn (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn
  rw [reserveMenu_card]
  exact (ordinal_reserve_interval a b hab).trans (hc ▸ Finset.card_le_card hsub)

noncomputable def reserveUpTo (L b:ℕ):Finset ℕ := by
  classical
  exact (Nat.primesLE b).filter (fun p=>p∈ordinalPrimeReserve L)

theorem ordinal_prime_count_upper (L b a:ℕ):
    (reserveUpTo L b).card≤
      a+(Nat.primeCounting b/ordinalStep a+1) := by
  classical
  let T:Finset ℕ:=(Nat.primesLE b).filter (fun p=>p∈ordinalPrimeReserve L)
  have hsub:T.image Nat.primeCounting'⊆ (Finset.range (Nat.primeCounting b+1)).filter ordinalReserve:=by
    intro j hj
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨hp1,hp2⟩:=Finset.mem_filter.mp hp
    obtain ⟨hpb,hpr⟩:=Nat.mem_primesLE.mp hp1
    have hl:Nat.primeCounting' p≤Nat.primeCounting b:=
      Nat.monotone_primeCounting' (show p≤b+1 by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp2.2.2⟩
  have hinj:Set.InjOn Nat.primeCounting' (↑T:Set ℕ):=by
    intro p hp q hq h
    have hpr: p.Prime:=(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hqr: q.Prime:=(Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
    change Nat.count Nat.Prime p=Nat.count Nat.Prime q at h
    rw [←Nat.nth_count hpr,←Nat.nth_count hqr,h]
  calc
    _=T.card:=rfl
    _=(T.image Nat.primeCounting').card:=(Finset.card_image_of_injOn hinj).symm
    _≤_ :=(Finset.card_le_card hsub).trans (ordinal_reserve_upper a (Nat.primeCounting b))

#print axioms ordinal_prime_count_lower
#print axioms ordinal_prime_count_upper
end Erdos287.FreeLayerLift.TopMenuFamily
