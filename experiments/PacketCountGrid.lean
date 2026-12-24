module
public import PacketCoalesce
public import PacketGrid
public import Mathlib.Data.Rat.Lemmas
@[expose] public section
namespace Erdos287
/-- When equally weighted packets have aggregate unit mass k/D, the
complement denominator restricts their multiplicity to a lattice. -/
theorem packet_count_dvd (k D B : Nat) (v : Rat)
    (hD : 0<D) (hB : v.den∣B) (hs : (k:Rat)/D+v=1) :
    D∣k*B := by
  have hv : ((k:Rat)/D).den∣B :=
    dvd_trans (complement_den_dvd v ((k:Rat)/D) (by rwa [add_comm])) hB
  obtain ⟨t,ht⟩ := hv
  have hRat : (k:Rat)/D = (((k:Rat)/D).num:Rat)/(((k:Rat)/D).den:Rat) :=
    (Rat.num_div_den _).symm
  have hd : (D:Rat)≠0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hvd : ((((k:Rat)/D).den:Nat):Rat)≠0 := by exact_mod_cast (Rat.den_nz _)
  have he : (k:Rat)*(((k:Rat)/D).den:Rat) =
      (((k:Rat)/D).num:Rat)*(D:Rat) := (div_eq_div_iff hd hvd).mp hRat
  have hi : (k:Int)*(((k:Rat)/D).den:Int) =
      ((k:Rat)/D).num*(D:Int) := by exact_mod_cast he
  have hdi : (D:Int)∣(k:Int)*((B:Nat):Int) := by
    refine ⟨((k:Rat)/D).num*(t:Int),?_⟩
    rw [ht,Nat.cast_mul,← mul_assoc,hi]
    ring
  exact_mod_cast hdi

/-- The exact spacing of the multiplicity lattice is D/gcd(D,B). -/
theorem packet_count_lattice (k D B : Nat) (v : Rat)
    (hD : 0<D) (hB : v.den∣B) (hs : (k:Rat)/D+v=1) :
    D / D.gcd B ∣ k := by
  let g := D.gcd B
  have h := packet_count_dvd k D B v hD hB hs
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hD
  have gx : g∣D := Nat.gcd_dvd_left _ _
  have gy : g∣B := Nat.gcd_dvd_right _ _
  have hc : (D/g).Coprime (B/g) := by
    change (D/g).gcd (B/g)=1
    rw [Nat.gcd_div gx gy]
    exact Nat.div_self hg
  have hd : D/g∣(B/g)*k := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_comm g (D/g), Nat.div_mul_cancel gx, ← Nat.mul_assoc,
      Nat.mul_comm g (B/g), Nat.div_mul_cancel gy, Nat.mul_comm]
    exact h
  exact hc.dvd_of_dvd_mul_left hd

/-- If the denominator is coprime to the complement grid, the count
must be a multiple of the whole denominator. -/
theorem coprime_packet_count (k D B : Nat) (v : Rat)
    (hD : 0<D) (hB : v.den∣B) (hc : D.Coprime B)
    (hs : (k:Rat)/D+v=1) : D∣k :=
  hc.dvd_of_dvd_mul_right (packet_count_dvd k D B v hD hB hs)

/-- A count upper bound strictly below the required lattice spacing
makes every packet in the group unavailable. -/
theorem packet_count_zero (xs : List Rat) (D B : Nat) (v : Rat)
    (hD : 0<D) (hB : v.den∣B) (hc : D.Coprime B)
    (hsmall : xs.length<D)
    (h : ∀ x∈xs,x=0 ∨ x=(1:Rat)/D)
    (hs : xs.sum+v=1) : xs.sum=0 := by
  obtain ⟨k,hk,he⟩ := packet_coalesce_unit xs D h
  have hd := coprime_packet_count k D B v hD hB hc (he ▸ hs)
  have hz : k=0 := by
    by_contra hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    omega
  simp [he,hz]
/-- Even a nonzero lower bound on the number of active packets can
contradict the lattice, if the admissible count lies between multiples. -/
theorem packet_count_interval_obstruction (xs : List Rat) (D B lo hi : Nat) (v : Rat)
    (hD : 0<D) (hB : v.den∣B)
    (h : ∀ x∈xs,x=0 ∨ x=(1:Rat)/D)
    (hl : (lo:Rat)/D≤xs.sum) (hh : xs.sum≤(hi:Rat)/D)
    (hgap : ∀ k : Nat, lo≤k → k≤hi → ¬ D / D.gcd B ∣ k)
    (hs : xs.sum+v=1) : False := by
  obtain ⟨k,_,he⟩ := packet_coalesce_unit xs D h
  have hk := packet_count_lattice k D B v hD hB (he ▸ hs)
  have hd : (0:Rat)<D := by exact_mod_cast hD
  have hkl : lo≤k := by
    rw [he] at hl
    exact_mod_cast (div_le_div_iff_of_pos_right hd).mp hl
  have hkh : k≤hi := by
    rw [he] at hh
    exact_mod_cast (div_le_div_iff_of_pos_right hd).mp hh
  exact hgap k hkl hkh hk

#print axioms packet_count_dvd
#print axioms packet_count_lattice
#print axioms coprime_packet_count
#print axioms packet_count_zero
#print axioms packet_count_interval_obstruction
end Erdos287
