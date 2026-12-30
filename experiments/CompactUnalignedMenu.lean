import CompactEightFull
open scoped BigOperators Topology
open Filter
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

def unalignedTag (B p j:ℕ):ℕ:=3^(Nat.log 3 (B/p^(j+1)))
def unalignedIndex (B p j:ℕ):Finset ℕ :=
  let X:=B/(p^j*unalignedTag B p j)
  Finset.Icc ((X+40)/40) (47*X/400)
def unalignedMenu (B p j:ℕ):Finset ℕ :=
  (unalignedIndex B p j).image (fun l=>8*unalignedTag B p j*l)

theorem unaligned_index_props (B p j:ℕ) (hp:1000≤p) (hB:p^(j+1)≤B):
    (∀ l∈unalignedIndex B p j,0<l∧l<p) ∧
    p≤12*(unalignedIndex B p j).card ∧ (unalignedIndex B p j).card≤p := by
  let t:=unalignedTag B p j
  let X:=B/(p^j*t)
  have hpow:0<p^j:=by positivity
  have hpw:0<p^(j+1):=by positivity
  have ht:0<t:=by dsimp [t,unalignedTag];positivity
  have hA:0<B/p^(j+1):=Nat.div_pos hB hpw
  have hlo:t≤B/p^(j+1):=Nat.pow_log_le_self _ hA.ne'
  have hhi:B/p^(j+1)<3*t:=by
    have h:=Nat.lt_pow_succ_log_self (by decide:1<3) (B/p^(j+1))
    simpa [t,unalignedTag,pow_succ,Nat.mul_comm] using h
  have hlow:t*p^(j+1)≤B:=(Nat.le_div_iff_mul_le hpw).mp hlo
  have hhigh:B<3*t*p^(j+1):=(Nat.div_lt_iff_lt_mul hpw).mp hhi
  have hpos:0<p^j*t:=Nat.mul_pos hpow ht
  have hXp:p≤X:=(Nat.le_div_iff_mul_le hpos).mpr (by rw [pow_succ] at hlow;nlinarith only [hlow])
  have hXh:X<3*p:=(Nat.div_lt_iff_lt_mul hpos).mpr (by rw [pow_succ] at hhigh;nlinarith only [hhigh])
  change (∀ l∈Finset.Icc ((X+40)/40) (47*X/400),0<l∧l<p) ∧ p≤12*(Finset.Icc ((X+40)/40) (47*X/400)).card ∧ (Finset.Icc ((X+40)/40) (47*X/400)).card≤p
  constructor
  · intro l hl
    have hh:=Finset.mem_Icc.mp hl
    omega
  · rw [Nat.card_Icc]
    omega

theorem unaligned_menu_props (B p j:ℕ) (hp:p.Prime) (hbig:1000≤p) (hB:p^(j+1)≤B):
    (unalignedMenu B p j).card≤p ∧
    ∀ k∈unalignedMenu B p j,8∣k∧20*B≤100*(p^j*k)∧100*(p^j*k)≤94*B∧
      k.factorization 2≤Nat.log 2 (8*p)∧(∀ q:ℕ,q.Prime→p≤q→¬q∣k) := by
  let t:=unalignedTag B p j
  let X:=B/(p^j*t)
  have ht:0<t:=by dsimp [t,unalignedTag];positivity
  have hpos:0<p^j*t:=Nat.mul_pos (pow_pos hp.pos _) ht
  have hlo:(p^j*t)*X≤B:=by dsimp [X];simpa [Nat.mul_comm] using Nat.div_mul_le_self B (p^j*t)
  have hhi:B<(p^j*t)*(X+1):=by dsimp [X];exact (Nat.div_lt_iff_lt_mul hpos).mp (by omega) |>.trans_eq (Nat.mul_comm _ _)
  refine ⟨Finset.card_image_le.trans (unaligned_index_props B p j hbig hB).2.2,?_⟩
  intro k hk
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hk
  have hh:((X+40)/40)≤l ∧ l≤47*X/400:=Finset.mem_Icc.mp hl
  have hlp:0<l∧l<p:=(unaligned_index_props B p j hbig hB).1 l hl
  change 8∣8*t*l∧20*B≤100*(p^j*(8*t*l))∧100*(p^j*(8*t*l))≤94*B∧
    (8*t*l).factorization 2≤Nat.log 2 (8*p)∧(∀ q:ℕ,q.Prime→p≤q→¬q∣8*t*l)
  refine ⟨⟨t*l,by ring⟩,?_,?_,?_,?_⟩
  · have hm:=Nat.mul_le_mul_left (p^j*t) (show X+1≤40*l by omega)
    nlinarith only [hm,hhi]
  · have hm:=Nat.mul_le_mul_left (p^j*t) (show 400*l≤47*X by omega)
    nlinarith only [hm,hlo]
  · have hnd:¬2∣t:=by
      intro h
      have hh:2∣3:=(by decide:Nat.Prime 2).dvd_of_dvd_pow h
      omega
    rw [show 8*t*l=(8*l)*t by ring,odd_scale_preserves_v2 t (8*l) ht (by omega) hnd]
    have hd:2^((8*l).factorization 2)∣8*l:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) (by omega:8*l≠0)).mpr le_rfl
    exact Nat.le_log_of_pow_le (by decide:1<2) ((Nat.le_of_dvd (by omega) hd).trans (by omega))
  · intro q hq hqp hd
    rcases hq.dvd_mul.mp hd with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · have :=Nat.le_of_dvd (by decide:0<8) h
        omega
      · have hq3:q∣3:=hq.dvd_of_dvd_pow h
        have :=Nat.le_of_dvd (by decide:0<3) hq3
        omega
    · have :=Nat.le_of_dvd hlp.1 h
      omega

#print axioms unaligned_index_props
#print axioms unaligned_menu_props
end Erdos287.FreeLayerLift
