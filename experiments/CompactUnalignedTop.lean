import CompactUnalignedLowerLift
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

def unalignedTopIndex (B p e:ℕ):Finset ℕ :=
  Finset.Icc ((B/(p^e)+40)/40) ((B/(p^e))/9)
def unalignedTopMenu (B p e:ℕ):Finset ℕ :=
  (unalignedTopIndex B p e).image (fun k=>8*k)

theorem unaligned_top_props (B p e:ℕ) (hp:p.Prime) (hbig:1000≤p)
    (hB:B<p^(e+1)) (h5:5∣B) (hB0:1000≤B) :
    (∀ l∈unalignedTopIndex B p e,0<l∧l<p) ∧
    ∀ k∈unalignedTopMenu B p e, (B+4)/5<p^e*k ∧ p^e*k<B ∧ 8∣k ∧
      k.factorization 2≤Nat.log 2 (8*p) ∧(∀ q:ℕ,q.Prime→p≤q→¬q∣k) := by
  let X:=B/(p^e)
  have ht:0<p^e:=pow_pos hp.pos _
  have hXp:X<p:=(Nat.div_lt_iff_lt_mul ht).mpr (by simpa [pow_succ,Nat.mul_comm] using hB)
  have hindex:∀ l∈unalignedTopIndex B p e,0<l∧l<p:=by
    intro l hl
    have hh:=Finset.mem_Icc.mp hl
    change (X+40)/40≤l ∧ l≤X/9 at hh
    omega
  refine ⟨hindex,?_⟩
  intro k hk
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hk
  have hh:=Finset.mem_Icc.mp hl
  change (X+40)/40≤l ∧ l≤X/9 at hh
  have hX:p^e*X≤B:=by dsimp [X];simpa [Nat.mul_comm] using Nat.div_mul_le_self B (p^e)
  have hX':B<p^e*(X+1):=by dsimp [X];exact (Nat.div_lt_iff_lt_mul ht).mp (by omega) |>.trans_eq (Nat.mul_comm _ _)
  have h1:=Nat.mul_le_mul_left (p^e) (show X+1≤40*l by omega)
  have h2:=Nat.mul_le_mul_left (p^e) (show 9*l≤X by omega)
  have hstrict:B<5*(p^e*(8*l)):=by nlinarith only [h1,hX']
  have hupper:p^e*(8*l)<B:=by nlinarith only [h2,hX,hindex l hl,ht]
  obtain ⟨b,hb⟩:=h5
  refine ⟨by omega,hupper,dvd_mul_right 8 l,?_,?_⟩
  · have hd:2^((8*l).factorization 2)∣8*l:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) (by have :=hindex l hl;omega:8*l≠0)).mpr le_rfl
    exact Nat.le_log_of_pow_le (by decide:1<2) ((Nat.le_of_dvd (by have :=hindex l hl;omega) hd).trans (by have :=hindex l hl;omega))
  · intro q hq hqp h
    rcases hq.dvd_mul.mp h with h|h
    · have :=Nat.le_of_dvd (by decide:0<8) h
      omega
    · have :=Nat.le_of_dvd (hindex l hl).1 h
      have :=(hindex l hl).2
      omega

theorem unaligned_top_full (B p e:ℕ) (hp:p.Prime) (hbig:1000≤p)
    (hB:B<p^(e+1)) (h5:5∣B) (hB0:1000≤B)
    (h16:16≤(unalignedTopIndex B p e).card)
    (hlog:2*Real.log (2*(p:ℝ))≤((unalignedTopIndex B p e).card:ℝ))
    (hcube:512*Real.log (2*(p:ℝ))*(p:ℝ)^2≤((unalignedTopIndex B p e).card:ℝ)^3):
    ∀ r:ZMod p,∃ T⊆unalignedTopMenu B p e,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  letI : Fact p.Prime:=⟨hp⟩
  have hf:=inverse_full_cube p (unalignedTopIndex B p e) (unaligned_top_props B p e hp hbig hB h5 hB0).1 h16 hlog hcube
  have hn:¬p∣8:=fun h=>by have :=Nat.le_of_dvd (by decide:0<8) h;omega
  simpa [unalignedTopMenu,Nat.mul_comm] using scaled_menu_full p hp (unalignedTopIndex B p e) 8 (by decide) hn hf

#print axioms unaligned_top_props
#print axioms unaligned_top_full
end Erdos287.FreeLayerLift
