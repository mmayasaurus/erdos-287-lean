module
public import CutGapJoint
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- Fractional covering dual: each active requirement is met by
some chosen future site. Nonnegative prices can be charged to
overlapping requirements, provided each site's total charge is
at most its reciprocal. -/
theorem future_fractional_cover_mass (B : List Nat)
    (R : Finset Nat) (C : Nat → Nat → Prop) [DecidableRel C]
    (w : Nat → Rat) (hB : B.Nodup)
    (hpos : ∀ i ∈ R, 0 ≤ w i)
    (hcover : ∀ i ∈ R, ∃ d ∈ B, C i d)
    (hcap : ∀ d ∈ B, (∑ i ∈ R, if C i d then w i else 0) ≤ (1:Rat)/d) :
    (∑ i ∈ R, w i) ≤ unitSum B := by
  classical
  have hrow : ∀ i ∈ R, w i ≤ ∑ d ∈ B.toFinset, if C i d then w i else 0 := by
    intro i hi
    obtain ⟨d, hd, hc⟩ := hcover i hi
    have h := Finset.single_le_sum (f := fun x => if C i x then w i else 0)
      (fun x hx => by split <;> simp_all [hpos i hi]) (List.mem_toFinset.mpr hd)
    simpa [hc] using h
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_comm] at hsum
  have hcol : (∑ d ∈ B.toFinset, ∑ i ∈ R, if C i d then w i else 0) ≤
      ∑ d ∈ B.toFinset, (1:Rat)/d :=
    Finset.sum_le_sum (fun d hd => hcap d (List.mem_toFinset.mp hd))
  have he : (∑ d ∈ B.toFinset, (1:Rat)/d) = unitSum B := by
    exact List.sum_toFinset _ hB
  exact hsum.trans (hcol.trans_eq he)

#print axioms future_fractional_cover_mass

/-- One witness format combines gap edges and active prime levels.
Both kinds of obligations may compete for the same site. -/
def CutObligation (i d : Nat) : Prop :=
  if i % 2 = 0 then i/2 ∣ d else d=i/2 ∨ d=i/2+1
instance : DecidableRel CutObligation := fun i d=>by unfold CutObligation; infer_instance

theorem cut_fractional_cover (A B : List Nat) (R : Finset Nat) (w : Nat → Rat)
    (hB : B.Nodup) (hpositive : ∀ d∈B,0<d) (hs : unitSum (A++B)=1)
    (hpos : ∀ i∈R,0≤w i)
    (hprime : ∀ i∈R,i%2=0→∃ p e,p.Prime ∧ 0<e ∧ i/2=p^e ∧ p^e∣(unitSum A).den)
    (hgap : ∀ i∈R,i%2≠0→i/2∈B ∨ i/2+1∈B)
    (hcap : ∀ d∈B,(∑ i∈R,if CutObligation i d then w i else 0)≤(1:Rat)/d) :
    (∑ i∈R,w i)≤1-unitSum A := by
  have hcover : ∀ i∈R,∃ d∈B,CutObligation i d := by
    intro i hi
    by_cases he : i%2=0
    · obtain ⟨p,e,hp,hE,eq,hact⟩ := hprime i hi he
      obtain ⟨d,hd,hdiv⟩ := prefix_level_future_site A B p e hp hE hpositive hact hs
      exact ⟨d,hd,by simpa [CutObligation,he,eq] using hdiv⟩
    · rcases hgap i hi he with h|h
      · exact ⟨i/2,h,by simp [CutObligation,he]⟩
      · exact ⟨i/2+1,h,by simp [CutObligation,he]⟩
  have h := future_fractional_cover_mass B R CutObligation w hB hpos hcover hcap
  rw [unitSum_append] at hs
  linarith

#print axioms cut_fractional_cover
end Erdos287

namespace Erdos287

def fractionalFixtureR : Finset Nat :=
  {8,13,17,19,21,23,25,27,29,31,33,35}
def fractionalFixtureW : Nat → Rat
  | 8 => 31/1000
  | 13 => 142/1000
  | 17 => 93/1000
  | 19 => 17/1000
  | 21 => 82/1000
  | 23 => 8/1000
  | 25 => 44/1000
  | 27 => 32/1000
  | 29 => 38/1000
  | 31 => 28/1000
  | 33 => 3/1000
  | 35 => 55/1000
  | _ => 0

theorem fractional_cut_fixture (B : List Nat) (hnd : B.Nodup)
    (hB : ∀ d∈B,6≤d ∧ d≤18)
    (hg : ∀ n,6≤n→n<18→n∈B ∨ n+1∈B)
    (hs : unitSum ([4,5]++B)=1) : False := by
  have hpos : ∀ i∈fractionalFixtureR,0≤fractionalFixtureW i := by decide +kernel
  have hprime : ∀ i∈fractionalFixtureR,i%2=0→
      ∃ p e,p.Prime ∧ 0<e ∧ i/2=p^e ∧ p^e∣(unitSum [4,5]).den := by
    intro i hi he
    have h8 : i=8 := (show ∀ i∈fractionalFixtureR,i%2=0→i=8 by decide +kernel) i hi he
    subst i
    exact ⟨2,2,by decide,by decide,by decide,by decide +kernel⟩
  have hgap : ∀ i∈fractionalFixtureR,i%2≠0→i/2∈B ∨ i/2+1∈B := by
    intro i hi ho
    have hr := (show ∀ i∈fractionalFixtureR,i%2≠0→6≤i/2 ∧ i/2<18 by decide +kernel) i hi ho
    exact hg _ hr.1 hr.2
  have hcap : ∀ d∈B, (∑ i∈fractionalFixtureR,if CutObligation i d then fractionalFixtureW i else 0)≤(1:Rat)/d := by
    intro d hd
    have hb := hB d hd
    have hc : ∀ d∈Finset.Icc 6 18,(∑ i∈fractionalFixtureR,if CutObligation i d then fractionalFixtureW i else 0)≤(1:Rat)/d := by decide +kernel
    exact hc d (Finset.mem_Icc.mpr hb)
  have h := cut_fractional_cover [4,5] B fractionalFixtureR fractionalFixtureW hnd
    (fun d hd=>by have :=(hB d hd).1;omega) hs hpos hprime hgap hcap
  have hsum : (∑ i∈fractionalFixtureR,fractionalFixtureW i)=(573:Rat)/1000 := by decide +kernel
  have hA : unitSum [4,5]=(9:Rat)/20 := by decide +kernel
  rw [hsum,hA] at h
  linarith

#print axioms fractional_cut_fixture
end Erdos287
