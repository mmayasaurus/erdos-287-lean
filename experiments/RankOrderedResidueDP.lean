import RankBlockResidueFold
open scoped BigOperators
namespace Erdos287
/-- Each state retains the last site and exact residue, rather than
the whole prefix of the rank selection. -/
def orderedRankStep (G:ℤ) (w:ℕ→ℤ) (dist:ℕ)
    (states:Finset (ℕ×ℤ)) (X:Finset ℕ):Finset (ℕ×ℤ):=
  ((states×ˢX).filter (fun q=>q.1.1+dist≤q.2)).image
    (fun q=>(q.2,(q.1.2+w q.2)%G))

def orderedRankDP (G:ℤ) (w:ℕ→ℤ) (states:Finset (ℕ×ℤ)) :
    List (ℕ×Finset ℕ)→Finset (ℕ×ℤ)
  | []=>states
  | (dist,X)::xs=>orderedRankDP G w (orderedRankStep G w dist states X) xs

def orderedRankChoice (d:ℕ) : List (ℕ×Finset ℕ)→List ℕ→Prop
  | [],[]=>True
  | (s,X)::xs,y::ys=>d+s≤y∧y∈X∧orderedRankChoice y xs ys
  | _,_=>False

def orderedRankLast (d:ℕ) : List ℕ→ℕ
  | []=>d
  | y::ys=>orderedRankLast y ys

theorem ordered_rank_dp_complete (G:ℤ) (w:ℕ→ℤ)
    (X:List (ℕ×Finset ℕ)) (v:List ℕ) (states:Finset (ℕ×ℤ))
    (d:ℕ) (r:ℤ) (hr:(d,r%G)∈states) (hv:orderedRankChoice d X v):
    (orderedRankLast d v,(r+(v.map w).sum)%G)∈orderedRankDP G w states X := by
  induction X generalizing v states d r with
  | nil =>
    cases v with
    | nil=>simpa [orderedRankLast,orderedRankDP] using hr
    | cons y ys=>simp [orderedRankChoice] at hv
  | cons head tail ih =>
    rcases head with ⟨s,A⟩
    cases v with
    | nil=>simp [orderedRankChoice] at hv
    | cons y ys =>
      obtain ⟨hgap,hy,hrest⟩:=hv
      have hs:(y,(r+w y)%G)∈orderedRankStep G w s states A:=by
        apply Finset.mem_image.mpr
        refine ⟨((d,r%G),y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,hy⟩,hgap⟩,?_⟩
        simp [Int.add_emod]
      have hh:=ih ys _ y (r+w y) hs hrest
      simpa [orderedRankDP,orderedRankLast,List.sum_cons,add_assoc] using hh

theorem ordered_rank_dp_sound (G:ℤ) (w:ℕ→ℤ)
    (X:List (ℕ×Finset ℕ)) (states:Finset (ℕ×ℤ)) (d:ℕ) (r:ℤ)
    (hr:(d,r)∈orderedRankDP G w states X)
    (hn:∀ a∈states,a.2%G=a.2):
    ∃ x∈states,∃ v,orderedRankChoice x.1 X v∧
        d=orderedRankLast x.1 v∧r=(x.2+(v.map w).sum)%G := by
  induction X generalizing states d r with
  | nil=>refine ⟨(d,r),hr,[],trivial,rfl,?_⟩;simp [hn _ hr]
  | cons head tail ih=>
    rcases head with ⟨s,A⟩
    let next:=orderedRankStep G w s states A
    have hnext:∀ a∈next,a.2%G=a.2:=by
      intro a ha
      obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp ha
      simp
    obtain ⟨z,hz,v,hv,hd,hr'⟩:=ih next d r hr hnext
    obtain ⟨⟨x,y⟩,hxy,hz'⟩:=Finset.mem_image.mp hz
    obtain ⟨hp,hgap⟩:=Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩:=Finset.mem_product.mp hp
    subst z
    refine ⟨x,hx,y::v,⟨hgap,hy,hv⟩,?_,?_⟩
    · simpa [orderedRankLast,] using hd
    · rw [hr']
      simp only [List.map_cons,List.sum_cons]
      rw [Int.emod_add_emod,add_assoc]
#print axioms ordered_rank_dp_complete
#print axioms ordered_rank_dp_sound
end Erdos287
