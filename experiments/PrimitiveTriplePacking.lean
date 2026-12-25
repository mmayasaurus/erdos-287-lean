import DistinctTripleMenu
open scoped BigOperators
/-! Every selected triple's local menu fits inside its proper-subset
menu. Together with disjoint translated menus this yields a six-per-
triple charge and a linear bound on primitive row length. -/
theorem triple_inside_menu {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] [DecidableEq G]
    (w : I→G) (P : Finset I) (i j k : I)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (ha : w i≠0) (hb : w j≠0) (hc : w k≠0)
    (hab : w i≠w j) (hac : w i≠w k) (hbc : w j≠w k)
    (h1 : w i+w j≠0) (h2 : w i+w k≠0) (h3 : w j+w k≠0)
    (hodd : ∀ x : G,x+x=0 → x=0) :
    6≤(translatedMenu w P {i,j,k}).card := by
  let K : Finset G := tripleMenu (w i) (w j) (w k)
  have hcard : 6≤K.card := triple_menu_lower_bound _ _ _ ha hb hc hab hac hbc h1 h2 h3 hodd
  have hinj : Function.Injective (fun a : G => (∑ u∈P,w u)+a) := fun _ _ h=>add_left_cancel h
  have hsub : K.image (fun a=>(∑ u∈P,w u)+a)⊆translatedMenu w P {i,j,k} := by
    intro x hx
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx
    simp only [K,tripleMenu,Finset.mem_insert,Finset.mem_singleton] at ha'
    unfold translatedMenu
    apply Finset.mem_image.mpr
    rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨∅,by simp [hij,hik,hjk],by simp⟩
    · exact ⟨{i},by simp [Finset.mem_filter,Finset.mem_powerset,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]; intro he; have hh := congrArg (fun s : Finset I=>j∈s) he; simp [hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk] at hh,by simp⟩
    · exact ⟨{j},by simp [Finset.mem_filter,Finset.mem_powerset,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]; intro he; have hh := congrArg (fun s : Finset I=>i∈s) he; simp [hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk] at hh,by simp⟩
    · exact ⟨{k},by simp [Finset.mem_filter,Finset.mem_powerset,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]; intro he; have hh := congrArg (fun s : Finset I=>i∈s) he; simp [hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk] at hh,by simp⟩
    · exact ⟨{i,j},by simp [Finset.mem_filter,Finset.mem_powerset,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]; intro he; have hh := congrArg (fun s : Finset I=>k∈s) he; simp [hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk] at hh,by simp [hij]⟩
    · exact ⟨{i,k},by simp [Finset.mem_filter,Finset.mem_powerset,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]; intro he; have hh := congrArg (fun s : Finset I=>j∈s) he; simp [hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk] at hh,by simp [hik]⟩
    · exact ⟨{j,k},by simp [Finset.mem_filter,Finset.mem_powerset,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]; intro he; have hh := congrArg (fun s : Finset I=>i∈s) he; simp [hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk] at hh,by simp [hjk]⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective K hinj] at hle
  exact hcard.trans hle
#print axioms triple_inside_menu
/-- The combined lower bound for a disjoint family of singleton and
triple menus: n+3t≤p when n=3t+s. -/
theorem triple_packing_linear {R G : Type*} [DecidableEq R] [DecidableEq G] [Fintype G]
    (rows T : Finset R) (M : R→Finset G)
    (hT : T⊆rows) (h : ∀ r∈rows,∀ s∈rows,r≠s→Disjoint (M r) (M s))
    (h6 : ∀ r∈T,6≤(M r).card)
    (h1 : ∀ r∈rows\T,1≤(M r).card) :
    6*T.card+(rows\T).card≤Fintype.card G := by
  have hpack := menu_pack_bound rows M h
  have h6' : (∑ r∈T,(6:ℕ))≤∑ r∈T,(M r).card := Finset.sum_le_sum h6
  have h1' : (∑ r∈rows\T,(1:ℕ))≤∑ r∈rows\T,(M r).card := Finset.sum_le_sum h1
  have hs := Finset.sum_sdiff (f:=fun r=>(M r).card) hT
  simp at h6' h1'
  omega
#print axioms triple_packing_linear
