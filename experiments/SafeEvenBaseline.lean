import PreallocatedActualDigitPool
open scoped BigOperators
namespace Erdos287

/-- Exclude the immediate neighborhood of a protected set.
At most three candidate sites are lost per protected site. -/
def safeEvenBaseline (I H R:Finset ℕ) (a M:ℕ):Finset ℕ:=
  (I.filter (fun n=>n%2=0 ∧ a<n ∧ n<M)).filter
    (fun n=>n∉H∪R ∧ n-1∉H∪R ∧ n+1∉H∪R)

theorem safe_even_baseline_properties (I H R F:Finset ℕ) (a M:ℕ)
    (hF:F⊆H) :
    let U:=safeEvenBaseline I H R a M
    U⊆I\F ∧ a∉U ∧ M∉U ∧ separatedHoles U ∧
      (∀ n∈U,n∉H ∧ n-1∉F ∧ n+1∉F ∧ n∉R ∧ n-1∉R ∧ n+1∉R) := by
  classical
  dsimp only
  let U:=safeEvenBaseline I H R a M
  have hsite:∀ n∈U,n∈I ∧ n%2=0 ∧ a<n ∧ n<M ∧ n∉H∪R ∧ n-1∉H∪R ∧ n+1∉H∪R:=by
    intro n hn
    obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hn
    obtain ⟨h3,h4⟩:=Finset.mem_filter.mp h1
    exact ⟨h3,h4.1,h4.2.1,h4.2.2,h2⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n hn
    have hh:=hsite n hn
    exact Finset.mem_sdiff.mpr ⟨hh.1,fun hf=>hh.2.2.2.2.1 (Finset.mem_union_left _ (hF hf))⟩
  · intro hn
    have hh:=hsite a hn
    omega
  · intro hn
    have hh:=hsite M hn
    omega
  · intro n hn hn'
    have h1: n%2=0:=(hsite n hn).2.1
    have h2: (n+1)%2=0:=(hsite (n+1) hn').2.1
    omega
  · intro n hn
    obtain ⟨_,_,_,_,h1,h2,h3⟩:=hsite n hn
    exact ⟨fun hh=>h1 (Finset.mem_union_left _ hh),
      fun hf=>h2 (Finset.mem_union_left _ (hF hf)),
      fun hf=>h3 (Finset.mem_union_left _ (hF hf)),
      fun hr=>h1 (Finset.mem_union_right _ hr),
      fun hr=>h2 (Finset.mem_union_right _ hr),
      fun hr=>h3 (Finset.mem_union_right _ hr)⟩

theorem safe_even_baseline_loss_count (I H R:Finset ℕ) (a M:ℕ) :
    let V:=I.filter (fun n=>n%2=0 ∧ a<n ∧ n<M)
    (V\safeEvenBaseline I H R a M).card≤3*(H.card+R.card) := by
  classical
  dsimp only
  let V:=I.filter (fun n=>n%2=0 ∧ a<n ∧ n<M)
  let B:=H∪R
  have hsub:V\safeEvenBaseline I H R a M⊆B∪(B.image (fun n=>n-1))∪(B.image (fun n=>n+1)):=by
    intro n hn
    obtain ⟨hnV,hnU⟩:=Finset.mem_sdiff.mp hn
    have hn0:0<n:=by have hh: a<n:=(Finset.mem_filter.mp hnV).2.2.1;omega
    by_cases h1:n∈B
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · by_cases h2:n-1∈B
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n-1,h2,by omega⟩)
      · by_cases h3:n+1∈B
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n+1,h3,by omega⟩))
        · exact False.elim (hnU (Finset.mem_filter.mpr ⟨hnV,h1,h2,h3⟩))
  have h1:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2:=Finset.card_union_le B (B.image (fun n=>n-1))
  have h3:(B.image (fun n=>n-1)).card≤B.card:=Finset.card_image_le
  have h4:(B.image (fun n=>n+1)).card≤B.card:=Finset.card_image_le
  have h5:B.card≤H.card+R.card:=Finset.card_union_le _ _
  change (V\safeEvenBaseline I H R a M).card≤3*(H.card+R.card)
  omega
#print axioms safe_even_baseline_properties
#print axioms safe_even_baseline_loss_count
end Erdos287
