import Conjectures.Cuts.Refute49d428871f026481babf6370.O4.Normalize

namespace O4
open Finset OE JG13KPrime

lemma endpoint_set : Q0 = PhaseRows.rowset := by
  ext x
  simp only [Q0, rowsQ, PhaseRows.rowset, mem_filter]

lemma column_equal (q j : ℕ) : bit0 q j = PhaseRows.bit q j := by
  unfold bit0 nonres0 PhaseRows.bit
  split_ifs <;> rfl

lemma cut_equal (V : Finset ℕ) : cut0 V = JR11Code.cut V := by
  ext q
  simp only [cut0, JR11Code.cut, mem_filter, endpoint_set, column_equal]

lemma as_enc {S V : Finset ℕ} {f : ℕ → ℕ} (hf : bij f) (hs : Small f V S) :
    ∃ b : Bool, OHOne.enc (V,b) = S.image f := by
  have hsub : S.image f ⊆ Q0 := by
    intro q h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hf.mapsTo (hs.1 hi)
  rcases hs.2.2 with e|e
  · exact ⟨false,(cut_equal _).symm.trans e⟩
  refine ⟨true,?_⟩
  change PhaseRows.rowset \ JR11Code.cut V = S.image f
  rw [← endpoint_set,← cut_equal,e]
  ext q
  have := @hsub q
  simp only [mem_sdiff]
  grind only

lemma decoded {m : Finset ℕ} (hm : m ⊆ range 166)
    {U V : Finset ℕ} {a b : Bool} (hv : V ∈ m.powerset) (hu : U ∈ m.powerset)
    (e : OHOne.enc (V,a) = OHOne.enc (U,b)) : V = U := by
  have hv' : (V,a) ∈ OHOne.domain m := by
    rw [OHOne.domain,mem_product]
    exact ⟨hv,mem_univ _⟩
  have hu' : (U,b) ∈ OHOne.domain m := by
    rw [OHOne.domain,mem_product]
    exact ⟨hu,mem_univ _⟩
  have hi : (V,a) = (U,b) := OHOne.encInj hm hv' hu' e
  exact (Prod.mk.inj hi).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem inj {f : ℕ → ℕ} (hf : bij f) {H : Finset (Finset ℕ)}
    (hh : H ⊆ firstCols.powerset) {norm : Finset ℕ → Finset ℕ} (hn : ∀ V, Small f V (norm V)) :
    Set.InjOn norm (↑H : Set (Finset ℕ)) := by
  intro V hv U hu he
  obtain ⟨a,ha⟩ := as_enc hf (hn V)
  obtain ⟨b,hb⟩ := as_enc hf (hn U)
  rw [he] at ha
  exact decoded (m:=firstCols) (V:=V) (U:=U) (a:=a) (b:=b)
    (show firstCols ⊆ range 166 from Subset.rfl) (hh hv) (hh hu) (ha.trans hb.symm)

theorem small_row {i : ℕ} (hi : i ∈ I) : (row i).card ≤ 85 := by
  have h : rangeAll 175 (fun j => decide (pop (B j) ≤ 85)) = true := by decide +kernel
  have e := of_decide_eq_true ((rangeAll_eq_true_iff _ _).mp h i (mem_range.mp hi))
  rw [pop_eq] at e
  have g : row i = D.filter (fun x => (B i).testBit x) := by
    ext x
    by_cases hx : x ∈ D
    · rw [mem_filter,and_iff_right hx]
      exact mem_row (mem_range.mp hi) (mem_range.mp hx)
    exact iff_of_false (fun h => hx (row_sub _ h)) (fun h => hx (mem_filter.mp h).1)
  rw [g]
  exact e
end O4
