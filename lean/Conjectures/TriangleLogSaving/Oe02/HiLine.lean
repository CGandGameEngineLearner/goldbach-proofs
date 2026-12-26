import Conjectures.TriangleLogSaving.Oe02.HiLineCheck

namespace OE.Hi
open Finset
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

lemma both {p q : Bool} (h : p = true ∧ q = true) : (p && q) = true := by
  rwa [Bool.and_eq_true]

lemma rep (h : Model U Y S) {a b : ℕ} (ha : a ∈ Z Y) (ha' : a ≠ 0)
    (hb : b ∈ few Y 2) : ∃ i ∈ few Y 2, Y i = Y b ∧ i < a ^^^ i := by
  obtain ⟨ha, hy⟩ := mem_filter.mp ha
  obtain ⟨hb₁,_,h₀,h₂⟩ := few_elem h hb
  have hne : b ≠ a ^^^ b := by
    intro he
    have h0 := congrArg (fun t => t ^^^ b) he
    exact ha' (by simpa using h0.symm)
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact ⟨b,hb,rfl,hh⟩
  have heq : Y (a ^^^ b) = Y b := by rw [h.yxor _ (mem_range.mp ha) _ hb₁, hy, Nat.zero_xor]
  refine ⟨a ^^^ b, mem_filter.mpr ⟨mem_range.mpr (lim (mem_range.mp ha) hb₁),?_⟩,
    heq, by rwa [Nat.xor_xor_cancel_left]⟩
  rw [heq]
  exact ⟨h₀,h₂⟩

lemma no_line (h : Model U Y S) : ¬ HasLine Y := by
  rintro ⟨a,b,c,d,ha,ha0,hb,hc,hbc,hd,hdb,hdc,hdbc⟩
  obtain ⟨b',hb',eb,eb'⟩ := rep h ha ha0 hb
  obtain ⟨c',hc',ec,ec'⟩ := rep h ha ha0 hc
  have ha' := mem_range.mp (mem_filter.mp ha).1
  have hbl := (few_elem h hb').1
  have hcl := (few_elem h hc').1
  have hdl := (few_elem h hd).1
  have hm : obj U Y b' ∈ candidates (obj U Y a) :=
    List.mem_filter.mpr ⟨ss_mem h hb',both
      ⟨decide_eq_true eb',agrees_obj h ha' hbl⟩⟩
  have hn : obj U Y c' ∈ candidates (obj U Y a) :=
    List.mem_filter.mpr ⟨ss_mem h hc',both
      ⟨decide_eq_true ec',agrees_obj h ha' hcl⟩⟩
  have hfit : lineFit (obj U Y a) (obj U Y b') (obj U Y c') = true := by
    refine both ⟨both ⟨?_,agrees_obj h hbl hcl⟩,
      neighbor_obj h ha' hbl hcl⟩
    exact bne_iff_ne.mpr (show Y b' ≠ Y c' by rwa [eb,ec])
  have ht := List.all_eq_true.mp line_check _ (zs_mem h ha ha0)
  have hlast := List.all_eq_true.mp (List.all_eq_true.mp ht _ hm) _ hn
  rw [hfit] at hlast
  obtain ⟨l,hl,hcl',_⟩ := triple_mem h hd
  exact not_final h ha' hbl hcl hdl (by rwa [eb]) (by rwa [ec])
    (by rwa [eb,ec]) hcl' (List.all_eq_true.mp hlast l hl)

end OE.Hi
