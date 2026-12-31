import Conjectures.TriangleLogSaving.Lc06.ColRuns
import Conjectures.TriangleLogSaving.Lc06.ColData
import Conjectures.TriangleLogSaving.Lc06.ColCount

namespace LC06
open Finset

private def dupIndices : List (ℕ × ℕ) :=
  [(95,511),
    (559,493),
    (511,95),
    (493,559),
    (100,196),
    (101,124),
    (196,100),
    (124,101),
    (100,101),
    (196,124),
    (101,100),
    (124,196),
    (1,131),
    (206,299),
    (131,1),
    (299,206),
    (1,206),
    (131,299),
    (206,1),
    (299,131),
    (559,95),
    (493,511),
    (95,559),
    (511,493)]

private def dupPairs : List (ℕ × ℕ) :=
  [(152546723,209517068),
    (2718331403,2775301748),
    (209517068,152546723),
    (2775301748,2718331403),
    (1325027088,1444343913),
    (1946633234,2065950059),
    (1444343913,1325027088),
    (2065950059,1946633234),
    (1325027088,1946633234),
    (1444343913,2065950059),
    (1946633234,1325027088),
    (2065950059,1444343913),
    (1843118169,2531412069),
    (2629972389,3318266289),
    (2531412069,1843118169),
    (3318266289,2629972389),
    (1843118169,2629972389),
    (2531412069,3318266289),
    (2629972389,1843118169),
    (3318266289,2531412069),
    (2718331403,152546723),
    (2775301748,209517068),
    (152546723,2718331403),
    (209517068,2775301748)]

private def dupValues : Finset ℕ :=
  {56970345,119316825,621606146,688293900,786854220,920999721,2565784680,2699930181,2798490501,2865178255,3367467576,3429814056}

private def dupEdges := dupPairs.toFinset

private theorem dupPairs_eq : dupPairs =
    dupIndices.map (fun ij => (unpack ij.1, unpack ij.2)) := by rfl

private theorem dupPairs_ne : ∀ e ∈ dupPairs, e.1 ≠ e.2 := by decide +kernel
private theorem dupPairs_nd : dupPairs.Nodup := by decide +kernel
private theorem dupPairs_val : ∀ e ∈ dupPairs, gap e ∈ dupValues := by decide +kernel
private theorem dupPairs_exact :
    ∀ p ∈ dupPairs, ∀ q ∈ dupPairs, p ≠ q → gap p = gap q →
      (p.1,p.2,q.1,q.2) ∈ collisions := by decide +kernel

private theorem dupValues_card : dupValues.card = 12 := by decide +kernel

private theorem dupEdges_card : dupEdges.card = 24 := by
  rw [dupEdges,List.toFinset_card_of_nodup dupPairs_nd]
  rfl

private theorem dupEdges_sub : dupEdges ⊆ U.offDiag := by
  intro p hp
  have hp' := List.mem_toFinset.mp hp
  have hn := dupPairs_ne _ hp'
  rw [dupPairs_eq] at hp'
  obtain ⟨ij,_,rfl⟩ := List.mem_map.mp hp'
  exact mem_offDiag.mpr ⟨unpack_mem _,unpack_mem _,hn⟩


private theorem must_hit {E B : Finset (ℕ × ℕ)} {F : Finset ℕ}
    (hE : E.card = 324330) (hB : B.card = 24) (hF : F.card = 12)
    (hb : B ⊆ E) (hf : ∀ z ∈ B, gap z ∈ F)
    (hD : 324318 ≤ (E.image gap).card)
    {p q : ℕ × ℕ} (hp : p ∈ E) (hq : q ∈ E) (hne : p ≠ q)
    (he : gap p = gap q) : p ∈ B := by
  by_contra hn
  have hp' : p ∈ E \ B := mem_sdiff.mpr ⟨hp,hn⟩
  let M := (E \ B).erase p
  have hsub : E.image gap ⊆ M.image gap ∪ F := by
    have aux : ∀ t ∈ E, t ≠ p → gap t ∈ M.image gap ∪ F := by
      intro t ht htp
      by_cases h : t ∈ B
      · exact mem_union_right _ (hf t h)
      · exact mem_union_left _ (mem_image_of_mem _ (mem_erase.mpr
          ⟨htp,mem_sdiff.mpr ⟨ht,h⟩⟩))
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    by_cases h : t = p
    · rw [h,he]
      exact aux q hq hne.symm
    · exact aux t ht h
  have hh := ((hD.trans (card_le_card hsub)).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right card_image_le _)
  rw [show M.card = _ from card_erase_of_mem hp',card_sdiff_of_subset hb,hE,hB,hF] at hh
  exact (by decide : ¬(324318 ≤ 324330 - 24 - 1 + 12)) hh

theorem diff_unique : ∀ x ∈ U, ∀ y ∈ U, ∀ x' ∈ U, ∀ y' ∈ U, x ≠ y → x' ≠ y' →
    (y+k-x) % k = (y'+k-x') % k →
    x = x' ∧ y = y' ∨ (x,y,x',y') ∈ collisions := by
  intro x hx y hy x' hx' y' hy' h h' hg
  have hp : (x,y) ∈ U.offDiag := mem_offDiag.mpr ⟨hx,hy,h⟩
  have hq : (x',y') ∈ U.offDiag := mem_offDiag.mpr ⟨hx',hy',h'⟩
  by_cases he : (x,y) = (x',y')
  · exact Or.inl (Prod.mk.inj he)
  right
  have force : ∀ p ∈ U.offDiag, ∀ q ∈ U.offDiag, p ≠ q → gap p = gap q → p ∈ dupPairs := by
    intro p hp' q hq' hne hd
    apply List.mem_toFinset.mp
    exact must_hit off_diag_card dupEdges_card dupValues_card dupEdges_sub
      (fun z hz => dupPairs_val z (List.mem_toFinset.mp hz)) (gaps_card segments)
      hp' hq' hne hd
  exact dupPairs_exact _ (force _ hp _ hq he hg) _ (force _ hq _ hp (Ne.symm he) hg.symm) he hg

end LC06
