import Conjectures.TriangleLogSaving.Ow03.Count
import Conjectures.TriangleLogSaving.Ow03.Recovery
import Conjectures.TriangleLogSaving.Ow03.Witness
import Conjectures.TriangleLogSaving.Ow03.OneFlip

namespace OW03
open PairErasure Finset OV01 OV03 OW02
open scoped Classical

private lemma pair_condition {b c : ℕ} (bc : b < c) (hc : c < 42) :
    OW02.unique {w b,w c} ↔ survives b c = true := by
  have mem : (b,c) ∈ OW02.indices := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (bc.trans hc),mem_range.mpr hc⟩,bc⟩
  exact OW02.recovery (b,c) mem

/- Erasing any new row leaves at most the two other repairs. -/
private lemma necessary {S T : Rows} {C : Finset ℕ}
    (h : Robust S) (mem : C ∈ S) (sub : S ⊆ insert C T) : OW02.unique T := by
  intro u v pu pv same
  apply h C (mem_union_right _ mem) u v pu pv
  intro U hu
  apply same U
  obtain ⟨ne,inS⟩ := mem_erase.mp hu
  rcases mem_union.mp inS with old|new
  · exact mem_union_left _ old
  · exact mem_union_right _ ((mem_insert.mp (sub new)).resolve_left ne)

set_option maxRecDepth 8192 in
private lemma conditions {b c d : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42) :
    eligible b c d = true ↔ OW02.safe (stock b c d) ∧
      OW02.unique {w b,w c} ∧ OW02.unique {w b,w d} ∧ OW02.unique {w c,w d} := by
  rw [stock,safe_three bc cd hd,pair_condition bc (cd.trans hd),
    pair_condition (bc.trans cd) hd,pair_condition cd hd]
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true',and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem classification
    (rank : ∀ b c d : ℕ, b < c → c < d → d < 42 → good b c d = true → MinorRule b c d)
    (b c d : ℕ) (bc : b < c) (cd : c < d) (hd : d < 42) :
    OW02.safe (stock b c d) ∧ Robust (stock b c d) ↔ good b c d = true := by
  constructor
  · rintro ⟨safe,rob⟩
    have ubc : OW02.unique {w b,w c} := necessary (C := w d) rob
      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) (by
        rw [stock,pair_comm (w c) (w d),insert_comm (w b) (w d)])
    have ubd : OW02.unique {w b,w d} := necessary (C := w c) rob
      (mem_insert_of_mem (mem_insert_self _ _)) (by rw [stock,insert_comm (w b) (w c)])
    have ucd : OW02.unique {w c,w d} :=
      necessary (C := w b) rob (mem_insert_self _ _) (Subset.refl _)
    have hel := (conditions bc cd hd).mpr ⟨safe,ubc,ubd,ucd⟩
    have no : obstructed b c d = false :=
      Bool.eq_false_iff.mpr fun bad => failure bc cd hd hel bad rob
    rw [good,hel,no]
    rfl
  · intro g
    have hel := (Bool.and_eq_true_iff.mp g).1
    obtain ⟨safe,ubc,ubd,ucd⟩ := (conditions bc cd hd).mp hel
    exact ⟨safe,OW03.recovery bc cd hd g safe ubc ubd ucd
      (rank b c d bc cd hd g) (fun {_ _ _} => one_flip)⟩

theorem finish
    (rank : ∀ b c d : ℕ, b < c → c < d → d < 42 → good b c d = true → MinorRule b c d) :
    (((OU02.fixes.powersetCard 3).filter OW02.safe).filter Robust).card = 9248 :=
  OW03.count (classification rank)

end OW03
