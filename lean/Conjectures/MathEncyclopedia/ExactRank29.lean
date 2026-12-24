import Mathlib
import Conjectures.MathEncyclopedia.ExactRank29.Defs
import Conjectures.MathEncyclopedia.ExactRank29.LowerBound
import Conjectures.MathEncyclopedia.ExactRank29.LocalDescent
import Conjectures.MathEncyclopedia.ExactRank29.Primes
import Conjectures.MathEncyclopedia.ExactRank29.Relations
import Conjectures.MathEncyclopedia.ExactRank29.PrimeTable
import Conjectures.MathEncyclopedia.ExactRank29.Dictionary
import Conjectures.MathEncyclopedia.ExactRank29.Inputs
import Conjectures.MathEncyclopedia.ExactRank29.Coverage
import Conjectures.MathEncyclopedia.ExactRank29.Project
import Conjectures.MathEncyclopedia.ExactRank29.Complement

namespace Elkies29.Cert.Stored

private theorem sized : full data 16 = true := by decide +kernel

private theorem batch_ge {t : Tree} {d i : Nat} (hi : cfg.nCol ≤ i) :
    batch cfg cc pp t d i = true := by
  induction t generalizing d i with
  | b _ =>
    change @Bool.rec (fun _ => Bool) true (checked cfg cc pp i _) (Nat.blt i cfg.nCol) = true
    have hb : Nat.blt i cfg.nCol = false := by
      cases h : Nat.blt i cfg.nCol
      · rfl
      · exact absurd ((Nat.blt_eq).mp h) (Nat.not_lt.mpr hi)
    rw [hb]
  | n _ _ hl hr =>
    exact batch_node (hl hi) (hr (Nat.le_trans hi (Nat.le_add_right i _)))

private theorem verifiedRows : batch cfg cc pp data 15 0 = true :=
  batch_node
    (batch_node
      (batch_node
        (batch_node
          (batch_node (batch_node passeds00 passeds01) (batch_node passeds02 passeds03))
          (batch_node (batch_node passeds04 passeds05) (batch_node passeds06 passeds07)))
        (batch_node
          (batch_node (batch_node passeds08 passeds09) (batch_node passeds10 passeds11))
          (batch_node (batch_node passeds12 passeds13) (batch_node passeds14 passeds15))))
      (batch_node
        (batch_node
          (batch_node (batch_node passeds16 passeds17) (batch_node passeds18 passeds19))
          (batch_node (batch_node passeds20 passeds21) (batch_node passeds22 passeds23)))
        (batch_node
          (batch_node (batch_node passeds24 passeds25) (batch_node passeds26 passeds27))
          (batch_node (batch_node passeds28 passeds29) (batch_node passeds30 passeds31)))))
    (batch_node
      (batch_node
        (batch_node
          (batch_node (batch_node passeds32 passeds33) (batch_node passeds34 passeds35))
          (batch_node (batch_node passeds36 passeds37) (batch_node passeds38 passeds39)))
        (batch_node
          (batch_node (batch_node passeds40 passeds41) (batch_node passeds42 passeds43))
          (batch_node (batch_node passeds44 passeds45) (batch_ge (by decide)))))
      (batch_ge (by decide)))

private theorem cfgValid : CfgValid cfg :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem cover_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (Nat.le_of_not_lt h) hc

private theorem cover_all : ∀ i, 0 ≤ i → i < PTable.numEntries →
    hit cfg.nCol cc PTable.entry sources i = true :=
  cover_split
    (cover_split
      (cover_split
        (cover_split (cover_split (hits_range cover0) (hits_range cover1024))
          (cover_split (hits_range cover2048) (hits_range cover3072)))
        (cover_split (cover_split (hits_range cover4096) (hits_range cover5120))
          (cover_split (hits_range cover6144) (hits_range cover7168))))
      (cover_split
        (cover_split (cover_split (hits_range cover8192) (hits_range cover9216))
          (cover_split (hits_range cover10240) (hits_range cover11264)))
        (cover_split (cover_split (hits_range cover12288) (hits_range cover13312))
          (cover_split (hits_range cover14336) (hits_range cover15360)))))
    (cover_split
      (cover_split
        (cover_split
          (cover_split (hits_range cover16384) (hits_range cover17408))
          (cover_split (hits_range cover18432) (hits_range cover19456)))
        (cover_split
          (cover_split (hits_range cover20480) (hits_range cover21504))
          (cover_split (hits_range cover22528) (hits_range cover23552))))
      (cover_split
        (cover_split
          (cover_split (hits_range cover24576) (hits_range cover25600))
          (cover_split (hits_range cover26624) (hits_range cover27648)))
        (cover_split
          (cover_split
            (cover_split (hits_range cover28672) (hits_range cover29696))
            (cover_split (hits_range cover30720) (hits_range cover31744)))
          (cover_split
            (cover_split
              (cover_split (hits_range cover32768) (hits_range cover33792))
              (cover_split (hits_range cover34816) (hits_range cover35840)))
            (cover_split
              (cover_split (hits_range cover36864) (hits_range cover37888))
              (cover_split
                (cover_split (hits_range cover38912) (hits_range cover39936))
                (cover_split
                  (cover_split (hits_range cover40960) (hits_range cover41984))
                  (hits_range cover43008))))))))

private theorem cover_good (i : Nat) (hi : i < PTable.numEntries) :
    ∃ j < cfg.nCol, colAt cc j = Rel.colId (PTable.entry i).1 (PTable.entry i).2 :=
  cover_good_of_hit (cover_all i (Nat.zero_le i) hi)

private theorem cover_bad (c : Nat) (hc : c ∈ Rel.badCols) :
    ∃ j < cfg.nCol, colAt cc j = c :=
  cover_bad_of_badHits badAll c hc

theorem f2Cert : Rel.F2Cert cfg PTable.entry PTable.numEntries :=
  Rel.f2Cert_of_stored cfg cfgValid PTable.entry PTable.numEntries
    data cc pp chart first second sized verifiedRows passedA passedB cover_good cover_bad

end Elkies29.Cert.Stored

namespace Conjectures.MathEncyclopedia.ExactRank29

open Elkies29.PTable Elkies29.Cert.Stored

private theorem entry_complete :
    ∀ p : ℕ, p.Prime → p ∉ Elkies29.Rel.badPrimes → p ≤ 532999 → ∀ r : ℕ, r < p →
      (p : ℤ) ∣ gZ.eval (r : ℤ) → ∃ i < numEntries, entry i = (p, r) :=
  entry_complete_of_chunks entry numEntries chunks
    (by decide +kernel) (by decide) (by decide) chunks_ok

private theorem cl2_le_22 :
    Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 22 :=
  card_classGroup_two_torsion_le_22 cfg entry numEntries (by decide) entry_complete f2Cert

theorem rank_elkies29 : Module.finrank ℤ elkies29.Point = 29 :=
  le_antisymm (rank_le_29_of_cl2 cl2_le_22) rank_ge_29

end Conjectures.MathEncyclopedia.ExactRank29

theorem Conjectures.MathEncyclopedia.ExactRank29 : (by
  classical
  exact
    Module.finrank ℤ (WeierstrassCurve.Affine.Point ({a₁ := 1, a₂ := 0, a₃ := 0, a₄ := -27006183241630922218434652145297453784768054621836357954737385, a₆ := 55258058551342376475736699591118191821521067032535079608372404779149413277716173425636721497} : WeierstrassCurve.Affine ℚ)) = 29) := by
  classical
  exact Conjectures.MathEncyclopedia.ExactRank29.rank_elkies29
