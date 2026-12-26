import Conjectures.MathEncyclopedia.ExactRank31.LowerBound
import Conjectures.MathEncyclopedia.ExactRank31.LocalDescent
import Conjectures.MathEncyclopedia.ExactRank31.Relations
import Conjectures.MathEncyclopedia.ExactRank31.Coverage
import Conjectures.MathEncyclopedia.ExactRank31.Project
import Conjectures.MathEncyclopedia.ExactRank31.Complement

namespace Elkies31.Cert.Stored

private theorem full_zero10 : full zero10 10 = true := by decide
private theorem full_data : full data 16 = true := by decide

private theorem batch_ge {t : Tree} {d i : Nat} (h : cfg.nCol ≤ i) :
    batch cfg cc pp t d i = true := by
  induction t generalizing d i with
  | b v =>
    change Bool.rec true (checked cfg cc pp i v) (Nat.blt i cfg.nCol) = true
    have hlt : Nat.blt i cfg.nCol = false :=
      Bool.eq_false_iff.mpr fun h1 => by rw [Nat.blt_eq] at h1; omega
    rw [hlt]
  | n l r ihl ihr =>
    change Bool.rec false
      (batch cfg cc pp r (Nat.sub d 1) (Nat.add i (Nat.shiftLeft 1 d)))
      (batch cfg cc pp l (Nat.sub d 1) i) = true
    rw [ihl h]
    exact ihr (Nat.le_trans h (Nat.le_add_right i (Nat.shiftLeft 1 d)))

private theorem batch_node {l r : Tree} {d i : Nat}
    (hl : batch cfg cc pp l d i = true)
    (hr : batch cfg cc pp r d (Nat.add i (Nat.shiftLeft 1 (d + 1))) = true) :
    batch cfg cc pp (.n l r) (d + 1) i = true := by
  change Bool.rec false
    (batch cfg cc pp r (Nat.sub (d + 1) 1) (Nat.add i (Nat.shiftLeft 1 (d + 1))))
    (batch cfg cc pp l (Nat.sub (d + 1) 1) i) = true
  have hs : Nat.sub (d + 1) 1 = d := Nat.add_sub_cancel d 1
  rw [hs, hl, hr]

private theorem verifiedRows : batch cfg cc pp data 15 0 = true :=
  (batch_node (batch_node (batch_node (batch_node (batch_node (batch_node passeds00 (batch_node passeds01a passeds01b)) (batch_node (batch_node passeds02a passeds02b) (batch_node passeds03a passeds03b))) (batch_node (batch_node (batch_node passeds04a passeds04b) (batch_node passeds05a passeds05b)) (batch_node (batch_node passeds06a passeds06b) (batch_node passeds07a passeds07b)))) (batch_node (batch_node (batch_node (batch_node passeds08a passeds08b) (batch_node passeds09a passeds09b)) (batch_node (batch_node passeds10a passeds10b) passeds11)) (batch_node (batch_node passeds12 passeds13) (batch_node passeds14 passeds15)))) (batch_node (batch_node (batch_node (batch_node passeds16 passeds17) (batch_node passeds18 passeds19)) (batch_node (batch_node passeds20 passeds21) (batch_node passeds22 passeds23))) (batch_node (batch_node (batch_node passeds24 passeds25) (batch_node passeds26 passeds27)) (batch_node (batch_node passeds28 passeds29) (batch_node passeds30 passeds31))))) (batch_node (batch_node (batch_node (batch_node (batch_node passeds32 passeds33) (batch_node passeds34 passeds35)) (batch_node (batch_node passeds36 passeds37) (batch_node passeds38 passeds39))) (batch_node (batch_node (batch_node passeds40 passeds41) (batch_node passeds42 passeds43)) (batch_node (batch_node passeds44 passeds45) (batch_node passeds46 passeds47)))) (batch_node (batch_node (batch_node (batch_node passeds48 passeds49) (batch_node passeds50 passeds51)) (batch_node (batch_node passeds52 passeds53) (batch_node passeds54 passeds55))) (batch_node (batch_node (batch_node passeds56 passeds57) (batch_node passeds58 passeds59)) (batch_node (batch_node passeds60 (batch_ge (by decide))) (batch_node (batch_ge (by decide)) (batch_ge (by decide))))))))

private theorem cfgValid : CfgValid cfg :=
  ⟨by decide, by decide, by decide, by decide⟩

private theorem cover_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (Nat.le_of_not_lt h) hc

private theorem cover_all : ∀ i, 0 ≤ i → i < PTable.numEntries →
    hit cfg.nCol cc PTable.entry sources i = true :=
  (cover_split (cover_split (cover_split (cover_split (cover_split (hits_range cover0) (cover_split (hits_range cover1024) (hits_range cover2048))) (cover_split (hits_range cover3072) (cover_split (hits_range cover4096) (hits_range cover5120)))) (cover_split (cover_split (hits_range cover6144) (cover_split (hits_range cover7168) (hits_range cover8192))) (cover_split (hits_range cover9216) (cover_split (hits_range cover10240) (hits_range cover11264))))) (cover_split (cover_split (cover_split (hits_range cover12288) (cover_split (hits_range cover13312) (hits_range cover14336))) (cover_split (hits_range cover15360) (cover_split (hits_range cover16384) (hits_range cover17408)))) (cover_split (cover_split (hits_range cover18432) (cover_split (hits_range cover19456) (hits_range cover20480))) (cover_split (hits_range cover21504) (cover_split (hits_range cover22528) (hits_range cover23552)))))) (cover_split (cover_split (cover_split (cover_split (hits_range cover24576) (cover_split (hits_range cover25600) (hits_range cover26624))) (cover_split (hits_range cover27648) (cover_split (hits_range cover28672) (hits_range cover29696)))) (cover_split (cover_split (hits_range cover30720) (cover_split (hits_range cover31744) (hits_range cover32768))) (cover_split (hits_range cover33792) (cover_split (hits_range cover34816) (hits_range cover35840))))) (cover_split (cover_split (cover_split (hits_range cover36864) (cover_split (hits_range cover37888) (hits_range cover38912))) (cover_split (hits_range cover39936) (cover_split (hits_range cover40960) (hits_range cover41984)))) (cover_split (cover_split (hits_range cover43008) (cover_split (hits_range cover44032) (hits_range cover45056))) (cover_split (cover_split (hits_range cover46080) (hits_range cover47104)) (cover_split (hits_range cover48128) (hits_range cover49152)))))))

private theorem cover_good (i : Nat) (hi : i < PTable.numEntries) :
    ∃ j < cfg.nCol, colAt cc j = Rel.colId (PTable.entry i).1 (PTable.entry i).2 :=
  cover_good_of_hit (cover_all i (Nat.zero_le i) hi)

private theorem cover_bad (c : Nat) (hc : c ∈ Rel.badCols) :
    ∃ j < cfg.nCol, colAt cc j = c :=
  cover_bad_of_badHits badAll c hc

theorem f2Cert : Rel.F2Cert cfg PTable.entry PTable.numEntries :=
  Rel.f2Cert_of_stored cfg cfgValid PTable.entry PTable.numEntries
    data cc pp chart first second full_data verifiedRows passedA passedB cover_good cover_bad

end Elkies31.Cert.Stored

namespace Conjectures.MathEncyclopedia.ExactRank31

open Elkies31.PTable Elkies31.Cert.Stored

private theorem cl2_le_20 :
    Nat.card {c : ClassGroup (NumberField.RingOfIntegers K) // c ^ 2 = 1} ≤ 2 ^ 20 :=
  card_classGroup_two_torsion_le_20 cfg entry numEntries (by decide) entry_complete f2Cert

theorem rank_curve31 : Module.finrank ℤ curve31.Point = 31 :=
  le_antisymm (rank_le_31_of_cl2 cl2_le_20) rank_ge_31

end Conjectures.MathEncyclopedia.ExactRank31

theorem Conjectures.MathEncyclopedia.ExactRank31 : (by
  classical
  exact
    Module.finrank ℤ (WeierstrassCurve.Affine.Point ({a₁ := 1, a₂ := 1, a₃ := 1, a₄ := -1284727764113567728281797636015784768866707681415849262157224232063, a₆ := 560368321454261339256859338901915312332769858684945406858043869199456710681989058863306170127006181} : WeierstrassCurve.Affine ℚ)) = 31) := by
  classical
  exact Conjectures.MathEncyclopedia.ExactRank31.rank_curve31
