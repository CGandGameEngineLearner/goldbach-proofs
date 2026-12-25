import Mathlib
import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.Base
import Conjectures.TriangleLogSaving.Oa01.Data
import Conjectures.TriangleLogSaving.Oa01.P1
import Conjectures.TriangleLogSaving.Oa01.P2
import Conjectures.TriangleLogSaving.Oa01.P3
import Conjectures.TriangleLogSaving.Oa01.P6
import Conjectures.TriangleLogSaving.Oa01.P7
import Conjectures.TriangleLogSaving.Oa01.P8

open Finset

namespace WOa01

lemma mem_I_mod : 94 ∈ I ∧ 95 ∈ I ∧ 138 ∈ I ∧ 140 ∈ I ∧ 175 ∈ I ∧ 176 ∈ I := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
lemma main_of_old (old : ℕ → Finset ℕ) (hold : ∀ i ∈ I, old i = r0 i)
    (A' B' : Finset ℕ) (hA : A' = A) (hB : B' = B) :
    open scoped Classical in
    letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
    let enc := fun U : Finset ℕ => Even (U ∩ A').card ∧ Even (U ∩ B').card
    let split := fun (i j a : ℕ) =>
      let H := old i ∪ old j
      H.powerset.filter fun U => a ∈ U ∧ 2 ≤ U.card ∧ U.card ≤ 7 ∧
        2 ≤ (H \ U).card ∧ (H \ U).card ≤ 7 ∧ enc U ∧ enc (H \ U)
    let space := split 94 95 19 ×ˢ (split 138 140 24 ×ˢ split 175 176 7)
    let tab' := fun (z : Finset ℕ × Finset ℕ × Finset ℕ) (i : ℕ) =>
      if i = 94 then z.1 else if i = 95 then (old 94 ∪ old 95) \ z.1 else
      if i = 138 then z.2.1 else if i = 140 then (old 138 ∪ old 140) \ z.2.1 else
      if i = 175 then z.2.2 else if i = 176 then (old 175 ∪ old 176) \ z.2.2 else old i
    let lin' := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
    let sep' := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
    let tri := fun z => ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, x ≠ y → x ≠ u → y ≠ u →
      2 ≤ (I.filter fun i => sep' (tab' z i) x y ∧ sep' (tab' z i) x u).card
    let quad := fun z => ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, ∀ v ∈ D,
      x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
      2 ≤ (I.filter fun i => sep' (tab' z i) x y ∧ ¬ sep' (tab' z i) u v).card
    let rankOK := fun z => ∀ e ∈ I, ∀ w : ℕ → ℝ,
      (∀ i ∈ I.erase e, lin' (tab' z i) w = 0) → ∀ x ∈ D, w x = 0
    let tested := space.filter fun z => tri z ∧ quad z ∧ rankOK z
    space.card = 446276 ∧ (space.filter tri).card = 256 ∧ (space.filter quad).card = 31232 ∧
      (space.filter fun z => tri z ∧ quad z).card = 64 ∧ tested.card = 64 := by
  subst hA; subst hB
  classical
  intro enc split space tab' lin' sep' tri quad rankOK tested
  have hH1 : old 94 ∪ old 95 = H1 := by rw [hold 94 mem_I_mod.1, hold 95 mem_I_mod.2.1, H_eqs.1]
  have hH2 : old 138 ∪ old 140 = H2 := by rw [hold 138 mem_I_mod.2.2.1, hold 140 mem_I_mod.2.2.2.1, H_eqs.2.1]
  have hH3 : old 175 ∪ old 176 = H3 := by rw [hold 175 mem_I_mod.2.2.2.2.1, hold 176 mem_I_mod.2.2.2.2.2, H_eqs.2.2]
  have hdecEq : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  have hsplit_eq (i j a : ℕ) (H : Finset ℕ) (hH : old i ∪ old j = H) :
      split i j a = splitB H a := by
    subst hH
    simp only [split, splitB, enc, encB, ← Nat.even_iff]
    congr!
  have hsp : space = S1F ×ˢ (S2F ×ˢ S3F) := by
    simp only [space, hsplit_eq 94 95 19 H1 hH1, hsplit_eq 138 140 24 H2 hH2,
      hsplit_eq 175 176 7 H3 hH3, split1_eq, split2_eq, split3_eq]
  have htab (z : Finset ℕ × Finset ℕ × Finset ℕ) (i : ℕ) (hi : i ∈ I) :
      tab' z i = tab z i := by
    simp only [tab', tab, ← hH1, ← hH2, ← hH3, ← hold i hi]
    congr!
  have htri_eq (z : Finset ℕ × Finset ℕ × Finset ℕ) : tri z ↔ triProp z := by
    unfold tri triProp
    refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun y => forall_congr' fun _ =>
      forall_congr' fun u => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    have hf : @Finset.filter ℕ (fun i => sep' (tab' z i) x y ∧ sep' (tab' z i) x u)
          (fun _ => Classical.propDecidable _) I =
        I.filter fun i => sep (tab z i) x y ∧ sep (tab z i) x u := by
      ext i; simp only [mem_filter]
      exact and_congr_right fun hi => by rw [htab z i hi]
    exact Iff.of_eq (congrArg (2 ≤ Finset.card ·) hf)
  have hquad_eq (z : Finset ℕ × Finset ℕ × Finset ℕ) : quad z ↔ quadProp z := by
    unfold quad quadProp
    refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun y => forall_congr' fun _ =>
      forall_congr' fun u => forall_congr' fun _ => forall_congr' fun v => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
    have hf : @Finset.filter ℕ (fun i => sep' (tab' z i) x y ∧ ¬ sep' (tab' z i) u v)
          (fun _ => Classical.propDecidable _) I =
        I.filter fun i => sep (tab z i) x y ∧ ¬ sep (tab z i) u v := by
      ext i; simp only [mem_filter]
      exact and_congr_right fun hi => by rw [htab z i hi]
    exact Iff.of_eq (congrArg (2 ≤ Finset.card ·) hf)
  have hrank_eq (z : Finset ℕ × Finset ℕ × Finset ℕ) : rankOK z ↔ rankOKProp z := by
    unfold rankOK rankOKProp
    refine forall_congr' fun e => forall_congr' fun _ => forall_congr' fun w => ?_
    have her : @Finset.erase ℕ (fun _ _ => Classical.propDecidable _) I e = I.erase e := by
      rw [hdecEq]
    have hpre : (∀ i ∈ @Finset.erase ℕ (fun _ _ => Classical.propDecidable _) I e, lin' (tab' z i) w = 0) ↔
        (∀ i ∈ I.erase e, lin (tab z i) w = 0) := by
      rw [her]
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      rw [htab z i (mem_of_mem_erase hi)]
      have hlin : lin' (tab z i) w = lin (tab z i) w := by
        unfold lin' lin; refine sum_congr rfl fun x _ => by split_ifs <;> rfl
      rw [hlin]
    exact imp_congr hpre Iff.rfl
  have hfilt_tri : @Finset.filter _ tri (fun _ => Classical.propDecidable _) space =
      S1TriF ×ˢ (S2TriF ×ˢ S3TriF) := by
    ext z; simp only [mem_filter, hsp, mem_product, htri_eq]
    constructor
    · rintro ⟨hz, ht⟩
      have hiff := (tri_iff (mem_product.mpr ⟨hz.1, mem_product.mpr hz.2⟩)).mp ht
      rw [← filter_eqs.1, ← filter_eqs.2.1, ← filter_eqs.2.2.1]
      exact ⟨mem_filter.mpr ⟨hz.1, hiff.1⟩, mem_filter.mpr ⟨hz.2.1, hiff.2.1⟩,
        mem_filter.mpr ⟨hz.2.2, hiff.2.2⟩⟩
    · rintro ⟨h1, h2, h3⟩
      rw [← filter_eqs.1] at h1; rw [← filter_eqs.2.1] at h2; rw [← filter_eqs.2.2.1] at h3
      have hz : z ∈ S1F ×ˢ (S2F ×ˢ S3F) :=
        mem_product.mpr ⟨(mem_filter.mp h1).1, mem_product.mpr ⟨(mem_filter.mp h2).1, (mem_filter.mp h3).1⟩⟩
      exact ⟨⟨(mem_product.mp hz).1, mem_product.mp (mem_product.mp hz).2⟩,
        (tri_iff hz).mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2, (mem_filter.mp h3).2⟩⟩
  have hfilt_quad : @Finset.filter _ quad (fun _ => Classical.propDecidable _) space =
      S1QuadF ×ˢ (S2F ×ˢ S3QuadF) := by
    ext z; simp only [mem_filter, hsp, mem_product, hquad_eq]
    constructor
    · rintro ⟨hz, hq⟩
      have hiff := (quad_iff (mem_product.mpr ⟨hz.1, mem_product.mpr hz.2⟩)).mp hq
      rw [← filter_eqs.2.2.2.1, ← filter_eqs.2.2.2.2.1]
      exact ⟨mem_filter.mpr ⟨hz.1, hiff.1⟩, hz.2.1, mem_filter.mpr ⟨hz.2.2, hiff.2⟩⟩
    · rintro ⟨h1, h2, h3⟩
      rw [← filter_eqs.2.2.2.1] at h1; rw [← filter_eqs.2.2.2.2.1] at h3
      have hz : z ∈ S1F ×ˢ (S2F ×ˢ S3F) :=
        mem_product.mpr ⟨(mem_filter.mp h1).1, mem_product.mpr ⟨h2, (mem_filter.mp h3).1⟩⟩
      exact ⟨⟨(mem_product.mp hz).1, mem_product.mp (mem_product.mp hz).2⟩,
        (quad_iff hz).mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h3).2⟩⟩
  have hfilt_tq : @Finset.filter _ (fun z => tri z ∧ quad z) (fun _ => Classical.propDecidable _) space =
      S1TQF ×ˢ (S2TQF ×ˢ S3TQF) := by
    ext z; simp only [mem_filter, hsp, mem_product, htri_eq, hquad_eq]
    constructor
    · rintro ⟨hz, ht, hq⟩
      have hti := (tri_iff (mem_product.mpr ⟨hz.1, mem_product.mpr hz.2⟩)).mp ht
      have hqi := (quad_iff (mem_product.mpr ⟨hz.1, mem_product.mpr hz.2⟩)).mp hq
      rw [← filter_eqs.2.2.2.2.2.1, ← filter_eqs.2.2.2.2.2.2.1, ← filter_eqs.2.2.2.2.2.2.2]
      exact ⟨mem_filter.mpr ⟨hz.1, hti.1, hqi.1⟩, mem_filter.mpr ⟨hz.2.1, hti.2.1⟩,
        mem_filter.mpr ⟨hz.2.2, hti.2.2, hqi.2⟩⟩
    · rintro ⟨h1, h2, h3⟩
      rw [← filter_eqs.2.2.2.2.2.1] at h1; rw [← filter_eqs.2.2.2.2.2.2.1] at h2; rw [← filter_eqs.2.2.2.2.2.2.2] at h3
      have hz : z ∈ S1F ×ˢ (S2F ×ˢ S3F) :=
        mem_product.mpr ⟨(mem_filter.mp h1).1, mem_product.mpr ⟨(mem_filter.mp h2).1, (mem_filter.mp h3).1⟩⟩
      exact ⟨⟨(mem_product.mp hz).1, mem_product.mp (mem_product.mp hz).2⟩,
        (tri_iff hz).mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2, (mem_filter.mp h3).2.1⟩,
        (quad_iff hz).mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h3).2.2⟩⟩
  have htested : tested = @Finset.filter _ (fun z => tri z ∧ quad z) (fun _ => Classical.propDecidable _) space := by
    ext z; simp only [tested, mem_filter]
    constructor
    · rintro ⟨hz, ht, hq, _⟩; exact ⟨hz, ht, hq⟩
    · rintro ⟨hz, ht, hq⟩
      have htq : z ∈ S1TQF ×ˢ (S2TQF ×ˢ S3TQF) := by
        rw [← hfilt_tq]
        exact (@mem_filter _ (fun z => tri z ∧ quad z) (fun _ => Classical.propDecidable _) space z).mpr ⟨hz, ht, hq⟩
      exact ⟨hz, ht, hq, (hrank_eq z).mpr (rankOK_of_tq htq)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp, card_product, card_product, split_cards.1, split_cards.2.1, split_cards.2.2.1]
  · rw [hfilt_tri, card_product, card_product, split_cards.2.2.2.1, split_cards.2.2.2.2.1, split_cards.2.2.2.2.2.1]
  · rw [hfilt_quad, card_product, card_product, split_cards.2.2.2.2.2.2.1, split_cards.2.1, split_cards.2.2.2.2.2.2.2.1]
  · rw [hfilt_tq, card_product, card_product, split_cards.2.2.2.2.2.2.2.2.1, split_cards.2.2.2.2.2.2.2.2.2.1, split_cards.2.2.2.2.2.2.2.2.2.2]
  · rw [htested, hfilt_tq, card_product, card_product, split_cards.2.2.2.2.2.2.2.2.1, split_cards.2.2.2.2.2.2.2.2.2.1, split_cards.2.2.2.2.2.2.2.2.2.2]

end WOa01

open WOa01 in
set_option maxHeartbeats 8000000 in
theorem Conjectures.TriangleLogSaving.Oa01 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272246198175345406899331438663584563424123507168591702442936227917108602116411916505246020432297500161024591567147655782855953851707147949884084206848414780207601377169799983350178454356231229303226102604034200386786305662762014855540775621890032757538417029431214407408623063930654521596696296968003588509433521036295444484436624405963096181728095666226315080065890053178911382035151087902067715974246367153806168231541202509632058251889990678099054238140380520045410961363216814659897908596336023519074040673362746790232153497452915190846801914302784609695205483125513248803193621467291579552168523214762818306214358599005439336712273092527528883594943482287415992034413147485267868506423132442393262910108794251371814433336394248289175752561347340722316122095578467494860857123502433062141277101260846922256264697004792473329735529205714835523865229946777331605208391250664617788342602941359563779778065734560912416956349497547278194690480589280207173850490565073106862193824428610130399945071264207737113996616493735990006210360602262076475525041216767435619127517221886278887893240124374112361596766192159529051376488289451661530219507286959948402500449178993623752531694897207535358731534330303337421382336409482214443923702096874570362132965151583819902921792522387804156934679931482496842278324261363958025334192786375590852816740796883086497705351160731606016406468937192668773374992826233889706807800651972414523618850928615473310454316180598573082428614842781352867978520535503407820039857572944994024271115813321021771506152406498106757271720395912475119061980899183854153354847855542852249684495665072361908872281823403504406342794005908237620308620896992077761244126654871011076125117958327342560788764326628913935651421909469285007894941786475594828466043265337489508488604722185327169490125144253532202205626758930147715120331951690932457901469238044725997608198642860877714255090643313655522386370964661393636241826334819965000357176425953629191424819965358726978255671467290847238989343455469912651762751045579645998049171464515842216699146381033966923774943663467075445634750355291234199236306003171224706225853026166323790732564139500862073523060587197856832167875791484646371797772991926173228585015917986961253250124603685770337153178205829339303517096994644109333216954322955230153283646153833375798591886551204748788380385782884165249200929840670986001836814550776250835829938926589014256209155474394934778121782722628702359968963562753
let old := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let split := fun (i j a : ℕ) =>
  let H := old i ∪ old j
  H.powerset.filter fun U => a ∈ U ∧ 2 ≤ U.card ∧ U.card ≤ 7 ∧
    2 ≤ (H \ U).card ∧ (H \ U).card ≤ 7 ∧ enc U ∧ enc (H \ U)
let space := split 94 95 19 ×ˢ (split 138 140 24 ×ˢ split 175 176 7)
let tab := fun (z : Finset ℕ × Finset ℕ × Finset ℕ) (i : ℕ) =>
  if i = 94 then z.1 else if i = 95 then (old 94 ∪ old 95) \ z.1 else
  if i = 138 then z.2.1 else if i = 140 then (old 138 ∪ old 140) \ z.2.1 else
  if i = 175 then z.2.2 else if i = 176 then (old 175 ∪ old 176) \ z.2.2 else old i
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tri := fun z => ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, x ≠ y → x ≠ u → y ≠ u →
  2 ≤ (I.filter fun i => sep (tab z i) x y ∧ sep (tab z i) x u).card
let quad := fun z => ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, ∀ v ∈ D,
  x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
  2 ≤ (I.filter fun i => sep (tab z i) x y ∧ ¬ sep (tab z i) u v).card
let rankOK := fun z => ∀ e ∈ I, ∀ w : ℕ → ℝ,
  (∀ i ∈ I.erase e, lin (tab z i) w = 0) → ∀ x ∈ D, w x = 0
let tested := space.filter fun z => tri z ∧ quad z ∧ rankOK z
space.card = 446276 ∧ (space.filter tri).card = 256 ∧ (space.filter quad).card = 31232 ∧
 (space.filter fun z => tri z ∧ quad z).card = 64 ∧ tested.card = 64) := by
  open scoped Classical in
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  exact main_of_old
    (fun i : ℕ => D.filter fun x => ∃ j ∈ Finset.range 6, (tapeVal / 2 ^ (8 * (6 * x + j))) % 256 = i + 1)
    (fun i hi => by
      rw [← old_eq_r0 i hi]
      ext x; simp only [Finset.mem_filter])
    _ _ (by ext x; simp [A, AL]) (by ext x; simp [B, BL])
