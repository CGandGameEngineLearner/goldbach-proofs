import Mathlib
import Conjectures.TriangleLogSaving.Oa05.Count


theorem Conjectures.TriangleLogSaving.Oa05 : (open scoped Classical in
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
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let survives := fun z (e : ℕ) => ∀ w v, pos w → pos v →
  (∀ i ∈ I.erase e, (lin (tab z i) w)^2 = (lin (tab z i) v)^2) → eqD w v
let strong := fun z => ∀ e ∈ I, survives z e
let cert := fun J : Finset ℕ => ∀ z ∈ tested, (∀ e ∈ J, survives z e) → strong z
(∀ J ∈ I.powerset, cert J → 17 ≤ J.card) ∧ ((I.powersetCard 17).filter cert).card = 700) := by
  intro D' I' tape' old' A' B' enc' split' space' tab' lin' sep' tri' quad' rankOK' tested' pos' eqD' survives' strong' cert'
  have hflt : ∀ {α : Type} (s : Finset α) (p : α → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter α p d1 s = @Finset.filter α p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hA : A' = OA05Proof.ASet := by
    ext x; simp only [A', OA05Proof.ASet, Finset.mem_insert, Finset.mem_singleton]
  have hB : B' = OA05Proof.BSet := by
    ext x; simp only [B', OA05Proof.BSet, Finset.mem_insert, Finset.mem_singleton]
  have hold : ∀ i, old' i = OA05Proof.oldRow i := fun i => by
    dsimp only [old', OA05Proof.oldRow, D', OA05Proof.D, tape', OA05Proof.tape]
    exact hflt _ _ _ _
  have htab : ∀ z i, tab' z i = OA05Proof.tabOf z i := fun z i => by
    dsimp only [tab', OA05Proof.tabOf]
    rw [hold 94, hold 95, hold 138, hold 140, hold 175, hold 176, hold i]
    split_ifs
    · rfl
    · ext x; rw [@Finset.mem_sdiff, Finset.mem_sdiff, @Finset.mem_union, Finset.mem_union]
    · rfl
    · ext x; rw [@Finset.mem_sdiff, Finset.mem_sdiff, @Finset.mem_union, Finset.mem_union]
    · rfl
    · ext x; rw [@Finset.mem_sdiff, Finset.mem_sdiff, @Finset.mem_union, Finset.mem_union]
    · rfl
  have hlin : ∀ U w, lin' U w = OA05Proof.linOf U w := fun U w => by
    dsimp only [lin', OA05Proof.linOf, D', OA05Proof.D]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have henc : ∀ U, enc' U ↔ OA05Proof.encPred U := fun U => by
    dsimp only [enc', OA05Proof.encPred]
    refine and_congr (Iff.of_eq (congrArg (fun S : Finset ℕ => Even S.card) ?_))
      (Iff.of_eq (congrArg (fun S : Finset ℕ => Even S.card) ?_))
    · ext x; rw [@Finset.mem_inter, Finset.mem_inter, hA]
    · ext x; rw [@Finset.mem_inter, Finset.mem_inter, hB]
  have hsplit : ∀ i j a U, U ∈ split' i j a ↔
      OA05Proof.splitCond (OA05Proof.oldRow i ∪ OA05Proof.oldRow j) a U := fun i j a U => by
    dsimp only [split', OA05Proof.splitCond]
    rw [@Finset.mem_filter, Finset.mem_powerset]
    have hsd : ∀ (S1 S2 : Finset ℕ), (∀ x, x ∈ S1 ↔ x ∈ S2) → S1 = S2 := fun _ _ h => Finset.ext h
    refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr ?_ (and_congr ?_ (and_congr (henc U) ?_))))))
    · simp only [Finset.subset_iff, @Finset.mem_union, hold]
    · exact Iff.of_eq (congrArg (fun S : Finset ℕ => 2 ≤ S.card)
        (hsd _ _ fun x => by simp only [@Finset.mem_sdiff, @Finset.mem_union, hold]))
    · exact Iff.of_eq (congrArg (fun S : Finset ℕ => S.card ≤ 7)
        (hsd _ _ fun x => by simp only [@Finset.mem_sdiff, @Finset.mem_union, hold]))
    · exact (henc _).trans (Iff.of_eq (congrArg OA05Proof.encPred
        (hsd _ _ fun x => by simp only [@Finset.mem_sdiff, @Finset.mem_union, hold])))
  have hspace : ∀ z, z ∈ space' ↔ OA05Proof.inSpaceP z := fun z => by
    dsimp only [space', OA05Proof.inSpaceP]
    rw [Finset.mem_product, Finset.mem_product, hsplit, hsplit, hsplit,
        OA05Proof.h0_eq, OA05Proof.h1_eq, OA05Proof.h2_eq]
  have htri : ∀ z, tri' z ↔ OA05Proof.triP z := fun z => by
    dsimp only [tri', OA05Proof.triP, D', OA05Proof.D, I', OA05Proof.I]
    refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun y => forall_congr' fun _ =>
      forall_congr' fun u => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => ?_
    refine Iff.of_eq (congrArg (fun S : Finset ℕ => 2 ≤ S.card) ?_)
    ext i; rw [@Finset.mem_filter, Finset.mem_filter]; simp only [sep', OA05Proof.sepP, htab]
  have hquad : ∀ z, quad' z ↔ OA05Proof.quadP z := fun z => by
    dsimp only [quad', OA05Proof.quadP, D', OA05Proof.D, I', OA05Proof.I]
    refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun y => forall_congr' fun _ =>
      forall_congr' fun u => forall_congr' fun _ => forall_congr' fun v => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
    refine Iff.of_eq (congrArg (fun S : Finset ℕ => 2 ≤ S.card) ?_)
    ext i; rw [@Finset.mem_filter, Finset.mem_filter]; simp only [sep', OA05Proof.sepP, htab]
  have hrank : ∀ z, rankOK' z ↔ OA05Proof.rankOKP z := fun z => by
    dsimp only [rankOK', OA05Proof.rankOKP, D', OA05Proof.D, I', OA05Proof.I]
    refine forall_congr' fun e => forall_congr' fun _ => forall_congr' fun w => ?_
    have her : ∀ i, i ∈ @Finset.erase ℕ (fun a b => Classical.propDecidable (a = b)) (Finset.range 179) e ↔
        i ∈ (Finset.range 179).erase e :=
      fun i => by rw [@Finset.mem_erase, Finset.mem_erase]
    constructor
    · intro h hall; exact h (fun i hi => by rw [htab, hlin]; exact hall i ((her i).mp hi))
    · intro h hall; exact h (fun i hi => by rw [← hlin, ← htab]; exact hall i ((her i).mpr hi))
  have htested : ∀ z, z ∈ tested' ↔ ∃ t : Fin 64, z = OA05Proof.tableOfIdx t := fun z => by
    dsimp only [tested']
    rw [@Finset.mem_filter, hspace, htri, hquad, hrank, OA05Proof.tested_iff_exists_table]
  have hsurv : ∀ z e, survives' z e ↔ OA05Proof.survivesP z e := fun z e => by
    dsimp only [survives', OA05Proof.survivesP, pos', eqD', D', OA05Proof.D, I', OA05Proof.I]
    refine forall_congr' fun w => forall_congr' fun v => forall_congr' fun _ => forall_congr' fun _ => ?_
    have her : ∀ i, i ∈ @Finset.erase ℕ (fun a b => Classical.propDecidable (a = b)) (Finset.range 179) e ↔
        i ∈ (Finset.range 179).erase e :=
      fun i => by rw [@Finset.mem_erase, Finset.mem_erase]
    constructor
    · intro h hsq; exact h (fun i hi => by simpa only [← hlin, ← htab] using hsq i ((her i).mp hi))
    · intro h hsq; exact h (fun i hi => by simpa only [htab, hlin] using hsq i ((her i).mpr hi))
  have hstrong : ∀ z, strong' z ↔ OA05Proof.strongP z := fun z => by
    dsimp only [strong', OA05Proof.strongP, I', OA05Proof.I]
    exact forall_congr' fun e => forall_congr' fun _ => hsurv z e
  have hcert : ∀ J, cert' J ↔ OA05Proof.certP J := fun J => by
    dsimp only [cert', OA05Proof.certP]
    constructor
    · intro hc t hst
      exact (hstrong _).mp (hc (OA05Proof.tableOfIdx t) ((htested _).mpr ⟨t, rfl⟩)
        (fun e he => (hsurv _ _).mpr (hst e he)))
    · intro hc z hz hst
      obtain ⟨t, rfl⟩ := (htested z).mp hz
      exact (hstrong _).mpr (hc t (fun e he => (hsurv _ _).mp (hst e he)))
  constructor
  · intro J hJp hJc
    have hJsub : J ⊆ OA05Proof.I := Finset.mem_powerset.mp hJp
    exact OA05Proof.hitsAll34_card_ge17 J ((OA05Proof.certP_iff_hitsAll34 J hJsub).mp ((hcert J).mp hJc))
  · refine Eq.trans ?_ OA05Proof.hitsAll34_card17_count
    apply congrArg Finset.card
    ext J
    rw [@Finset.mem_filter, @Finset.mem_filter]
    constructor
    · rintro ⟨hJ17, hJc⟩
      have hJsub : J ⊆ OA05Proof.I := (Finset.mem_powersetCard.mp hJ17).1
      exact ⟨hJ17, (OA05Proof.certP_iff_hitsAll34 J hJsub).mp ((hcert J).mp hJc)⟩
    · rintro ⟨hJ17, hh⟩
      have hJsub : J ⊆ OA05Proof.I := (Finset.mem_powersetCard.mp hJ17).1
      exact ⟨hJ17, (hcert J).mpr ((OA05Proof.certP_iff_hitsAll34 J hJsub).mpr hh)⟩
