import Mathlib

import Conjectures.TriangleLogSaving.Of05.Failures

/- The finite classification and directional lemmas are provided by the
   verified OF01, OF02 and OF05 developments. The nine pairs below are
   certified by a cover of the patterns and a private witness for each pair. -/
namespace NineReadings
open OA07Frame OF02Frame OF05 Finset

def pairs : List (ℕ × ℕ) :=
  [(88,92), (103,106), (0,38), (0,35), (0,65), (0,68), (0,41), (0,29), (44,51)]

def row (x : ℕ × ℕ) : Finset ℕ := {x.1, x.2}
def H : Finset (Finset ℕ) := (pairs.map row).toFinset

def legal (x : ℕ × ℕ) : Bool :=
  decide (x.1 < 171 ∧ x.2 < 171 ∧ x.1 ≠ x.2) &&
  (maskA.testBit x.1 == maskA.testBit x.2) &&
  (maskB.testBit x.1 == maskB.testBit x.2) && !oldPair x.1 x.2

def cover (p : Pattern) : Bool :=
  (p.er != 0) && pairs.any (fun x => passes p x.1 x.2) &&
  (p.er != 179 || (passes p 44 51 && passes p 103 106))

def privateTest (x : ℕ × ℕ) (p : Pattern) : Bool :=
  decide (p.er < 179) && pairs.all (fun y => x == y || p.d y.1 + p.d y.2 == 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma admissible : pairs.all legal = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma checked : patterns.all cover = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma privateChecked : pairs.all (fun x => patterns.any (privateTest x)) = true := by
  decide +kernel

lemma size : 9 ≤ H.card := by decide +kernel
lemma special : ({88,92} : Finset ℕ) ∈ H := by decide +kernel

open scoped Classical
set_option maxRecDepth 8192 in
lemma legal_spec {x : ℕ × ℕ} (hx : x ∈ pairs) :
    (x.1 ∈ D ∧ x.2 ∈ D ∧ x.1 ≠ x.2) ∧ row x ∈ cutsS := by
  have h := List.all_eq_true.mp admissible x hx
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨ha,hb,hab⟩,hA⟩,hB⟩,ho⟩ := h
  have ha' : x.1 ∈ D := mem_range.mpr ha
  have hb' : x.2 ∈ D := mem_range.mpr hb
  refine ⟨⟨ha',hb',hab⟩,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨pair_sub ha' hb', card_pair hab⟩, (enc_pair_iff ha' hb' hab).mpr ⟨hA,hB⟩, ?_⟩⟩
  intro hh
  have hpos := (oldPair_iff (b := x.2) ha').mpr hh
  rw [ho] at hpos
  exact Bool.false_ne_true hpos

lemma inH {x : ℕ × ℕ} (hx : x ∈ pairs) : row x ∈ H :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hx)

lemma fromH {C : Finset ℕ} (hC : C ∈ H) : ∃ x ∈ pairs, row x = C :=
  List.mem_map.mp (List.mem_toFinset.mp hC)

lemma subset : H ⊆ cutsS := by
  intro C hC
  obtain ⟨x,hx,rfl⟩ := fromH hC
  exact (legal_spec hx).2

lemma fresh {C : Finset ℕ} (hC : C ∈ H) : C ∉ oldS :=
  (mem_filter.mp (subset hC)).2.2

def works (J : Finset (Finset ℕ)) : Prop :=
  ∀ E ∈ oldS ∪ J, injS goodS ((oldS ∪ J).erase E)

lemma cover_spec {p : Pattern} (hp : p ∈ patterns) :
    (p.er ≠ 0 ∧ ∃ x ∈ pairs, passes p x.1 x.2 = true) ∧
    (p.er ≠ 179 ∨ passes p 44 51 = true ∧ passes p 103 106 = true) := by
  have h := List.all_eq_true.mp checked p hp
  simpa only [cover, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.any_eq_true] using h

set_option maxRecDepth 8192 in
lemma complete : works H := by
  intro E hE w v hw hv hs
  by_contra hn
  have agree {e : ℕ} (h : ∀ i ∈ I.erase e, R i ≠ E) : RowsAgree e w v := by
    intro i hi
    rw [← readout, ← readout]
    exact hs (R i) (mem_erase.mpr ⟨h i hi, mem_union_left _
      (mem_image_of_mem R (mem_erase.mp hi).2)⟩)
  have kill {p : Pattern} (hp : p ∈ patterns)
      (hr : RowsAgree p.er w v) (hf : Flipped p.er w v = p.flips.toFinset)
      (x : ℕ × ℕ) (hx : x ∈ pairs) (ht : passes p x.1 x.2 = true) (hne : row x ≠ E) :
      False := by
    obtain ⟨ha,hb,hab⟩ := (legal_spec hx).1
    exact rules_out hp ha hb hab ht hw hv hn hr hf
      (hs _ (mem_erase.mpr ⟨hne, mem_union_right _ (inH hx)⟩))
  rcases mem_union.mp hE with ho | hnw
  · obtain ⟨e,he,hEq⟩ := mem_image.mp ho
    have hr : RowsAgree e w v := by
      apply agree
      intro i hi h
      exact (mem_erase.mp hi).1 (distinct (mem_erase.mp hi).2 he (h.trans hEq.symm))
    obtain ⟨p,hp,_,hr',hf⟩ := match_pattern he hw hv hn hr
    obtain ⟨x,hx,ht⟩ := (cover_spec hp).1.2
    exact kill hp hr' hf x hx ht (fun h => fresh (inH hx) (h.symm ▸ ho))
  · have hr : RowsAgree 0 w v := by
      apply agree
      intro i hi h
      exact fresh hnw (mem_image.mpr ⟨i, (mem_erase.mp hi).2, h⟩)
    have h0 : 0 ∈ I := by decide
    obtain ⟨p,hp,he,hr',hf⟩ := match_pattern h0 hw hv hn hr
    have hm := cover_spec hp
    have h179 := he.resolve_left hm.1.1
    obtain ⟨h1,h2⟩ := hm.2.resolve_left (not_not.mpr h179)
    by_cases heq : row (44,51) = E
    · exact kill hp hr' hf (103,106) (by decide) h2
        (fun h => (by decide : row (103,106) ≠ row (44,51)) (h.trans heq.symm))
    · exact kill hp hr' hf (44,51) (by decide) h1 heq

set_option maxRecDepth 8192 in
lemma necessary {C : Finset ℕ} (hC : C ∈ H) : ¬ works (H.erase C) := by
  intro hh
  obtain ⟨x,hx,rfl⟩ := fromH hC
  obtain ⟨p,hp,hcheck⟩ := List.any_eq_true.mp (List.all_eq_true.mp privateChecked x hx)
  simp only [privateTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hcheck
  have he : p.er ∈ I := mem_range.mpr hcheck.1
  obtain ⟨_,_,w,v,hw,hv,hn,hs,hf,_⟩ := OF01Proof.pos_witness_of_mem_P20 (index_ok hp)
  obtain ⟨c,_,hd⟩ := scaled hp hn hf
  apply hn
  apply hh (R p.er) (mem_union_left _ (mem_image_of_mem R he)) w v
    (goodS_of_posS hw) (goodS_of_posS hv)
  intro U hU
  obtain ⟨hne,hmem⟩ := mem_erase.mp hU
  rcases mem_union.mp hmem with ho | hnw
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp ho
    rw [linS, linS, readout, readout]
    exact hs i (mem_erase.mpr ⟨fun h => hne (congrArg R h),hi⟩)
  · obtain ⟨hne',hh'⟩ := mem_erase.mp hnw
    obtain ⟨y,hy,rfl⟩ := fromH hh'
    have hzero := (hcheck.2 y hy).resolve_left (fun h => hne' (congrArg row h.symm))
    obtain ⟨ha,hb,hab⟩ := (legal_spec hy).1
    have heq := pair_delta (verified_mem hp) ha hb hab hd
    rw [hzero, Int.cast_zero, mul_zero] at heq
    exact congrArg (fun r : ℝ => r ^ 2) (sub_eq_zero.mp heq)

end NineReadings


-- The conversion to the fixed definitions follows Of05 and Of02.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in

theorem Conjectures.TriangleLogSaving.Oo05 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
let works := fun p (H : Finset (Finset ℕ)) =>
  ∀ E ∈ old ∪ H, inj p ((old ∪ H).erase E)
let essential := fun p (H : Finset (Finset ℕ)) =>
  works p H ∧ ∀ C ∈ H, ¬ works p (H.erase C)
∃ H ∈ cuts.powerset, 9 ≤ H.card ∧ essential good H ∧
  ∃ C ∈ H, ¬ inj good (insert C old)) := by
  intro D' I' tape' r' lin' good' eqD' A' B' enc' old' cuts' inj' works' essential'
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hA : A' = OF02Frame.ASet := by
    ext x; simp only [A', OF02Frame.ASet, Finset.mem_insert, Finset.mem_singleton]
  have hB : B' = OF02Frame.BSet := by
    ext x; simp only [B', OF02Frame.BSet, Finset.mem_insert, Finset.mem_singleton]
  have hrow : ∀ i ∈ OA07Frame.I, r' i = OA07Frame.R i := fun i hi => by
    have h1 : r' i = OA07Frame.oldRow i := by
      dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
      exact hflt _ _ _ _
    exact h1.trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))
  have hold : old' = OF02Frame.oldS := by
    ext U
    simp only [old', OF02Frame.oldS, I', OA07Frame.I, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hrow i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hrow i hi⟩
  have henc : ∀ U, enc' U ↔ OF02Frame.encS U := by
    intro U
    dsimp only [enc', OF02Frame.encS]
    exact and_congr
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hA]))))
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hB]))))
  have hcuts : cuts' = OF02Frame.cutsS := by
    ext C
    dsimp only [cuts', OF02Frame.cutsS]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    refine and_congr Iff.rfl (and_congr (henc C) (by rw [hold]))
  have hlin : ∀ U w, lin' U w = OF02Frame.linS U w := by
    intro U w
    dsimp only [lin', OF02Frame.linS, D', OA07Frame.D]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hgood_eq : ∀ w, good' w ↔ OF02Frame.goodS w := by
    intro w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    rw [hflt (Finset.range 171) (fun x => 0 < w x) _ (Classical.decPred _)]

  have hinj : ∀ H, inj' good' H ↔ OF02Frame.injS OF02Frame.goodS H := by
    intro H
    constructor
    · intro h w v hw hv hsq
      exact h w v ((hgood_eq w).mpr hw) ((hgood_eq v).mpr hv) fun C hC => by
        rw [hlin,hlin]; exact hsq C hC
    · intro h w v hw hv hsq
      exact h w v ((hgood_eq w).mp hw) ((hgood_eq v).mp hv) fun C hC => by
        rw [← hlin,← hlin]; exact hsq C hC
  have he : ∀ (J : Finset (Finset ℕ)) E,
      (@Finset.erase _ (fun a b => Classical.propDecidable (a = b)) J E) = J.erase E := by
    intro J E
    ext U
    rw [@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_erase]
  have hw : ∀ J, works' good' J ↔ NineReadings.works J := by
    intro J
    dsimp only [works', NineReadings.works]
    refine forall_congr' fun E => imp_congr ?_ ?_
    · rw [@Finset.mem_union, @Finset.mem_union, hold]
    · rw [hinj]
      apply iff_of_eq
      apply congrArg (OF02Frame.injS OF02Frame.goodS)
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]
  refine ⟨NineReadings.H, Finset.mem_powerset.mpr ?_, NineReadings.size, ⟨(hw _).mpr
    NineReadings.complete, ?_⟩, {88,92}, ?_, ?_⟩
  · rw [hcuts]
    exact NineReadings.subset
  · intro C hC hh
    have h := (hw _).mp hh
    rw [he] at h
    exact NineReadings.necessary hC h
  · exact NineReadings.special
  · rw [hinj, hold]
    have hi : ∀ C : Finset ℕ,
        (@insert _ _ (@Finset.instInsert _ fun a b => Classical.propDecidable (a = b))
          C OF02Frame.oldS) = insert C OF02Frame.oldS := by
      intro C
      ext U
      rw [@Finset.mem_insert _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_insert]
    rw [hi]
    exact OF02Frame.exc_not_goodS
