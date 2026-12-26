import Mathlib
import Conjectures.TriangleLogSaving.Om02.Classify

namespace OMZero
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

lemma exceptional {C : Finset ℕ} (hc : One true C)
    (hf : ¬ injS goodS (insert C oldS)) : C = {88,92} := by
  by_contra hn
  exact hf ((goodS_iff hc.1).mpr ⟨(posS_iff hc.1).mp hc.2,hn⟩)

lemma fullRow {w v : ℕ → ℝ} (hs : RowsAgree 179 w v) :
    ∀ C ∈ oldS, equalSq w v C := by
  intro C hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  rw [equalSq,linS,linS,readout,readout]
  exact hs i (mem_erase.mpr ⟨(mem_range.mp hi : i < 179).ne,hi⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
lemma oldResult {H : Finset (Finset ℕ)} (hp : H ∈ cutsS.powersetCard 2)
    (hw : works true H) (hl : ¬ works false H) {e : ℕ} (he : e ∈ I)
    {w v} (h : col H (R e) w v) : result H (R e) w v := by
  obtain ⟨sub,hsize⟩ := mem_powersetCard.mp hp
  obtain ⟨C,B,ne,rfl⟩ := card_eq_two.mp hsize
  have hC : C ∈ cutsS := sub (by simp)
  have hB : B ∈ cutsS := sub (by simp)
  obtain ⟨c,hc,rfl⟩ := from_cut (must_one hC hB ne hw)
  obtain ⟨d,hd,rfl⟩ := from_cut (must_one (t := true) hB hC ne.symm (by rw [pair_comm B (pairSet c)]; exact hw))
  obtain ⟨ha,hb,hn,hs⟩ := h
  have ec := hs (pairSet c) (mem_erase.mpr
    ⟨fun eq => new_cut hC (eq.symm ▸ mem_image_of_mem R he),by simp⟩)
  have ed := hs (pairSet d) (mem_erase.mpr
    ⟨fun eq => new_cut hB (eq.symm ▸ mem_image_of_mem R he),by simp⟩)
  have hrs : RowsAgree e w v := by
    intro i hi
    obtain ⟨hne,hI⟩ := mem_erase.mp hi
    rw [← readout,← readout]
    exact hs _ (mem_erase.mpr ⟨fun eq => hne (OA07Frame.distinct hI he eq),
      mem_union_left _ (mem_image_of_mem R hI)⟩)
  obtain ⟨p,hp',her,hr,hf⟩ := match_pattern he ha hb hn hrs
  have h179 : p.er ≠ 179 := by
    intro h179
    rw [h179] at hr
    have force {u : Edge} (hu : u ∈ candidates true) (huv : equalSq w v (pairSet u)) :
        pairSet u = {88,92} := by
      apply exceptional (one hu)
      intro hi
      apply hn (hi w v ha hb ?_)
      intro U hU
      rcases mem_insert.mp hU with rfl|hm
      · exact huv
      · exact fullRow hr _ hm
    exact ne ((force hc ec).trans (force hd ed).symm)
  have s : Seen p w v := ⟨hp',ha,hb,hn,hr,hf⟩
  rw [← her.resolve_right h179]
  rcases s.oneWeak hc hd ne hw ec ed with a|a
  · exact oriented s h179 hc hd ne hl ec ed a
  · rw [pair_comm]
    exact oriented s h179 hd hc ne.symm (by rwa [pair_comm]) ed ec a

lemma newResult {H : Finset (Finset ℕ)} (hp : H ∈ cutsS.powersetCard 2)
    (hw : works true H) {E} (he : E ∈ H) (hf : ¬ injS goodS ((oldS ∪ H).erase E)) :
    H.erase E = {{88,92}} ∧ exactZ H E {49} := by
  obtain ⟨sub,hsize⟩ := mem_powersetCard.mp hp
  have hcard : (H.erase E).card = 1 := by rw [card_erase_of_mem he,hsize]
  obtain ⟨C,hC⟩ := card_eq_one.mp hcard
  have hc : C ∈ cutsS := sub (mem_of_mem_erase (hC.symm ▸ mem_singleton_self C : C ∈ H.erase E))
  have hE := new_cut (sub he)
  have heq : (oldS ∪ H).erase E = insert C oldS := by
    ext U
    have hm : (U ≠ E ∧ U ∈ H) ↔ U = C := by rw [← mem_erase,hC,mem_singleton]
    simp only [mem_erase,mem_union,mem_insert]
    grind
  have hh := hw E (mem_union_right _ he)
  rw [heq] at hh hf
  have hc' := exceptional ⟨hc,hh⟩ hf
  subst C
  refine ⟨hC,?_,?_⟩
  · rintro w v ⟨ha,hb,hn,hs⟩ x hx
    rw [heq] at hs
    rw [mem_singleton.mp hx]
    exact exc_vanish_49 ha hb hn hs
  · obtain ⟨p,hp',hs⟩ := List.any_eq_true.mp newAudit
    obtain ⟨he',hm⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨a,b,ha,hb,hn,hr,hpos,hcut,_⟩ :=
      realize hp' (c := (88,92)) (by unfold Basic D; decide) hm
    rw [show p.er = 179 from beq_iff_eq.mp he'] at hr
    rw [baseZero] at hpos
    refine ⟨a,b,⟨ha,hb,hn,?_⟩,hpos⟩
    rw [heq]
    intro U hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hcut
    · exact fullRow hr _ hu


lemma solve {H : Finset (Finset ℕ)} (hp : H ∈ cutsS.powersetCard 2) (hw : works true H)
    {E : Finset ℕ} (he : E ∈ oldS ∪ H) (hf : ¬ injS goodS ((oldS ∪ H).erase E)) :
    (E = R 118 ∧ ∃ C ∈ arms, H ∩ arms = {C} ∧ exactZ H E (R 105 \ C)) ∨
    ((E = R 177 ∨ (E ∈ H ∧ H.erase E = {{88,92}})) ∧ exactZ H E {49}) := by

  rcases mem_union.mp he with ho|hn
  · obtain ⟨e,hei,rfl⟩ := mem_image.mp ho
    have hl : ¬ works false H := fun h => hf (h (R e) (mem_union_left _ (mem_image_of_mem R hei)))
    obtain ⟨w,v,hw',hv',heq,hn⟩ : ∃ w v, goodS w ∧ goodS v ∧
        (∀ C ∈ (oldS ∪ H).erase (R e), (linS C w)^2 = (linS C v)^2) ∧ ¬ eqDS w v := by
      unfold injS at hf
      push Not at hf
      exact hf
    obtain ⟨Z,ht,_,hex⟩ := oldResult hp hw hl hei (w := w) (v := v) ⟨hw',hv',hn,heq⟩
    have hZ : exactZ H (R e) Z := by
      refine ⟨?_,hex⟩
      intro a b hab
      obtain ⟨T,ht',hz,_⟩ := oldResult hp hw hl hei hab
      rw [unique ht ht']
      exact hz
    rcases ht with ⟨hr,C,hC,hi,rfl⟩|⟨hr,rfl⟩
    · exact Or.inl ⟨hr,C,hC,hi,hZ⟩
    · exact Or.inr ⟨Or.inl hr,hZ⟩
  · obtain ⟨hm,hz⟩ := newResult hp hw hn hf
    exact Or.inr ⟨Or.inr ⟨hn,hm⟩,hz⟩

end
end OMZero


set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem Conjectures.TriangleLogSaving.Om02 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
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
let pairs := cuts.powersetCard 2
let lost := pairs.filter fun H => works pos H ∧ ¬ works good H
let arms : Finset (Finset ℕ) := {{139,141},{141,142},{141,151}}
let col := fun (H : Finset (Finset ℕ)) (E : Finset ℕ) (w v : ℕ → ℝ) =>
  good w ∧ good v ∧ ¬ eqD w v ∧ ∀ C ∈ (old ∪ H).erase E, (lin C w)^2 = (lin C v)^2
let exactZ := fun H E (Z : Finset ℕ) =>
  (∀ w v, col H E w v → ∀ x ∈ Z, w x = 0 ∧ v x = 0) ∧
  ∃ w v, col H E w v ∧ ∀ x ∈ D \ Z, 0 < w x ∧ 0 < v x
∀ H ∈ lost, ∀ E ∈ old ∪ H, ¬ inj good ((old ∪ H).erase E) →
  (E = r 118 ∧ ∃ C ∈ arms, H ∩ arms = {C} ∧ exactZ H E (r 105 \ C)) ∨
  ((E = r 177 ∨ (E ∈ H ∧ H.erase E = {{88,92}})) ∧ exactZ H E {49})) := by
  intro D' I' tape' r' lin' pos' good' eqD' A' B' enc' old' cuts' inj' works' pairs' lost' arms' col' exactZ'
  have filters (s : Finset ℕ) (p : ℕ → Prop) (d e : DecidablePred p) :
      @Finset.filter ℕ p d s = @Finset.filter ℕ p e s := by
    rw [Subsingleton.elim d e]
  have row (i : ℕ) (hi : i ∈ OA07Frame.I) : r' i = OA07Frame.R i := by
    refine Eq.trans (b := OA07Frame.oldRow i) ?_ (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))
    dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
    exact filters _ _ _ _
  have oldEq : old' = OF02Frame.oldS := by
    ext U
    simp only [old', OF02Frame.oldS, I', OA07Frame.I, Finset.mem_image]
    exact exists_congr fun i => and_congr_right fun hi => by rw [row i hi]
  have aEq : A' = OF02Frame.ASet := by
    ext i
    simp only [A', OF02Frame.ASet, @Finset.mem_insert, Finset.mem_singleton]
  have bEq : B' = OF02Frame.BSet := by
    ext i
    simp only [B', OF02Frame.BSet, @Finset.mem_insert, Finset.mem_singleton]
  have encEq (C : Finset ℕ) : enc' C ↔ OF02Frame.encS C := by
    dsimp only [enc', OF02Frame.encS]
    apply and_congr <;> apply iff_of_eq <;> apply congrArg Even <;> apply congrArg Finset.card <;>
      ext i <;> simp only [@Finset.mem_inter, aEq, bEq]
  have cutsEq : cuts' = OF02Frame.cutsS := by
    ext C
    dsimp only [cuts', OF02Frame.cutsS]
    rw [@Finset.mem_filter, @Finset.mem_filter, encEq, oldEq, show D' = OA07Frame.D from rfl]
  have linEq : lin' = OF02Frame.linS := by
    funext U w
    dsimp only [lin', OF02Frame.linS, D', OA07Frame.D]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ U <;> simp [hi]
  have goodEq : good' = OF02Frame.goodS := by
    funext w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    <;> rw [filters (Finset.range 171) (fun i => 0 < w i) _ (Classical.decPred _)]
  have eqDEq : eqD' = OF02Frame.eqDS := rfl
  have posEq : pos' = OF04.domain true := rfl
  have injEq : inj' = OF02Frame.injS := by
    funext p F
    simp only [inj', OF02Frame.injS, linEq, eqDEq]
  -- Name the standard operations before restoring the template's local instance.
  let family (H : Finset (Finset ℕ)) := OF02Frame.oldS ∪ H
  let removed (H : Finset (Finset ℕ)) (E : Finset ℕ) := (family H).erase E
  let interArms (H : Finset (Finset ℕ)) := H ∩ OMZero.arms
  let subRow (C : Finset ℕ) := OA07Frame.R 105 \ C
  let rem (H : Finset (Finset ℕ)) (E : Finset ℕ) := H.erase E
  let pair (x y : ℕ) : Finset ℕ := {x,y}
  have at118 := row 118 (by decide)
  have at177 := row 177 (by decide)
  have at105 := row 105 (by decide)
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  have famEq (H : Finset (Finset ℕ)) : old' ∪ H = family H := by
    ext C
    simp only [family, @Finset.mem_union, oldEq]
  have eraseEq (H : Finset (Finset ℕ)) (E : Finset ℕ) :
      (old' ∪ H).erase E = removed H E := by
    ext C
    simp only [removed, @Finset.mem_erase, famEq]
  have workEq (H : Finset (Finset ℕ)) : works' pos' H ↔ OF04.works true H := by
    dsimp only [works']
    simp only [injEq, posEq, eraseEq]
    simp only [famEq]
    <;> exact Iff.rfl
  have colEq (H : Finset (Finset ℕ)) (E : Finset ℕ) (w v : ℕ → ℝ) :
      col' H E w v ↔ OMZero.col H E w v := by
    dsimp only [col']
    simp only [goodEq, eqDEq, eraseEq, linEq]
    <;> exact Iff.rfl
  have zEq (H : Finset (Finset ℕ)) (E Z : Finset ℕ) :
      exactZ' H E Z ↔ OMZero.exactZ H E Z := by
    simp only [exactZ', OMZero.exactZ, colEq, @Finset.mem_sdiff, D', OA07Frame.D]
  have pairEq (x y : ℕ) : ({x,y} : Finset ℕ) = pair x y := by
    ext i
    simp only [pair, @Finset.mem_insert, Finset.mem_singleton]
  have armsEq : arms' = OMZero.arms := by
    ext C
    simp only [arms', OMZero.arms, @Finset.mem_insert, Finset.mem_singleton, pairEq]
    <;> rfl
  have interEq (H : Finset (Finset ℕ)) : H ∩ arms' = interArms H := by
    ext C
    simp only [interArms, @Finset.mem_inter, armsEq]
  have subEq (C : Finset ℕ) : r' 105 \ C = subRow C := by
    ext x
    simp only [subRow, @Finset.mem_sdiff, at105]
  have remEq (H : Finset (Finset ℕ)) (E : Finset ℕ) : H.erase E = rem H E := by
    ext C
    simp only [rem, @Finset.mem_erase]
  intro H hH E hE hf
  dsimp only [lost', pairs'] at hH
  rw [@Finset.mem_filter, cutsEq, workEq] at hH
  rw [famEq] at hE
  rw [injEq, goodEq, eraseEq] at hf
  have ans := OMZero.solve (H := H) hH.1 hH.2.1 (E := E) hE hf
  simp only [zEq, at118, at177, subEq, interEq, remEq]
  simp only [armsEq, pairEq]
  exact ans
