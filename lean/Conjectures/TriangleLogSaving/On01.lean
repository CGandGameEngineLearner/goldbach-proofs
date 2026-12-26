import Mathlib
import Conjectures.TriangleLogSaving.On01.Summary

/- The decoding and domain identification adapt the proof of OF03
   (kanfanle233, Apache-2.0). The conclusion and the finite argument
   are specific to this problem.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f9706ca57/lean/Conjectures/TriangleLogSaving/Of03.lean -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in

theorem Conjectures.TriangleLogSaving.On01 : (open scoped Classical in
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
let fails := fun p (H : Finset (Finset ℕ)) =>
  I.filter fun e => ¬ inj p ((old.erase (r e)) ∪ H)
let hit := fun (p : (ℕ → ℝ) → Prop) (e : ℕ) (G : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∃ w v, p w ∧ p v ∧ ¬ eqD w v ∧
    (∀ C ∈ ((I.erase e).image r) ∪ H, (lin C w)^2 = (lin C v)^2) ∧
    ((I.erase e).filter fun i => lin (r i) w ≠ lin (r i) v) = G ∧
    (e = 179 ∨ lin (r e) w ≠ lin (r e) v)
let arms : Finset (Finset ℕ) := {{139,141},{141,142},{141,151}}
let win := (cuts.powersetCard 2).filter (works good)
let loc := win.filter fun H => ∃ e ∈ I, ∀ C ∈ H, e ∈ fails good {C}
let same := win.filter fun H => ∃ e ∈ I, ∃ G ∈ I.powerset, ∀ C ∈ H, hit good e G {C}
loc.card = 17845 ∧ same.card = 1589 ∧
  (same.filter fun H => ∃ x ∈ D, ∀ C ∈ H, x ∈ C) = arms.powersetCard 2) := by
  intro D' I' tape' r' lin' good' eqD' A' B' enc' old' cuts' inj' works' fails' hit' arms' win' loc' same'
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
  have hgood_eq : ∀ w, good' w ↔ OF04.domain false w := by
    intro w
    change good' w ↔ OF02Frame.goodS w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    rw [hflt (Finset.range 171) (fun x => 0 < w x) _ (Classical.decPred _)]
  have hinj : ∀ (t : Bool) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ OF04.domain t w) →
      ∀ H, inj' p H ↔ OF02Frame.injS (OF04.domain t) H := by
    intro t p hp H
    constructor
    · intro h w v hw hv hsq
      exact h w v ((hp w).mpr hw) ((hp v).mpr hv) fun C hC => by
        rw [hlin, hlin]; exact hsq C hC
    · intro h w v hw hv hsq
      exact h w v ((hp w).mp hw) ((hp v).mp hv) fun C hC => by
        rw [← hlin, ← hlin]; exact hsq C hC
  have hworks : ∀ (t : Bool) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ OF04.domain t w) →
      ∀ H, works' p H ↔ OF04.works t H := by
    intro t p hp H
    dsimp only [works', OF04.works]
    constructor
    · intro h E hE
      have hi := (hinj t p hp _).mp (h E (by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [hold]))
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]
    · intro h E hE
      have hE' : E ∈ OF02Frame.oldS ∪ H := by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [← hold]
      have hi := (hinj t p hp _).mpr (h E hE')
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]

  have win_eq : win' = OF04.solutions false := by
    ext H
    dsimp only [win', OF04.solutions]
    rw [@Finset.mem_filter, @Finset.mem_filter, hcuts, hworks false good' hgood_eq]
  have score_eq (i : ℕ) (hi : i ∈ OA07Frame.I) (w : ℕ → ℝ) :
      lin' (r' i) w = OA07Frame.score w i := by
    rw [hlin, hrow i hi, OF02Frame.linS, OA07Frame.readout]
  have fail_eq (e : ℕ) (he : e ∈ OA07Frame.I) (C : Finset ℕ) :
      e ∈ fails' good' {C} ↔ e ∈ OF05.bad C := by
    dsimp only [fails', OF05.bad]
    rw [@Finset.mem_filter, @Finset.mem_filter, hinj false good' hgood_eq]
    refine and_congr Iff.rfl (not_congr ?_)
    apply iff_of_eq
    apply congrArg (OF02Frame.injS OF02Frame.goodS)
    ext U
    simp only [@Finset.mem_union, @Finset.mem_erase, hold, hrow e he, OF02Frame.oldS,
      @Finset.mem_singleton, @Finset.mem_insert, @Finset.mem_image]
    constructor
    · rintro (⟨ne,i,hi,rfl⟩|h)
      · exact .inr ⟨i,⟨fun h => ne (congrArg OA07Frame.R h),hi⟩,rfl⟩
      · exact .inl h
    · rintro (h|⟨i,⟨ne,hi⟩,rfl⟩)
      · exact .inr h
      · exact .inl ⟨fun h => ne (OA07Frame.distinct hi he h),i,hi,rfl⟩
  have hit_eq (e : ℕ) (he : e ∈ OA07Frame.I) (G C : Finset ℕ) :
      hit' good' e G {C} ↔ ON01.Single e G C := by
    dsimp only [hit', ON01.Single]
    refine exists_congr fun w => exists_congr fun v => and_congr (hgood_eq w)
      (and_congr (hgood_eq v) (and_congr Iff.rfl ?_))
    rw [score_eq e he, score_eq e he]
    simp only [@Finset.mem_union, @Finset.mem_image, @Finset.mem_singleton, OF05.RowsAgree,
      @Finset.mem_erase]
    constructor
    · rintro ⟨hsq, hfl, hdiff⟩
      refine ⟨?_,?_,Eq.trans ?_ hfl,hdiff⟩
      · intro i hi
        have h := hsq _ (.inl ⟨i,hi,rfl⟩)
        rw [score_eq i hi.2, score_eq i hi.2] at h
        exact h
      · have h := hsq C (.inr rfl)
        rw [hlin, hlin] at h
        exact h
      · ext i
        simp only [OF05.Flipped, @Finset.mem_filter, @Finset.mem_erase]
        refine and_congr_right fun hi => ?_
        rw [score_eq i hi.2, score_eq i hi.2]
    · rintro ⟨hr,hc,hfl,hdiff⟩
      refine ⟨?_,Eq.trans ?_ hfl,hdiff⟩
      · rintro U (⟨i,hi,rfl⟩|rfl)
        · rw [score_eq i hi.2, score_eq i hi.2]
          exact hr i hi
        · rw [hlin,hlin]
          exact hc
      · ext i
        simp only [OF05.Flipped, @Finset.mem_filter, @Finset.mem_erase]
        refine and_congr_right fun hi => ?_
        rw [score_eq i hi.2, score_eq i hi.2]
  have hl : loc' = ON01.loc := by
    ext H
    simp only [loc', ON01.loc, win_eq, @Finset.mem_filter, ON01.LocalFailure]
    exact and_congr Iff.rfl (exists_congr fun e => and_congr_right fun he =>
      forall_congr' fun C => imp_congr_right fun _ => fail_eq e he C)
  have hs : same' = ON01.same := by
    ext H
    simp only [same', ON01.same, win_eq, @Finset.mem_filter, ON01.SameFailure]
    exact and_congr Iff.rfl (exists_congr fun e => and_congr_right fun he =>
      exists_congr fun G => and_congr Iff.rfl
        (forall_congr' fun C => imp_congr_right fun _ => hit_eq e he G C))
  have ha : arms' = ON01.arms := by
    unfold arms' ON01.arms
    congr 15 <;> apply Subsingleton.elim
  rw [hl, hs, ha]
  refine ⟨ON01.result.1, ON01.result.2.1, Eq.trans ?_ ON01.result.2.2⟩
  ext H
  simp only [@Finset.mem_filter]
  exact Iff.rfl
