import Mathlib
import Conjectures.TriangleLogSaving.On04.Final

-- Use the row and domain identifications from Oo02.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in

theorem Conjectures.TriangleLogSaving.On04 : (open scoped Classical in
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
let active := fun p => cuts.filter fun C => inj p (insert C old)
let count := fun p (k : ℕ) =>
  let V := active p
  let cls := fun C : Finset ℕ => V.filter fun E =>
    ∀ H ∈ V.powerset, C ∉ H → E ∉ H → 1 ≤ H.card → H.card ≤ k →
      (works p (insert C H) ↔ works p (insert E H))
  (V.image cls).card
∀ k : ℕ, 1 ≤ k →
  count pos k = (if k = 1 then 195 else if k = 2 then 202 else 203) ∧
  count good k = (if k = 1 then 198 else if k = 2 then 205 else 206)) := by
  intro D' I' tape' r' lin' pos' good' eqD' A' B' enc' old' cuts' inj' works' active' count'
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
  have hpos_eq : ∀ w, pos' w ↔ OF02Frame.posS w := fun _ => Iff.rfl
  have hgood_eq : ∀ w, good' w ↔ OF02Frame.goodS w := by
    intro w
    change good' w ↔ OF02Frame.goodS w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    rw [hflt (Finset.range 171) (fun x => 0 < w x) _ (Classical.decPred _)]
  have hinj : ∀ (q : (ℕ → ℝ) → Prop) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ q w) →
      ∀ H, inj' p H ↔ OF02Frame.injS (q) H := by
    intro q p hp H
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
      have hi := (hinj (OF04.domain t) p hp _).mp (h E (by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [hold]))
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]
    · intro h E hE
      have hE' : E ∈ OF02Frame.oldS ∪ H := by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [← hold]
      have hi := (hinj (OF04.domain t) p hp _).mpr (h E hE')
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]

  intro k hk
  have bridge : ∀ (t : Bool) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ OF04.domain t w) →
      count' p k = ((OO02.V t).image (ON04.cls t k)).card := by
    intro t p hp
    have ha : active' p = OO02.V t := by
      ext C
      dsimp only [active', OO02.V]
      rw [hcuts]
      simp only [@Finset.mem_filter, hinj (OF04.domain t) p hp]
      refine and_congr Iff.rfl ?_
      apply iff_of_eq
      apply congrArg (OF02Frame.injS (OF04.domain t))
      ext U
      simp only [@Finset.mem_insert, hold]
    dsimp only [count']
    apply congrArg Finset.card
    ext W
    simp only [@Finset.mem_image,ha]
    refine exists_congr fun C => and_congr Iff.rfl ?_
    apply iff_of_eq
    apply congrArg (fun U => U = W)
    ext E
    unfold ON04.cls
    conv_lhs => rw [@Finset.mem_filter]
    conv_rhs => rw [@Finset.mem_filter]
    simp only [ON04.changeable,ha]
    refine and_congr Iff.rfl ?_
    refine forall_congr' fun H => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
    refine iff_congr ?_ ?_ <;> refine (hworks t p hp _).trans ?_ <;>
      apply iff_of_eq <;> apply congrArg (OF04.works t) <;> ext U <;>
      simp only [@Finset.mem_insert]
  have hp := (bridge true pos' hpos_eq).trans (ON04.result true k hk)
  have hg := (bridge false good' hgood_eq).trans (ON04.result false k hk)
  by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;>
    simp [h1,h2] at hp hg ⊢ <;>
    exact ⟨hp,hg⟩
