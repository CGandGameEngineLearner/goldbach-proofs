import Mathlib
import Conjectures.TriangleLogSaving.Oa07.Witnesses
import Conjectures.TriangleLogSaving.Oa07.Count

theorem Conjectures.TriangleLogSaving.Oa07 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let safe := fun H : Finset (Finset ℕ) => ∀ E ∈ H, ∀ w v, pos w → pos v →
  (∀ C ∈ H.erase E, (lin C w)^2 = (lin C v)^2) → eqD w v
let Z := Finset.range 74
let works := fun S : Finset ℕ => safe (I.image row ∪ S.image (fun x => ({x} : Finset ℕ)))
(∀ S ∈ Z.powerset, works S → 5 ≤ S.card) ∧ ((Z.powersetCard 5).filter works).card = 2997) := by
  intro D' I' tape' row' lin' eqD' pos' safe' Z' works'
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hrow : ∀ i, row' i = OA07Frame.oldRow i := fun i => by
    dsimp only [row', OA07Frame.oldRow, OA07Frame.hit, D', OA07Frame.D, tape', OA07Frame.tape]
    exact hflt _ _ _ _
  have hlin : ∀ U (u : ℕ → ℝ), lin' U u = ∑ x ∈ OA07Frame.D, if x ∈ U then -u x else u x := by
    intro U u
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hsafe_iff : ∀ (H1 H2 : Finset (Finset ℕ)) (d1 d2 : DecidableEq (Finset ℕ)),
      (∀ U, U ∈ H1 ↔ U ∈ H2) →
      ((∀ E ∈ H1, ∀ w v : ℕ → ℝ, pos' w → pos' v →
        (∀ C ∈ @Finset.erase _ d1 H1 E, lin' C w ^ 2 = lin' C v ^ 2) → eqD' w v) ↔
      (∀ E ∈ H2, ∀ w v : ℕ → ℝ, (∀ x ∈ OA07Frame.D, 0 < w x) → (∀ x ∈ OA07Frame.D, 0 < v x) →
        (∀ C ∈ @Finset.erase _ d2 H2 E,
          (∑ x ∈ OA07Frame.D, if x ∈ C then -w x else w x) ^ 2 =
          (∑ x ∈ OA07Frame.D, if x ∈ C then -v x else v x) ^ 2) →
        ∀ x ∈ OA07Frame.D, w x = v x)) := by
    intro H1 H2 d1 d2 hH
    constructor
    · intro h E hE w v hw hv hsq
      refine h E ((hH E).mpr hE) w v hw hv fun C hC => ?_
      have hC' := (@Finset.mem_erase _ d1 _ _ _).mp hC
      have hsqC := hsq C ((@Finset.mem_erase _ d2 _ _ _).mpr ⟨hC'.1, (hH C).mp hC'.2⟩)
      exact Eq.trans (congrArg (· ^ 2) (hlin C w)) (Eq.trans hsqC (congrArg (· ^ 2) (hlin C v)).symm)
    · intro h E hE w v hw hv hsq
      refine h E ((hH E).mp hE) w v hw hv fun C hC => ?_
      have hC' := (@Finset.mem_erase _ d2 _ _ _).mp hC
      have hsqC := hsq C ((@Finset.mem_erase _ d1 _ _ _).mpr ⟨hC'.1, (hH C).mpr hC'.2⟩)
      exact Eq.trans (congrArg (· ^ 2) (hlin C w)).symm (Eq.trans hsqC (congrArg (· ^ 2) (hlin C v)))
  have hworks_iff : ∀ S ⊆ OA07Frame.Z, works' S ↔ OA07Frame.cond S := by
    intro S hSZ
    refine Iff.trans ?_ ⟨OA07Frame.cond_of_works hSZ, OA07Frame.works_of_cond hSZ⟩
    apply hsafe_iff
    intro U
    rw [@Finset.mem_union, @Finset.mem_union, @Finset.mem_image, @Finset.mem_image,
        @Finset.mem_image, @Finset.mem_image]
    apply or_congr_left
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, ((hrow i).trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (hrow i).trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))⟩
  constructor
  · intro S hS hW
    have hSZ : S ⊆ OA07Frame.Z := Finset.mem_powerset.mp hS
    have hC : OA07Frame.cond S := (hworks_iff S hSZ).mp hW
    by_contra hlt
    push Not at hlt
    have hmem : S ∈ (OA07Frame.Z.powersetCard S.card).filter OA07Frame.cond :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSZ, rfl⟩, hC⟩
    have h0 := OA07Frame.count_le4 hlt
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hmem
    exact Finset.notMem_empty S hmem
  · refine Eq.trans ?_ OA07Frame.count_eq5
    apply congrArg Finset.card
    ext S
    rw [@Finset.mem_filter, @Finset.mem_filter]
    exact and_congr_right fun hS => hworks_iff S (Finset.mem_powersetCard.mp hS).1
