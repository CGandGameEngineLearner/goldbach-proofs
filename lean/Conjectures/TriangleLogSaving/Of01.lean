import Mathlib
import Conjectures.TriangleLogSaving.Of01.Classify

set_option maxRecDepth 8192 in
theorem Conjectures.TriangleLogSaving.Of01 : (open scoped Classical in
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
let patterns := fun (p : (ℕ → ℝ) → Prop) =>
  ((Finset.range 180) ×ˢ I.powerset).filter fun z =>
    ∃ w v, p w ∧ p v ∧ ¬ eqD w v ∧
      (∀ i ∈ I.erase z.1, (lin (r i) w)^2 = (lin (r i) v)^2) ∧
      ((I.erase z.1).filter fun i => lin (r i) w ≠ lin (r i) v) = z.2 ∧
      (z.1 = 179 ∨ lin (r z.1) w ≠ lin (r z.1) v)
patterns good = patterns pos ∧ (patterns good).card = 20) := by
  intro D' I' tape' r' lin' pos' good' eqD' patterns'
  have hflt : ∀ {α : Type} (s : Finset α) (p : α → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter α p d1 s = @Finset.filter α p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hr_eq : ∀ i ∈ OA07Frame.I, r' i = OA07Frame.R i := by
    intro i hi
    have h1 : r' i = OA07Frame.oldRow i := by
      dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
      exact hflt _ _ _ _
    exact h1.trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))
  have hlin_eq : ∀ i ∈ OA07Frame.I, ∀ w : ℕ → ℝ, lin' (r' i) w = OA07Frame.score w i := by
    intro i hi w
    rw [hr_eq i hi, ← OA07Frame.readout]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ OA07Frame.R i <;> simp [hx]
  have hpos_to_good : ∀ w : ℕ → ℝ, pos' w → good' w := by
    intro w hw
    refine ⟨fun x hx => (hw x hx).le, ?_⟩
    have h1 : (D'.filter fun x => 0 < w x) = D' := by
      ext x
      rw [@Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, hw x h⟩⟩
    rw [h1]
    simp [D']
  have hsub_pg : patterns' pos' ⊆ patterns' good' := by
    intro z hz
    rw [@Finset.mem_filter] at hz ⊢
    obtain ⟨hmem, w, v, hw, hv, hne, hsq, hfl, hed⟩ := hz
    exact ⟨hmem, w, v, hpos_to_good w hw, hpos_to_good v hv, hne, hsq, hfl, hed⟩
  have hsub_gP : patterns' good' ⊆ OF01Proof.P20 := by
    intro z hz
    rw [@Finset.mem_filter] at hz
    obtain ⟨hmem, w, v, hw, hv, hne, hsq, hfl, hed⟩ := hz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_powerset] at hmem
    have hw' : (∀ x ∈ OA07Frame.D, 0 ≤ w x) ∧ 3 ≤ (OA07Frame.D.filter fun x => 0 < w x).card := by
      refine ⟨hw.1, ?_⟩
      convert hw.2 using 2
      exact hflt _ _ _ _
    have hv' : (∀ x ∈ OA07Frame.D, 0 ≤ v x) ∧ 3 ≤ (OA07Frame.D.filter fun x => 0 < v x).card := by
      refine ⟨hv.1, ?_⟩
      convert hv.2 using 2
      exact hflt _ _ _ _
    have hsq' : ∀ i ∈ OA07Frame.I.erase z.1, OA07Frame.score w i ^ 2 = OA07Frame.score v i ^ 2 := by
      intro i hi
      have hiI : i ∈ OA07Frame.I := Finset.erase_subset _ _ hi
      rw [← hlin_eq i hiI w, ← hlin_eq i hiI v]
      exact hsq i ((@Finset.mem_erase ℕ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr (Finset.mem_erase.mp hi))
    have hfl' : (OA07Frame.I.erase z.1).filter (fun i => OA07Frame.score w i ≠ OA07Frame.score v i) = z.2 := by
      rw [← hfl]
      ext i
      rw [@Finset.mem_filter, @Finset.mem_filter, @Finset.mem_erase, @Finset.mem_erase]
      refine and_congr_right fun hi => ?_
      rw [hlin_eq i hi.2 w, hlin_eq i hi.2 v]
    have hed' : z.1 = 179 ∨ OA07Frame.score w z.1 ≠ OA07Frame.score v z.1 := by
      rcases hed with h179 | hnz
      · exact Or.inl h179
      · by_cases h179 : z.1 = 179
        · exact Or.inl h179
        · right
          have hzI : z.1 ∈ OA07Frame.I := Finset.mem_range.mpr (by have := hmem.1; omega)
          rwa [← hlin_eq z.1 hzI w, ← hlin_eq z.1 hzI v]
    exact OF01Proof.mem_P20_of_good hmem.1 hw' hv' hne hsq' hfl' hed'
  have hsub_Pp : OF01Proof.P20 ⊆ patterns' pos' := by
    intro z hz
    obtain ⟨hz180, hzSub, w, v, hw, hv, hne, hsq, hfl, hed⟩ := OF01Proof.pos_witness_of_mem_P20 hz
    rw [@Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz180, Finset.mem_powerset.mpr hzSub⟩,
      w, v, hw, hv, hne, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : i ∈ OA07Frame.I.erase z.1 := Finset.mem_erase.mpr ((@Finset.mem_erase ℕ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hi)
      have hiI : i ∈ OA07Frame.I := Finset.erase_subset _ _ hi'
      rw [hlin_eq i hiI w, hlin_eq i hiI v]
      exact hsq i hi'
    · rw [← hfl]
      ext i
      rw [@Finset.mem_filter, @Finset.mem_filter, @Finset.mem_erase, @Finset.mem_erase]
      refine and_congr_right fun hi => ?_
      rw [hlin_eq i hi.2 w, hlin_eq i hi.2 v]
    · rcases hed with h179 | hnz
      · exact Or.inl h179
      · by_cases h179 : z.1 = 179
        · exact Or.inl h179
        · right
          have hzI : z.1 ∈ OA07Frame.I := Finset.mem_range.mpr (by omega)
          rwa [hlin_eq z.1 hzI w, hlin_eq z.1 hzI v]
  have hgp : patterns' good' = patterns' pos' :=
    Finset.Subset.antisymm (hsub_gP.trans hsub_Pp) hsub_pg
  have hgP : patterns' good' = OF01Proof.P20 :=
    Finset.Subset.antisymm hsub_gP (hsub_Pp.trans hsub_pg)
  exact ⟨hgp, hgP ▸ OF01Proof.P20_card⟩
