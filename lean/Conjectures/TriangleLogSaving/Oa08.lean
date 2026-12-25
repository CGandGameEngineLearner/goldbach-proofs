import Mathlib
import Conjectures.TriangleLogSaving.Oa08.DenseChecks
import Conjectures.TriangleLogSaving.Oa08.Recovery

namespace OA08Frame
open Finset

def ASet : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
def BSet : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
def C1 : Finset ℕ := {134, 150}
def C2 : Finset ℕ := {134, 135}

lemma R179_eq : R 179 = C1 := by
  rw [← tab (mem_range.mpr (by decide : 179 < 181))]; decide +kernel

lemma R180_eq : R 180 = C2 := by
  rw [← tab (mem_range.mpr (by decide : 180 < 181))]; decide +kernel

lemma C1_mem_pow : C1 ∈ D.powersetCard 2 :=
  Finset.mem_powersetCard.mpr ⟨by intro x hx; simp [C1, D] at hx ⊢; omega, by decide⟩

lemma C2_mem_pow : C2 ∈ D.powersetCard 2 :=
  Finset.mem_powersetCard.mpr ⟨by intro x hx; simp [C2, D] at hx ⊢; omega, by decide⟩

lemma C1_enc : Even (C1 ∩ ASet).card ∧ Even (C1 ∩ BSet).card := by decide +kernel
lemma C2_enc : Even (C2 ∩ ASet).card ∧ Even (C2 ∩ BSet).card := by decide +kernel
lemma C1_ne_C2 : C1 ≠ C2 := by decide

lemma C1_not_old : C1 ∉ (range 179).image oldRow := by
  intro h
  obtain ⟨i, hi, heq⟩ := mem_image.mp h
  have hi' : i < 179 := mem_range.mp hi
  rw [oldRow_eq_R hi', ← R179_eq] at heq
  have h1 := distinct (mem_range.mpr (by omega : i < 181)) (mem_range.mpr (by omega : 179 < 181)) heq
  omega

lemma C2_not_old : C2 ∉ (range 179).image oldRow := by
  intro h
  obtain ⟨i, hi, heq⟩ := mem_image.mp h
  have hi' : i < 179 := mem_range.mp hi
  rw [oldRow_eq_R hi', ← R180_eq] at heq
  have h1 := distinct (mem_range.mpr (by omega : i < 181)) (mem_range.mpr (by omega : 180 < 181)) heq
  omega

lemma insert_eq_image_R : insert C1 (insert C2 ((range 179).image oldRow)) = I.image R := by
  ext U
  simp only [mem_insert, mem_image, mem_range, I]
  constructor
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
    · exact ⟨179, by omega, R179_eq⟩
    · exact ⟨180, by omega, R180_eq⟩
    · exact ⟨i, by omega, (oldRow_eq_R hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h1 : i < 179
    · exact Or.inr (Or.inr ⟨i, h1, oldRow_eq_R h1⟩)
    · by_cases h2 : i = 179
      · subst h2; exact Or.inl R179_eq.symm
      · have h3 : i = 180 := by omega
        subst h3; exact Or.inr (Or.inl R180_eq.symm)

end OA08Frame

theorem Conjectures.TriangleLogSaving.Oa08 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let safe := fun H : Finset (Finset ℕ) => ∀ E ∈ H, ∀ w v, good w → good v →
  (∀ C ∈ H.erase E, (lin C w)^2 = (lin C v)^2) → eqD w v
let old := I.image row
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
∃ C ∈ cuts, ∃ E ∈ cuts, C ≠ E ∧ safe (insert C (insert E old))) := by
  intro D' I' tape' row' lin' eqD' A' B' enc' good' safe' old' cuts'
  have hA : A' = OA08Frame.ASet := by
    ext x; simp only [A', OA08Frame.ASet, Finset.mem_insert, Finset.mem_singleton]
  have hB : B' = OA08Frame.BSet := by
    ext x; simp only [B', OA08Frame.BSet, Finset.mem_insert, Finset.mem_singleton]
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hrow : ∀ i, row' i = OA08Frame.oldRow i := fun i => by
    dsimp only [row', OA08Frame.oldRow, OA08Frame.hit, D', OA08Frame.D, tape', OA08Frame.tape]
    apply hflt
  have hold : old' = (Finset.range 179).image OA08Frame.oldRow := by
    ext U; simp only [old', I', Finset.mem_image, hrow]
  have hC1_cut : OA08Frame.C1 ∈ cuts' := by
    dsimp only [cuts']
    rw [@Finset.mem_filter]
    refine ⟨OA08Frame.C1_mem_pow, ?_, ?_⟩
    · dsimp only [enc']
      have h1 : Even (OA08Frame.C1 ∩ OA08Frame.ASet).card := OA08Frame.C1_enc.1
      have h2 : Even (OA08Frame.C1 ∩ OA08Frame.BSet).card := OA08Frame.C1_enc.2
      refine ⟨by convert h1 using 2; ext x; simp [hA], by convert h2 using 2; ext x; simp [hB]⟩
    · rw [hold]; exact OA08Frame.C1_not_old
  have hC2_cut : OA08Frame.C2 ∈ cuts' := by
    dsimp only [cuts']
    rw [@Finset.mem_filter]
    refine ⟨OA08Frame.C2_mem_pow, ?_, ?_⟩
    · dsimp only [enc']
      have h1 : Even (OA08Frame.C2 ∩ OA08Frame.ASet).card := OA08Frame.C2_enc.1
      have h2 : Even (OA08Frame.C2 ∩ OA08Frame.BSet).card := OA08Frame.C2_enc.2
      refine ⟨by convert h1 using 2; ext x; simp [hA], by convert h2 using 2; ext x; simp [hB]⟩
    · rw [hold]; exact OA08Frame.C2_not_old
  refine ⟨OA08Frame.C1, hC1_cut, OA08Frame.C2, hC2_cut, OA08Frame.C1_ne_C2, ?_⟩
  intro E hE w v hw hv hsq x hx
  have hE' : E ∈ OA08Frame.I.image OA08Frame.R := by
    rw [← OA08Frame.insert_eq_image_R, ← hold]
    simpa only [Finset.mem_insert] using hE
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hE'
  have hlin : ∀ U (u : ℕ → ℝ), lin' U u = ∑ y ∈ OA08Frame.D, if y ∈ U then -u y else u y := by
    intro U u
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ U <;> simp [hy]
  have hscore : ∀ i ∈ OA08Frame.I, i ≠ e →
      OA08Frame.score w i ^ 2 = OA08Frame.score v i ^ 2 := by
    intro i hi hne
    rw [← OA08Frame.readout, ← OA08Frame.readout, ← hlin, ← hlin]
    have hneR : OA08Frame.R i ≠ OA08Frame.R e := fun h => hne (OA08Frame.distinct hi he h)
    apply hsq (OA08Frame.R i)
    rw [@Finset.mem_erase]
    refine ⟨hneR, ?_⟩
    have h1 : OA08Frame.R i ∈ insert OA08Frame.C1 (insert OA08Frame.C2
        ((Finset.range 179).image OA08Frame.oldRow)) := by
      rw [OA08Frame.insert_eq_image_R]; exact Finset.mem_image_of_mem _ hi
    simpa only [Finset.mem_insert, hold] using h1
  have hlive : (D'.filter fun y => 0 < w y) = OA08Frame.live w := by
    dsimp only [D', OA08Frame.D, OA08Frame.live]
  have hcard : 3 ≤ (OA08Frame.live w).card := by rw [← hlive]; exact hw.2
  have hsc := OA08Frame.make_scene hw.1 hv.1 hcard hscore
  have hzero := OA08Frame.recover (fun {a} ha => OA08Frame.rootPass ha) he hsc x hx
  exact sub_eq_zero.mp hzero
