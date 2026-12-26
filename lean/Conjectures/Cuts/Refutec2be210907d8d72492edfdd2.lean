import Mathlib.Tactic.CongrExclamation
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
namespace OQ
open Finset
open scoped Classical
noncomputable section
def D := Finset.range 171
def I := Finset.range 179
def tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
def r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
def lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
def good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
def eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
def A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
def B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
def enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
def old := I.image r
def cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
def inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
def iso (C : Finset ℕ) (x y z : ℕ) := (x ∈ C ↔ y ∉ C) ∧ (x ∈ C ↔ z ∉ C)
def pt (k : ℕ) := 20+3*k
end
end OQ

namespace OQ
open Finset

private def a (k : ℕ) := ([0,19,21,12,26,14,3] : List ℕ).getD k 0
private def b (k : ℕ) := ([4,23,22,15,27,18,9] : List ℕ).getD k 0
private def w (k : ℕ) := ([0,4,0,0,2,12,10] : List ℕ).getD k 0

private def column (x : ℕ) : List ℕ :=
  (List.range 6).map fun j => tape / 2^(8*(6*x+j)) % 256
private def has (i x : ℕ) := (column x).contains (i+1)

private theorem has_iff (i x : ℕ) (hx : x ∈ D) : has i x = true ↔ x ∈ r i := by
  simp only [has, column, List.contains_iff_mem,List.mem_map,List.mem_range,
    r,mem_filter,hx,true_and,mem_range]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem scan : ∀ k ∈ range 7,
    a k ∈ I ∧ b k ∈ I ∧ w k ∈ D ∧ has (a k) (w k) ≠ has (b k) (w k) ∧
    ∀ i ∈ I, has i (pt k) ≠ has i (pt k + 1) →
      has i (pt k) ≠ has i (pt k + 2) → i = a k ∨ i = b k := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem isolate (k : ℕ) (hk : k ∈ range 7) :
    ∃ E ∈ old.powersetCard 2, ∀ C ∈ old, iso C (pt k) (pt k+1) (pt k+2) → C ∈ E := by
  obtain ⟨ha,hb,hw,hne,ht⟩ := scan k hk
  have hdiff : r (a k) ≠ r (b k) := by
    intro he
    apply hne
    apply Bool.eq_iff_iff.mpr
    rw [has_iff _ _ hw, has_iff _ _ hw,he]
  refine ⟨{r (a k),r (b k)},mem_powersetCard.mpr ⟨?_,by simp [hdiff]⟩,?_⟩
  · exact insert_subset (mem_image_of_mem r ha) (singleton_subset_iff.mpr (mem_image_of_mem r hb))
  · intro C hC h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
    have hlt : k < 7 := mem_range.mp hk
    have hpt : pt k ∈ D := by simp only [D,pt,mem_range]; omega
    have ne (u : ℕ) (hu : u ∈ D) (he : pt k ∈ r i ↔ u ∉ r i) :
        has i (pt k) ≠ has i u := by
      intro heq
      have hiff : pt k ∈ r i ↔ u ∈ r i := (has_iff i _ hpt).symm.trans ((Bool.eq_iff_iff.mp heq).trans (has_iff i _ hu))
      exact iff_not_self (hiff.symm.trans he)
    rcases ht i hi (ne _ (by simp only [D,pt,mem_range];omega) h.1)
        (ne _ (by simp only [D,pt,mem_range];omega) h.2) with he | he <;> simp [he]
end OQ

namespace OQ
open Finset
open scoped Classical
noncomputable section

private def tripleSignal (x y z : ℕ) (a b : ℝ) (i : ℕ) : ℝ :=
  (if i = x then a else 0) + (if i = y then b else 0) + (if i = z then 1 else 0)

private theorem read_triple (C : Finset ℕ) {x y z : ℕ}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (a b : ℝ) :
    lin C (tripleSignal x y z a b) =
      (if x ∈ C then -a else a) + (if y ∈ C then -b else b) + (if z ∈ C then -1 else 1) := by
  let s (i : ℕ) : ℝ := if i ∈ C then -1 else 1
  have hmul (j : ℕ) (c : ℝ) (hj : j ∈ D) :
      (∑ i ∈ D, s i * (if i = j then c else 0)) = (if j ∈ C then -c else c) := by
    rw [Finset.sum_eq_single_of_mem j hj]
    · by_cases hh : j ∈ C <;> simp [s,hh]
    · intro i _ hne
      simp [hne]
  calc
    _ = ∑ i ∈ D, s i * tripleSignal x y z a b i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ C <;> simp [s,hi]
    _ = _ := by
      simp only [tripleSignal, mul_add, Finset.sum_add_distrib,
        hmul x a hx, hmul y b hy, hmul z 1 hz]

theorem fails (x y z : ℕ) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (S : Finset (Finset ℕ)) (hs : ∀ C ∈ S, ¬ iso C x y z) : ¬ inj good S := by
  have ok (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : good (tripleSignal x y z a b) := by
    constructor
    · intro i _
      unfold tripleSignal
      split_ifs <;> positivity
    · have h3 : ({x,y,z} : Finset ℕ).card = 3 := by simp [hxy,hxz,hyz]
      rw [← h3]
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_filter]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;>
        simp [tripleSignal,hxy,hxz,hyz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz,hx,hy,hz,ha,hb]
  intro h
  have heq : eqD (tripleSignal x y z 3 2) (tripleSignal x y z 1 4) := by
    apply h _ _ (ok 3 2 (by positivity) (by positivity)) (ok 1 4 (by positivity) (by positivity))
    intro C hC
    have hn := hs C hC
    rw [read_triple C hx hy hz, read_triple C hx hy hz]
    by_cases cx : x ∈ C <;> by_cases cy : y ∈ C <;> by_cases cz : z ∈ C <;>
      simp [iso,cx,cy,cz] at hn ⊢ <;> ring
  have hbad := heq x hx
  simp [tripleSignal,hxy,hxz] at hbad

end
end OQ


namespace OQ
open Finset

/-- Three pairs can touch at most six of the seven disjoint triples. -/
theorem hole (H : Finset (Finset ℕ)) (hc : H.card = 3)
    (h : ∀ C ∈ H, C.card = 2) :
    ∃ k ∈ Finset.range 7, ∀ C ∈ H, ¬ iso C (pt k) (pt k+1) (pt k+2) := by
  let blocks := (H.biUnion id).image (fun t => (t-20)/3)
  have bound : blocks.card ≤ 6 := by
    calc
      blocks.card ≤ (H.biUnion id).card := card_image_le
      _ ≤ ∑ C ∈ H, C.card := card_biUnion_le
      _ = ∑ _C ∈ H, (2 : ℕ) := sum_congr rfl h
      _ = 6 := by rw [sum_const,smul_eq_mul,hc]
  have hn : ¬ range 7 ⊆ blocks := by
    intro hs
    have he := (card_le_card hs).trans bound
    rw [card_range] at he
    exact Nat.not_succ_le_self _ he
  obtain ⟨k,hk,hm⟩ := not_subset.mp hn
  refine ⟨k,hk,?_⟩
  intro C hC hv
  have outside (t : ℕ) (ht : pt k ≤ t) (hu : t ≤ pt k+2) : t ∉ C := by
    intro htC
    apply hm
    refine mem_image.mpr ⟨t,mem_biUnion.mpr ⟨C,hC,htC⟩,?_⟩
    unfold pt at ht hu
    omega
  exact outside (pt k) le_rfl (by omega)
    (hv.1.mpr (outside (pt k+1) (by omega) (by omega)))

end OQ

namespace OQ
open Finset
open scoped Classical

theorem obstruction : ¬ (∃ H ∈ cuts.powersetCard 3,
    ∀ E ∈ (old ∪ H).powersetCard 2, inj good ((old ∪ H) \ E)) := by
  rintro ⟨H,hH,hh⟩
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp hH
  obtain ⟨k,hk,miss⟩ := hole H hc (fun C h => (mem_powersetCard.mp (mem_filter.mp (sub h)).1).2)
  obtain ⟨E,hE,cover⟩ := isolate k hk
  obtain ⟨se,ce⟩ := mem_powersetCard.mp hE
  have hk' : k < 7 := mem_range.mp hk
  have notinj : ¬ inj good ((old ∪ H) \ E) := by
    apply fails (pt k) (pt k+1) (pt k+2)
    · simp only [D,pt,mem_range]; omega
    · simp only [D,pt,mem_range]; omega
    · simp only [D,pt,mem_range]; omega
    · omega
    · omega
    · omega
    intro C hC hi
    obtain ⟨hmem,he⟩ := mem_sdiff.mp hC
    rcases mem_union.mp hmem with ho|hm
    · exact he (cover C ho hi)
    · exact miss C hm hi
  exact notinj (hh E (mem_powersetCard.mpr ⟨se.trans subset_union_left,ce⟩))
end OQ


/- The obstruction uses only the size of the supplementary cuts.
Three pairs cannot meet seven disjoint triples. On the missed triple
two signals differ only in readings isolating its first point, and
exactly two old rows perform this separation. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem Conjectures.Cuts.Refutec2be210907d8d72492edfdd2 : ¬ (open scoped Classical in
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
∃ H ∈ cuts.powersetCard 3,
  ∀ E ∈ (old ∪ H).powersetCard 2, inj good ((old ∪ H) \ E)) := by
  have h := OQ.obstruction
  unfold OQ.cuts OQ.old OQ.inj OQ.good OQ.eqD OQ.enc OQ.lin OQ.r OQ.A OQ.B OQ.D OQ.I OQ.tape at h
  dsimp only
  refine Eq.mp ?_ h
  congr!
