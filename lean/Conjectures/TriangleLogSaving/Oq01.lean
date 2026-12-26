import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

-- Huanfei Zong. OQ01, using the NY03 table and the OF06 direction supplied by the authors.
-- The proof classifies intersecting pairs and constructs a strictly positive midpoint.
namespace OQ65
open Finset

def tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
def vec : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,-4,-4,0,0,0,0,0,0,-2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,1,1,-3,0,1,0,-1,-2,1,-1,1,-1,2,-3,1,-1,-1,0,0,-1,0,1,1,-1,1,-3,-1,3,-3,3,1,-1,9,1,-1,1,1,5,-1,-1,-1,-1,-3,-5,4,-1,-1,-1,3,1,0,-3,3,-1,7,-5,-1,0,3,1,5,2,-3,1,-1,-3,-1,2,1,1,-3,1,-3,-3,-3,-1,1,-1,1,1,0,1,1,4,-3,5,-1,-3,-5,3,-1,1]
def D := range 171
def hit (i x j : ℕ) := (tape / 2^(8*(6*x+j))) % 256 == i+1
def flag (i x : ℕ) := hit i x 0 || hit i x 1 || hit i x 2 || hit i x 3 || hit i x 4 || hit i x 5
def acc (i : ℕ) : ℕ → ℤ
| 0 => 0
| x+1 => acc i x + if flag i x then -(vec.getD x 0) else vec.getD x 0
def checkRow (i : ℕ) := i == 86 || i == 177 || acc i 171 == 0
def allRows : ℕ → Bool
| 0 => true
| i+1 => allRows i && checkRow i

set_option maxHeartbeats 4000000 in
theorem rows_ok : allRows 179 = true := by decide +kernel

end OQ65

namespace OQ65
open Finset

noncomputable def lin (D C : Finset ℕ) (w : ℕ → ℝ) := ∑ x ∈ D, if x ∈ C then -w x else w x

theorem unpack (i n : ℕ) (hi : i < n) (h : allRows n = true) : checkRow i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allRows, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.2
    · exact ih (by omega) h.1

theorem flag_spec (i x : ℕ) :
    flag i x = true ↔ ∃ j ∈ range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1 := by
  simp only [flag, hit, Bool.or_eq_true, beq_iff_eq, mem_range]
  constructor
  · rintro (((((h|h)|h)|h)|h)|h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
  · rintro ⟨j,hj,h⟩
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h, or_true, true_or]

theorem coll (i : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ D, x ∈ C ↔ flag i x = true) (n : ℕ) (hn : n ≤ 171) :
    (acc i n : ℝ) = lin (range n) C (fun x => ((vec.getD x 0 : ℤ) : ℝ)) := by
  induction n with
  | zero => simp [lin,acc]
  | succ n ih =>
    rw [acc, Int.cast_add, ih (by omega)]
    unfold lin
    rw [sum_range_succ]
    have h := hC n (by exact mem_range.mpr (by omega))
    by_cases he : n ∈ C
    · simp only [he,h.mp he,ite_true,Int.cast_neg]
    · simp only [ite_eq_right he,ite_eq_right (mt h.mpr he)]

theorem cleanRow (i : ℕ) (h : i < 179) (h1 : i ≠ 86) (h2 : i ≠ 177) (C : Finset ℕ)
    (hC : ∀ x ∈ D, x ∈ C ↔ ∃ j ∈ range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1) :
    lin D C (fun x => ((vec.getD x 0 : ℤ) : ℝ)) = 0 := by
  have hh := unpack i 179 h rows_ok
  simp only [checkRow, Bool.or_eq_true, beq_iff_eq] at hh
  have he : acc i 171 = 0 := hh.resolve_left (not_or.mpr ⟨h1,h2⟩)
  rw [show D = range 171 from rfl, ← coll i C (fun x hx => (hC x hx).trans (flag_spec i x).symm) 171 le_rfl, he, Int.cast_zero]

end OQ65

namespace OQ65
open Finset

def small : ℕ → Bool
| 0 => true
| n+1 => small n && decide (-10 < vec.getD n 0 ∧ vec.getD n 0 < 10)

theorem smallAux (i n : ℕ) (hi : i < n) (h : small n = true) :
    -10 < vec.getD i 0 ∧ vec.getD i 0 < 10 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [small, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : i = n
    · subst i; exact h.2
    · exact ih (by omega) h.1

theorem smallD (x : ℕ) (hx : x ∈ D) :
    (-10:ℝ) < ((vec.getD x 0 : ℤ) : ℝ) ∧ ((vec.getD x 0 : ℤ) : ℝ) < 10 := by
  exact_mod_cast smallAux x 171 (mem_range.mp hx) (by decide +kernel)

theorem nzD : ((vec.getD 44 0 : ℤ) : ℝ) ≠ 0 := by
  rw [show vec.getD 44 0 = 4 by decide +kernel]
  norm_num

end OQ65

namespace OQ65
open Finset

theorem classify (F : Finset (Finset ℕ)) (h2 : ∀ C ∈ F, C.card = 2)
    (hp : ∀ C ∈ F, ∀ E ∈ F, C ≠ E → ¬ Disjoint C E) :
    (∃ a : ℕ, ∀ C ∈ F, a ∈ C) ∨
    (∃ S : Finset ℕ, S.card = 3 ∧ (∀ a ∈ S, ∃ C ∈ F, a ∈ C) ∧ ∀ C ∈ F, C ⊆ S) := by
  classical
  by_cases hc : ∃ a : ℕ, ∀ C ∈ F, a ∈ C
  · exact Or.inl hc
  right
  have miss (a : ℕ) : ∃ C ∈ F, a ∉ C := by
    by_contra h
    exact hc ⟨a, fun C hC => Classical.byContradiction fun hn => h ⟨C, hC, hn⟩⟩
  have hit {x y : ℕ} (hxy : ({x,y} : Finset ℕ) ∈ F) {C : Finset ℕ} (hC : C ∈ F) :
      x ∈ C ∨ y ∈ C := by
    by_cases e : ({x,y} : Finset ℕ) = C
    · exact Or.inl (e ▸ mem_insert_self _ _)
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (hp _ hxy _ hC e)
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Or.inl hz'
    · exact Or.inr hz'
  obtain ⟨A,hA,_⟩ := miss 0
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (h2 _ hA)
  obtain ⟨B,hB,hx⟩ := miss x
  have hyB := (hit hA hB).resolve_left hx
  obtain ⟨z,hyz,hB'⟩ : ∃ z, y ≠ z ∧ B = {y,z} := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (h2 _ hB)
    simp only [mem_insert, mem_singleton] at hyB
    rcases hyB with rfl | rfl
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, pair_comm _ _⟩
  subst B
  have hxz : x ≠ z := fun e => hx (mem_insert_of_mem (mem_singleton.mpr e))
  obtain ⟨D,hD,hy⟩ := miss y
  have hxD := (hit hA hD).resolve_right hy
  have hzD := (hit hB hD).resolve_left hy
  have hD' : ({x,z} : Finset ℕ) = D := by
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hxD
      · exact hzD
    · rw [h2 _ hD, card_eq_two.mpr ⟨x,z,hxz,rfl⟩]
  subst D
  refine ⟨{x,y,z}, card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩, ?_, ?_⟩
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_,hA,by simp⟩
    · exact ⟨_,hA,by simp⟩
    · exact ⟨_,hB,by simp⟩
  · intro E hE
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h2 _ hE)
    have h1 := hit hA hE
    have h2' := hit hB hE
    have h3 := hit hD hE
    intro w hw
    simp only [mem_insert, mem_singleton] at h1 h2' h3 hw ⊢
    grind
end OQ65

namespace OQ65
open Finset

private noncomputable def centerWeight (S : Finset ℕ) (x : ℕ) : ℝ :=
  1 + if x ∈ S then 167 else 0

private theorem centerWeight_sum (U S : Finset ℕ) :
    ∑ x ∈ U, centerWeight S x = (U.card : ℝ) + ((U ∩ S).card : ℝ) * 167 := by
  unfold centerWeight
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter]
  simp only [sum_const, nsmul_eq_mul, mul_one]

private theorem center_lin (D C S : Finset ℕ) (hc : C ⊆ D) :
    lin D C (centerWeight S) =
      (D.card : ℝ) + ((D ∩ S).card : ℝ) * 167 -
        2 * ((C.card : ℝ) + ((C ∩ S).card : ℝ) * 167) := by
  have hmem : D ∩ C = C := inter_eq_right.mpr hc
  have he (x : ℕ) : (if x ∈ C then -centerWeight S x else centerWeight S x) =
      centerWeight S x - 2 * (if x ∈ C then centerWeight S x else 0) := by
    split <;> ring
  unfold lin
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, hmem,
    centerWeight_sum, centerWeight_sum]

theorem center (D : Finset ℕ) (F : Finset (Finset ℕ)) (hD : D.card = 171)
    (hF : ∀ C ∈ F, C ⊆ D ∧ C.card = 2)
    (hc : (∃ a : ℕ, ∀ C ∈ F, a ∈ C) ∨
      (∃ S : Finset ℕ, S.card = 3 ∧ (∀ a ∈ S, ∃ C ∈ F, a ∈ C) ∧ ∀ C ∈ F, C ⊆ S)) :
    ∃ w : ℕ → ℝ, (∀ x ∈ D, 1 ≤ w x) ∧ ∀ C ∈ F, lin D C w = 0 := by
  have hpos (S : Finset ℕ) (x : ℕ) : 1 ≤ centerWeight S x := by
    unfold centerWeight
    split <;> norm_num
  rcases hc with ⟨a, ha⟩ | ⟨S,hs,hcov,hsub⟩
  · refine ⟨centerWeight {a}, fun x _ => hpos _ x, ?_⟩
    intro C hC
    have hac : ({a} : Finset ℕ) ⊆ C := singleton_subset_iff.mpr (ha C hC)
    have had : ({a} : Finset ℕ) ⊆ D := hac.trans (hF C hC).1
    rw [center_lin D C _ (hF C hC).1, inter_eq_right.mpr had, inter_eq_right.mpr hac,
      hD, (hF C hC).2, card_singleton]
    norm_num
  · have hsd : S ⊆ D := by
      intro a ha
      obtain ⟨C,hC,hac⟩ := hcov a ha
      exact (hF C hC).1 hac
    refine ⟨centerWeight S, fun x _ => hpos _ x, ?_⟩
    intro C hC
    rw [center_lin D C _ (hF C hC).1, inter_eq_right.mpr hsd,
      inter_eq_left.mpr (hsub C hC), hs, hD, (hF C hC).2]
    norm_num
end OQ65

namespace OQ65
open Finset

private theorem force_flip (D C : Finset ℕ) (w v d : ℕ → ℝ) (t : ℝ)
    (ht : t ≠ 0) (hd : ∀ x ∈ D, w x - v x = t * d x)
    (h1 : lin D C d ≠ 0) (h3 : (lin D C w)^2 = (lin D C v)^2) :
    lin D C w + lin D C v = 0 := by
  have he : lin D C w - lin D C v = t * lin D C d := by
    unfold lin
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl ?_
    intro x hx
    by_cases h : x ∈ C
    · simp only [ite_eq_left h, mul_neg]
      linarith only [hd x hx]
    · simpa only [ite_eq_right h] using hd x hx
  have hm : (lin D C w + lin D C v) * (lin D C w - lin D C v) = 0 := by
    rw [← sq_sub_sq, h3, sub_self]
  exact (mul_eq_zero.mp hm).resolve_right (he.symm ▸ mul_ne_zero ht h1)

private theorem force_pos (D C E : Finset ℕ) (hD : D.card = 171)
    (hC : C.card = 2) (hE : E.card = 2) (h : Disjoint C E)
    (w : ℕ → ℝ) (hw : ∀ i ∈ D, 0 < w i) : 0 < lin D C w + lin D E w := by
  unfold lin
  rw [← sum_add_distrib]
  refine sum_pos' ?_ ?_
  · intro i hi
    by_cases hic : i ∈ C
    · have hie := disjoint_left.mp h hic
      simp only [ite_eq_left hic, ite_eq_right hie, neg_add_cancel, le_refl]
    · by_cases hie : i ∈ E
      · simp only [ite_eq_right hic, ite_eq_left hie, add_neg_cancel, le_refl]
      · simp only [ite_eq_right hic, ite_eq_right hie]
        exact (add_pos (hw i hi) (hw i hi)).le
  · have hcard : (C ∪ E).card < D.card := by
      have := card_union_le C E
      omega
    obtain ⟨i, hi, hne⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hic : i ∉ C := fun h => hne (mem_union.mpr (Or.inl h))
    have hie : i ∉ E := fun h => hne (mem_union.mpr (Or.inr h))
    refine ⟨i, hi, ?_⟩
    simp only [ite_eq_right hic, ite_eq_right hie]
    exact add_pos (hw i hi) (hw i hi)

theorem force (D C E : Finset ℕ) (hD : D.card = 171)
    (hC : C ⊆ D ∧ C.card = 2) (hE : E ⊆ D ∧ E.card = 2)
    (w v d : ℕ → ℝ) (hw : ∀ i ∈ D, 0 < w i) (hv : ∀ i ∈ D, 0 < v i)
    (t : ℝ) (ht : t ≠ 0) (hd : ∀ x ∈ D, w x - v x = t * d x)
    (h1 : lin D C d ≠ 0) (h2 : lin D E d ≠ 0)
    (h3 : (lin D C w)^2 = (lin D C v)^2) (h4 : (lin D E w)^2 = (lin D E v)^2) :
    ¬ Disjoint C E := by
  intro he
  linarith only [force_flip D C w v d t ht hd h1 h3, force_flip D E w v d t ht hd h2 h4,
    force_pos D C E hD hC.2 hE.2 he w hw, force_pos D C E hD hC.2 hE.2 he v hv]
end OQ65

namespace OQ65
open Finset

theorem lc (D C : Finset ℕ) (u d : ℕ → ℝ) (a : ℝ) :
    lin D C (fun i => 10 * u i + a * d i) = 10 * lin D C u + a * lin D C d := by
  unfold lin
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  split <;> ring

theorem result (D : Finset ℕ) (rest H : Finset (Finset ℕ)) (d : ℕ → ℝ)
    (hD : D.card = 171) (hH : ∀ C ∈ H, C ⊆ D ∧ C.card = 2)
    (hr : ∀ C ∈ rest, lin D C d = 0)
    (hn : ∃ x ∈ D, d x ≠ 0) (hb : ∀ x ∈ D, -10 < d x ∧ d x < 10) :
    (∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
      ¬ (∀ x ∈ D, w x = v x) ∧ (∃ t : ℝ, t ≠ 0 ∧ ∀ x ∈ D, w x - v x = t * d x) ∧
      ∀ C ∈ rest ∪ H, (lin D C w)^2 = (lin D C v)^2) ↔
    ∀ C ∈ H, ∀ E ∈ H, C ≠ E → lin D C d ≠ 0 → lin D E d ≠ 0 → ¬ Disjoint C E := by
  classical
  constructor
  · rintro ⟨w,v,hw,hv,_,⟨t,ht,hd⟩,h⟩ C hC E hE _ hc he
    exact force D C E hD (hH C hC) (hH E hE) w v d hw hv t ht hd hc he
      (h C (mem_union_right _ hC)) (h E (mem_union_right _ hE))
  intro h
  let F := H.filter (fun C => lin D C d ≠ 0)
  have hF (C : Finset ℕ) (hc : C ∈ F) := hH C (mem_filter.mp hc).1
  have hp : ∀ C ∈ F, ∀ E ∈ F, C ≠ E → ¬ Disjoint C E := by
    intro C hC E hE hce
    obtain ⟨hc, uc⟩ := mem_filter.mp hC
    obtain ⟨he, ue⟩ := mem_filter.mp hE
    exact h C hc E he hce uc ue
  obtain ⟨u,hu,hz⟩ := center D F hD hF (classify F (fun C hc => (hF C hc).2) hp)
  refine ⟨fun x => 10*u x + 1*d x, fun x => 10*u x + (-1)*d x, ?_, ?_, ?_, ⟨2,by norm_num,?_⟩,?_⟩
  · intro x hx
    linarith [(hb x hx).1, hu x hx]
  · intro x hx
    linarith [(hb x hx).2, hu x hx]
  · intro he
    obtain ⟨x,hx,hnx⟩ := hn
    exact hnx (by linarith [he x hx])
  · intro x hx
    ring
  · intro C hc
    rw [lc,lc]
    by_cases e : lin D C d = 0
    · simp [e]
    have hf : C ∈ F := mem_filter.mpr ⟨(mem_union.mp hc).resolve_left (fun hh => e (hr C hh)), e⟩
    rw [hz C hf]
    ring
end OQ65
namespace OQ65
open Finset

theorem trimmed (r : ℕ → Finset ℕ)
    (hh : ∀ i x, x ∈ r i ↔ x ∈ D ∧ ∃ j ∈ range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1) :
    ∀ C ∈ (((range 179).image r).erase (r 86)).erase (r 177),
      lin D C (fun x => ((vec.getD x 0 : ℤ) : ℝ)) = 0 := by
  intro C hc
  obtain ⟨hne,hc⟩ := mem_erase.mp hc
  obtain ⟨hne',hc⟩ := mem_erase.mp hc
  obtain ⟨i,hi,he⟩ := mem_image.mp hc
  subst C
  exact cleanRow i (mem_range.mp hi) (fun e => hne' (congrArg r e))
    (fun e => hne (congrArg r e)) (r i) (fun x hx => by rw [hh,and_iff_right hx])

theorem onlyPairs (H : Finset (Finset ℕ)) (P : Finset ℕ → Prop) [DecidablePred P]
    (hh : H ∈ ((D.powersetCard 2).filter P).powerset) :
    ∀ C ∈ H, C ⊆ D ∧ C.card = 2 := by
  intro C hc
  exact mem_powersetCard.mp (mem_filter.mp (mem_powerset.mp hh hc)).1

end OQ65

set_option maxRecDepth 1200 in
set_option maxHeartbeats 350000 in
theorem Conjectures.TriangleLogSaving.Oq01 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let vec : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,-4,-4,0,0,0,0,0,0,-2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,1,1,-3,0,1,0,-1,-2,1,-1,1,-1,2,-3,1,-1,-1,0,0,-1,0,1,1,-1,1,-3,-1,3,-3,3,1,-1,9,1,-1,1,1,5,-1,-1,-1,-1,-3,-5,4,-1,-1,-1,3,1,0,-3,3,-1,7,-5,-1,0,3,1,5,2,-3,1,-1,-3,-1,2,1,1,-3,1,-3,-3,-3,-1,1,-1,1,1,0,1,1,4,-3,5,-1,-3,-5,3,-1,1]
let d := fun x : ℕ => ((vec.getD x 0 : ℤ) : ℝ)
let rest := (old.erase (r 86)).erase (r 177)
∀ H ∈ cuts.powerset,
  (∃ w v, pos w ∧ pos v ∧ ¬ eqD w v ∧ (∃ t : ℝ, t ≠ 0 ∧ ∀ x ∈ D, w x - v x = t * d x) ∧
    ∀ C ∈ rest ∪ H, (lin C w)^2 = (lin C v)^2) ↔
  ∀ C ∈ H, ∀ E ∈ H, C ≠ E → lin C d ≠ 0 → lin E d ≠ 0 → ¬ Disjoint C E) := by
  intro D I tape r lin pos eqD A B enc old cuts vec d rest H hH
  classical
  have de : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have hH' : ∀ C ∈ H, C ⊆ D ∧ C.card = 2 := by
    exact @OQ65.onlyPairs H (fun C => enc C ∧ C ∉ old) (fun _ => Classical.propDecidable _) hH
  have hrest : ∀ C ∈ rest, OQ65.lin D C d = 0 := by
    unfold rest old
    rw [de]
    refine OQ65.trimmed r ?_
    intro i x
    letI : (p : Prop) → Decidable p := Classical.propDecidable
    exact Finset.mem_filter
  have hn : ∃ x ∈ D, d x ≠ 0 := ⟨44,Finset.mem_range.mpr (by decide : 44 < 171), OQ65.nzD⟩
  have hb : ∀ x ∈ D, -10 < d x ∧ d x < 10 := OQ65.smallD
  clear hH
  clear_value rest d
  have hlin : lin = OQ65.lin D := by
    funext C w
    unfold lin OQ65.lin
    refine Finset.sum_congr rfl ?_
    intro x hx
    by_cases he : x ∈ C <;> simp [he]
  rw [hlin,de]
  exact OQ65.result D rest H d (Finset.card_range 171) hH' hrest hn hb
