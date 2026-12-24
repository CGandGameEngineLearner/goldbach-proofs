import Mathlib
import Conjectures.TriangleLogSaving.Kb03

/-!
A one-sided stability threshold. We first prove a general local principle
on a cone for a finite family of real linear observations known in absolute
value. The second part uses the approved fixed-sensor theorem. The sharp
obstruction uses the erasure-85 dependence and positive masses on its
three common half-sets.
-/
namespace SensorRange
open Finset Filter
open scoped Topology Classical
noncomputable section

section Stability
variable {E ι : Type} [AddCommGroup E] [Module ℝ E]

def Match (I : Finset ι) (R : ι → E →ₗ[ℝ] ℝ) (w v : E) : Prop :=
  ∀ i ∈ I, (R i w)^2 = (R i v)^2

def Sign (I F : Finset ι) (R : ι → E →ₗ[ℝ] ℝ) (w v : E) : Prop :=
  ∀ i ∈ I, if i ∈ F then R i w = R i v else R i w = -R i v

theorem sign_exists {I : Finset ι} {R : ι → E →ₗ[ℝ] ℝ} {w v : E} (h : Match I R w v) :
    ∃ F ∈ I.powerset, Sign I F R w v := by
  refine ⟨I.filter (fun i => R i w = R i v),mem_powerset.mpr (filter_subset _ _),?_⟩
  intro i hi
  split
  next he => exact (mem_filter.mp he).2
  next he =>
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (h i hi)).resolve_left fun ht => he (mem_filter.mpr ⟨hi,ht⟩)

theorem combine {I F : Finset ι} {R : ι → E →ₗ[ℝ] ℝ} {w v p q : E}
    (h : Sign I F R w v) (h' : Sign I F R p q) (a b : ℝ) :
    Match I R (b • w + a • q) (b • v + a • p) := by
  intro i hi
  have he := h i hi
  have he' := h' i hi
  simp only [map_add,map_smul,smul_eq_mul]
  split at he
  next ht => rw [ite_eq_left ht] at he';rw [he,he']
  next ht =>
    rw [ite_eq_right ht] at he'
    rw [he,he']
    ring

theorem same_parameter {P Q : E →ₗ[ℝ] ℝ} {w v p q : E} {s t : ℝ}
    (h : P v < P w) (g : P q < P p)
    (hs : P w + s*Q w = P v + s*Q v) (ht : P p + t*Q p = P q + t*Q q)
    (he : Q ((P p - P q) • w + (P w - P v) • q) =
      Q ((P p - P q) • v + (P w - P v) • p)) : s = t := by
  simp only [map_add,map_smul,smul_eq_mul] at he
  have h₁ : Q w - Q v ≠ 0 := fun e => by rw [sub_eq_zero.mp e] at hs;linarith
  apply mul_right_cancel₀ (mul_ne_zero (sub_pos.mpr g).ne' h₁)
  linear_combination (P p - P q) * hs - (P w - P v) * ht - t * he

/-- Near a successful parameter, the equal-sign branch stays successful.
For each sign choice on the original measurements, at most one nonzero
parameter can cause an obstruction. -/
theorem local_stability (I : Finset ι) (R : ι → E →ₗ[ℝ] ℝ) (G : E → Prop)
    (P Q : E →ₗ[ℝ] ℝ)
    (cone : ∀ w v, G w → G v → ∀ a b : ℝ, 0 < a → 0 < b → G (a • w + b • v))
    (base : ∀ w v, G w → G v → Match I R w v → P w = P v → Q w = Q v) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ w v, G w → G v → Match I R w v →
      P w + s*Q w = P v + s*Q v → P w = P v := by
  let B (F : Finset ι) (s : ℝ) := ∃ w v, G w ∧ G v ∧ Sign I F R w v ∧
    P v < P w ∧ P w + s*Q w = P v + s*Q v
  have free : ∀ᶠ s : ℝ in 𝓝 0, ∀ F ∈ I.powerset, ¬ B F s := by
    apply I.powerset.eventually_all.mpr
    intro F _
    by_cases hb : ∃ s, B F s
    · obtain ⟨s,w,v,hw,hv,hh,h,hs⟩ := hb
      have hn : 0 ≠ s := by rintro rfl;simp only [zero_mul,add_zero] at hs;linarith
      filter_upwards [eventually_ne_nhds hn] with t ht
      rintro ⟨p,q,hp,hq,hm,g,he⟩
      apply ht
      symm
      apply same_parameter h g hs he
      apply base
      · exact cone _ _ hw hq _ _ (sub_pos.mpr g) (sub_pos.mpr h)
      · exact cone _ _ hv hp _ _ (sub_pos.mpr g) (sub_pos.mpr h)
      · exact combine hh hm _ _
      simp only [map_add,map_smul,smul_eq_mul]
      ring
    exact Eventually.of_forall fun s hs => hb ⟨s,hs⟩
  filter_upwards [free] with s h
  intro w v hw hv hm he
  rcases lt_trichotomy (P w) (P v) with hl|hl|hl
  · obtain ⟨F,hF,h'⟩ := sign_exists (I := I) (R := R) (w := v) (v := w)
      (fun i hi => (hm i hi).symm)
    exact (h F hF ⟨v,w,hv,hw,h',hl,he.symm⟩).elim
  · exact hl
  obtain ⟨F,hF,h'⟩ := sign_exists hm
  exact (h F hF ⟨w,v,hw,hv,h',hl,he⟩).elim

end Stability


open JRSeven (D)
abbrev Signal := ℕ → ℝ
abbrev Obs := Signal →ₗ[ℝ] ℝ

def indices := range 175
def valid (w : Signal) := (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ #(Extra.live w)
def same (w v : Signal) := ∀ x ∈ D, w x = v x

def mass (S : Finset ℕ) : Obs where
  toFun w := ∑ i ∈ S, w i
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' a w := by simp [mul_sum]

def coord : Obs := LinearMap.proj 154
def sensor (c : ℝ) : Obs := mass D - c • coord
def row (i : ℕ) : Obs := mass D - (2 : ℝ) • mass (Extra.R i)

theorem row_eq (i) (w : Signal) : row i w = Extra.score w i := rfl
theorem coord_eq (w : Signal) : coord w = w 154 := rfl
theorem sensor_eq (c : ℝ) (w : Signal) :
    sensor c w = (∑ i ∈ D, w i) - c*w 154 := rfl

theorem valid_mix (w v : Signal) (hw : valid w) (hv : valid v)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : valid (a • w + b • v) := by
  constructor
  · intro x hx
    exact add_nonneg (mul_nonneg ha.le (hw.1 x hx)) (mul_nonneg hb.le (hv.1 x hx))
  refine hw.2.trans (card_le_card ?_)
  intro x hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hb.le (hv.1 _ hx))⟩

def Ok (c : ℝ) := ∀ e ∈ indices, ∀ w v, valid w → valid v →
    Match (indices.erase e) row w v → (sensor c w)^2 = (sensor c v)^2 → same w v

theorem at_two : Ok 2 := by
  intro e he w v hw hv hm hs
  refine OnePoint.fixed_sensor he hw.1 hv.1 hw.2 ?_
  intro U hu
  rcases mem_insert.mp hu with rfl|h
  · rw [OnePoint.eye_read,OnePoint.eye_read]
    exact hs
  obtain ⟨hne,hu⟩ := mem_erase.mp h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  rw [OnePoint.match_row hi,OnePoint.read,OnePoint.read,Extra.readout,Extra.readout]
  exact hm i (mem_erase.mpr ⟨fun h => hne (congrArg OnePoint.patched h),hi⟩)

theorem stable : ∀ᶠ s : ℝ in 𝓝 0, ∀ e ∈ indices, ∀ w v, valid w → valid v →
    Match (indices.erase e) row w v → sensor 2 w + s*coord w = sensor 2 v + s*coord v →
      sensor 2 w = sensor 2 v := by
  apply indices.eventually_all.mpr
  intro e he
  apply local_stability _ _ _ _ _ valid_mix
  intro w v hw hv hm hs
  exact at_two e he w v hw hv hm (by rw [hs]) 154 (by decide)

/-- Prefix rows alone still determine the signal if the signed readings
agree. Use the certified relation with a nonzero component at the erasure. -/
theorem signed_case {e : ℕ} (he : e ∈ indices) {w v : Signal}
    (h : ∀ i ∈ indices.erase e, row i w = row i v) : same w v := by
  let d := w - v
  have heI : e ∈ Extra.I :=
    mem_range.mpr ((mem_range.mp he).trans (by decide : 175 < 176))
  have outside (i) (hi : i ∈ Extra.I) (hn : i ≠ e) : OnePoint.val d i = 0 := by
    by_cases h₀ : i = 175
    · simp [OnePoint.val,h₀]
    have hi' : i ∈ indices := mem_range.mpr (by have hi' : i < 176 := mem_range.mp hi;omega)
    rw [OnePoint.val,ite_eq_right h₀,← row_eq]
    exact (map_sub (row i) _ _).trans (sub_eq_zero.mpr (h _ (mem_erase.mpr ⟨hn,hi'⟩)))
  have hu := OnePoint.u_eq d
  rw [sum_eq_single_of_mem e heI (fun i hi hn => by rw [outside i hi hn,mul_zero])] at hu
  have hz : OnePoint.val d e = 0 :=
    (mul_eq_zero.mp hu).resolve_left (by exact_mod_cast (OnePoint.fan e he).1)
  intro x hx
  exact sub_eq_zero.mp (OnePoint.unique (d := d)
    (fun i hi => if hi' : i = e then hi'.symm ▸ hz else outside _ hi hi') x hx)


set_option maxRecDepth 2048 in
theorem heavy {w : Signal} (hn : ∀ x ∈ D, 0 ≤ w x) (h : (∑ x ∈ D, w x) < 2 * w 154)
    (i : ℕ) : row i w ≠ 0 := by
  rw [row_eq,Extra.score]
  by_cases hl : 154 ∈ Extra.R i
  · have hu : ∑ x ∈ ({154} : Finset ℕ), w x ≤ ∑ x ∈ Extra.R i, w x :=
      sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hl)
        (fun x hx _ => hn x (Extra.inside i hx))
    rw [sum_singleton] at hu
    linarith
  have hu : ∑ x ∈ insert 154 (Extra.R i), w x ≤ ∑ x ∈ D, w x :=
    sum_le_sum_of_subset_of_nonneg (insert_subset (by decide) (Extra.inside i))
      (fun x hx _ => hn x hx)
  rw [sum_insert hl] at hu
  linarith

set_option maxRecDepth 4096 in
theorem left_open :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ c : ℝ, 2 - δ < c → c ≤ 2 → Ok c := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp stable
  refine ⟨min ε (1/2),by positivity,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro c hl hc
  rcases hc.eq_or_lt with eq|hc
  · rw [eq];exact at_two
  intro e he w v hw hv hm hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with ht|ht
  · have hd : dist (2-c) 0 < ε := by
      rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
      linarith [min_le_left ε (1/2)]
    have hv' : sensor 2 w = sensor 2 v := by
      apply h hd e he w v hw hv hm
      simp only [sensor_eq,coord_eq] at ht ⊢
      linarith
    exact at_two e he w v hw hv hm (by rw [hv'])
  by_cases h₀ : (w+v) 154 = 0
  · have h₂ : sensor 2 w = -sensor 2 v := by
      rw [Pi.add_apply] at h₀
      simp only [sensor_eq] at ht ⊢
      rw [show w 154 = -v 154 by linarith] at ht ⊢
      linarith
    exact at_two e he w v hw hv hm (by rw [h₂,neg_sq])
  have nn (x) (hx : x ∈ D) : 0 ≤ (w+v) x := add_nonneg (hw.1 _ hx) (hv.1 _ hx)
  have hp : 0 < (w+v) 154 := lt_of_le_of_ne (nn _ (by decide)) (Ne.symm h₀)
  have ht' : sensor c (w+v) = 0 := by rw [map_add,ht,neg_add_cancel]
  rw [sensor_eq] at ht'
  have hh : (∑ x ∈ D, (w+v) x) < 2 * (w+v) 154 :=
    by rw [sub_eq_zero.mp ht']; exact mul_lt_mul_of_pos_right hc hp
  apply signed_case he
  intro i hi
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hm i hi)).resolve_right
    (fun hg => heavy nn hh i (by rw [map_add,hg,neg_add_cancel]))


/-- Given a strictly positive center and a nonzero direction, enlarge the
center along its ray until both endpoints are strictly positive. -/
theorem endpoints (m d : Signal) (hp : ∀ x ∈ D, 0 < m x) :
    ∃ a : ℝ, valid (a • m + d) ∧ valid (a • m - d) := by
  obtain ⟨x,_,hx⟩ := exists_max_image D (fun y => |d y| / m y) (by decide)
  let a := |d x| / m x + 1
  have h (y) (hy : y ∈ D) : |d y| < a * m y :=
    (div_lt_iff₀ (hp y hy)).mp ((hx y hy).trans_lt (lt_add_one _))
  have ok (u : Signal) (hu : ∀ y ∈ D, 0 < u y) : valid u := by
    have he : Extra.live u = D := filter_true_of_mem hu
    exact ⟨fun y hy => (hu y hy).le,by rw [he];simp [JRSeven.D]⟩
  refine ⟨a,ok _ ?_,ok _ ?_⟩
  · intro y hy
    change 0 < a*m y + d y
    linarith only [(neg_le_abs (d y)).trans_lt (h y hy)]
  intro y hy
  exact sub_pos.mpr ((le_abs_self _).trans_lt (h y hy))

theorem opposite (L : Obs) (w d : Signal) (a : ℝ) (h : L d = 0 ∨ L w = 0) :
    (L (a • w + d))^2 = (L (a • w - d))^2 := by
  rw [map_add,map_sub,map_smul,smul_eq_mul]
  rcases h with h|h <;> simp [h]

/-- Signed twelve-bit entries with offset 2048. -/
def table : ℕ := 0x684427575a899918547fe6bf7c56f76d394980078175180053c94480092192180059b8006c875a75a7ee93291d92180080080080080d921800b477c59218009218008006ee80064c6e369450b3576fb8cd6df921ae680092180080092192171256092180080056d80068e95480081d80053c91d8e08009218005079219d864c50b50b91d8e06df92194583b92192191a526921991800870921625859645a7a50b50b83bc8a9218008008009c37a756a89a5f96dfb4f8006dfb58cfdb5f8007ee8007e06df6e3af997faa75ff6ac50780080080097f80054467c8002758005c28008c5820972800843800905ac49689d88006df8006df80f7f19b4af5af59216df

def perturb (x : ℕ) : ℤ := (((table >>> (12*x)) % 4096 : ℕ) : ℤ) - 2048

def floorMass (x : ℕ) : ℤ :=
  if x = 154 then 0 else if x = 119 then 165 else if x = 2 then 3 else 1

def poles (x : ℕ) : ℤ := if x = 154 ∨ x = 119 then 1 else 0

def readInt (v : ℕ → ℤ) (i : ℕ) := ∑ x ∈ (Extra.rows i).toFinset, v x

set_option maxRecDepth 4096 in
theorem totals : (∑ x ∈ D, perturb x) = 0 ∧ (∑ x ∈ D, floorMass x) = 336 ∧
    (∑ x ∈ D, poles x) = 2 ∧ perturb 154 = -708 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem check :
    ∀ i : Fin 175, i.val = 85 ∨ readInt perturb i = 0 ∨
      readInt floorMass i = 168 ∧ readInt poles i = 1 := by decide +kernel

def liftZ (z : ℕ → ℤ) : Signal := fun i => z i

theorem mass_lift (z) (A : Finset ℕ) :
    mass A (liftZ z) = ((∑ x ∈ A, z x : ℤ) : ℝ) := by
  simp [mass,liftZ]

theorem row_lift (z) {i} (h : i ∈ indices) :
    row i (liftZ z) = ((∑ x ∈ D, z x : ℤ) : ℝ) - 2*(readInt z i : ℝ) := by
  have hi : i ∈ Extra.I := mem_range.mpr ((mem_range.mp h).trans (by decide : 175 < 176))
  change mass D (liftZ z) - 2 * mass (Extra.R i) (liftZ z) = _
  rw [mass_lift,mass_lift,← Extra.tab hi]
  rfl


theorem right_failure {c : ℝ} (hc : 2 < c) : ¬ Ok c := by
  let r := 336/(c-2)
  have hr : 0 < r := div_pos (by norm_num) (sub_pos.mpr hc)
  let m := liftZ floorMass + r • liftZ poles
  let d := liftZ perturb
  have hp (x) (_ : x ∈ D) : 0 < m x := by
    change 0 < (floorMass x : ℝ) + r*(poles x : ℝ)
    unfold floorMass poles
    split_ifs <;> solve | tauto | norm_num | (norm_num; linarith)
  have ht : sensor c m = 0 := by
    have h₁ : mass D (liftZ floorMass) = 336 := by rw [mass_lift,totals.2.1];norm_num
    have h₂ : mass D (liftZ poles) = 2 := by rw [mass_lift,totals.2.2.1];norm_num
    have h₃ : coord (liftZ floorMass) = 0 := by simp [coord_eq,liftZ,floorMass]
    have h₄ : coord (liftZ poles) = 1 := by simp [coord_eq,liftZ,poles]
    change mass D m - c*coord m = 0
    unfold m
    rw [map_add,map_add,map_smul,map_smul,h₁,h₂,h₃,h₄,smul_eq_mul,smul_eq_mul]
    have hx : r*(c-2) = 336 := div_mul_cancel₀ _ (sub_pos.mpr hc).ne'
    linarith
  obtain ⟨a,hw,hv⟩ := endpoints m d hp
  have hm : Match (indices.erase 85) row (a • m + d) (a • m - d) := by
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    apply opposite
    rcases check ⟨i,mem_range.mp hi⟩ with h|h|⟨h₁,h₂⟩
    · exact (hne h).elim
    · left
      rw [show d = liftZ perturb from rfl,row_lift _ hi,totals.1,show readInt perturb i = 0 from h]
      norm_num
    right
    unfold m
    rw [map_add,map_smul,smul_eq_mul,row_lift _ hi,row_lift _ hi,totals.2.1,totals.2.2.1,
      show readInt floorMass i = 168 from h₁,show readInt poles i = 1 from h₂]
    norm_num
  intro he
  have hh := he 85 (by decide) _ _ hw hv hm (opposite _ _ _ _ (.inr ht)) 154 (by decide)
  have hd : d 154 = -708 := by change (perturb 154 : ℝ) = _;rw [totals.2.2.2];norm_num
  rw [Pi.add_apply,Pi.sub_apply,hd] at hh
  linarith

theorem threshold : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ c : ℝ, 2 - δ < c → (Ok c ↔ c ≤ 2) := by
  obtain ⟨δ,h,h',hl⟩ := left_open
  exact ⟨δ,h,h',fun c hc => ⟨fun hs => le_of_not_gt fun hg => right_failure hg hs,hl c hc⟩⟩


def literal := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  JRSeven.row i

theorem literal_eq {i} (hi : i ∈ indices) : literal i = Extra.R i := by
  rw [← OnePoint.match_row hi]
  have hn : i ≠ 175 := (mem_range.mp hi : i < 175).ne
  simp only [literal,OnePoint.patched,ite_eq_right hn]

theorem squared {i} (hi : i ∈ indices) (w : Signal) :
    (∑ x ∈ D, if x ∈ literal i then -w x else w x)^2 = (row i w)^2 := by
  rw [literal_eq hi,Extra.readout,row_eq]

end
end SensorRange

open SensorRange in
theorem Conjectures.TriangleLogSaving.Ks06 : (open scoped Classical in
let D := Finset.range 171
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let b := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  row i
let I := Finset.range 175
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let agree := fun (e : ℕ) (w v : ℕ → ℝ) => ∀ i ∈ I.erase e, sq D (b i) w = sq D (b i) v
let val := fun (c : ℝ) (w : ℕ → ℝ) => ((∑ i ∈ D, w i) - c*w 154)^2
let ok := fun c : ℝ => ∀ e ∈ I, ∀ w v : ℕ → ℝ,
  good D w → good D v → agree e w v → val c w = val c v → same w v
∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ c : ℝ, 2 - δ < c → (ok c ↔ c ≤ 2)) := by
  classical
  intro D tape row' b I good sq same' agree val ok
  have hm (e : ℕ) (w v : Signal) : agree e w v ↔ Match (indices.erase e) SensorRange.row w v := by
    have hh (i) (hi : i ∈ I.erase e) (u : Signal) :
        sq D (b i) u = (SensorRange.row i u)^2 := squared (Finset.mem_erase.mp hi).2 u
    exact ⟨fun h i hi => by rw [← hh i hi,← hh i hi];exact h i hi,
      fun h i hi => by rw [hh i hi,hh i hi];exact h i hi⟩
  have he (c : ℝ) : ok c ↔ Ok c :=
    ⟨fun h e hs w v hw hv ha => h e hs w v hw hv ((hm e w v).mpr ha),
     fun h e hs w v hw hv ha => h e hs w v hw hv ((hm e w v).mp ha)⟩
  obtain ⟨δ,h,h',hs⟩ := threshold
  exact ⟨δ,h,h',fun c hc => (he c).trans (hs c hc)⟩
