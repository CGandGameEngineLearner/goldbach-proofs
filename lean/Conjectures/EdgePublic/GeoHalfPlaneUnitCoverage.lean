import Mathlib

namespace U05PlaneOpening
open Filter Topology

abbrev Pt := ℝ × ℝ

noncomputable def D (p q : Pt) := (p.1-q.1)^2+(p.2-q.2)^2

theorem rev (p q : Pt) : D p q = D q p := by unfold D; ring

theorem small (p q : Pt) (h : D p q ≤ 1) : |p.1-q.1| ≤ 1 ∧ |p.2-q.2| ≤ 1 := by
  unfold D at h
  constructor
  · apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    nlinarith [sq_nonneg (p.2-q.2)]
  · apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    nlinarith [sq_nonneg (p.1-q.1)]

def spaced (Y : Set Pt) := ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → 1 ≤ D p q

theorem grid {Y : Set Pt} (hs : spaced Y) (b c : ℝ) :
    {p ∈ Y | |p.1| ≤ b ∧ |p.2| ≤ c}.Finite := by
  have range (x t : ℝ) (h : |x| ≤ t) : ⌊2*x⌋ ∈ Set.Icc ⌊2*(-t)⌋ ⌊2*t⌋ :=
    ⟨Int.floor_mono (by linarith [(abs_le.mp h).1]),Int.floor_mono (by linarith [(abs_le.mp h).2])⟩
  have gap (x y : ℝ) (e : ⌊2*x⌋ = ⌊2*y⌋) : (x-y)^2 < 1/4 := by
    have h₁ := Int.lt_floor_add_one (2*x)
    have h₂ := Int.floor_le (2*x)
    rw [e] at h₁ h₂
    nlinarith [Int.floor_le (2*y),Int.lt_floor_add_one (2*y),
      mul_pos (show 0 < 1-2*(x-y) by linarith [Int.floor_le (2*y)])
        (show 0 < 1+2*(x-y) by linarith [Int.lt_floor_add_one (2*y)])]
  apply Set.Finite.of_injOn (f := fun p : Pt => (⌊2*p.1⌋,⌊2*p.2⌋)) _ _
    ((Set.finite_Icc ⌊2*(-b)⌋ ⌊2*b⌋).prod (Set.finite_Icc ⌊2*(-c)⌋ ⌊2*c⌋))
  · exact fun _ hp => ⟨range _ _ hp.2.1,range _ _ hp.2.2⟩
  · intro p hp q hq e
    by_contra hn
    have hd := hs _ hp.1 _ hq.1 hn
    unfold D at hd
    linarith [gap p.1 q.1 (congrArg Prod.fst e),gap p.2 q.2 (congrArg Prod.snd e)]

def hole (Y : Set Pt) (y x : ℝ) := ∀ p ∈ Y, p.2 = y → 1/2 < |p.1-x|

theorem cuts {Y : Set Pt} (hs : spaced Y) (L : ℝ) :
    ∃ (R : ℝ) (c : ℝ → ℝ), 1 ≤ R ∧ ∀ y : ℝ, |y| ≤ L →
      |c y| ≤ R ∧ ((∃ t, hole Y y t) → hole Y y (c y)) := by
  classical
  have h : ∀ y, ∃ t, (hole Y y 0 → t = 0) ∧ ((∃ s, hole Y y s) → hole Y y t) := by
    intro y
    by_cases e : hole Y y 0
    · exact ⟨0,fun _ => rfl,fun _ => e⟩
    by_cases u : ∃ s, hole Y y s
    · exact ⟨u.choose,fun h => (e h).elim,fun _ => u.choose_spec⟩
    exact ⟨0,fun _ => rfl,fun h => (u h).elim⟩
  choose c hc using h
  obtain ⟨b,hb⟩ := ((grid hs 1 L).image (fun p => |c p.2|)).bddAbove
  refine ⟨max 1 b,c,le_max_left _ _,fun y hy => ⟨?_,(hc y).2⟩⟩
  by_cases e : hole Y y 0
  · rw [(hc y).1 e,abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  unfold hole at e
  push Not at e
  obtain ⟨p,hp,he,hd⟩ := e
  rw [sub_zero] at hd
  exact le_trans (hb (show |c y| ∈ _ from ⟨p,⟨hp,by linarith,he ▸ hy⟩,by dsimp; rw [he]⟩))
    (le_max_right _ _)

theorem fullGap {Y : Set Pt} (hs : spaced Y) {p q : Pt} (hq : q ∈ Y)
    (hn : p.2 ≠ q.2) (h : ¬ ∃ t, hole Y p.2 t) : 1/2 ≤ |p.2-q.2| := by
  have e : ¬hole Y p.2 q.1 := fun u => h ⟨_,u⟩
  unfold hole at e
  push Not at e
  obtain ⟨r,hr,he,hd⟩ := e
  have H := hs r hr q hq (fun t => hn (he.symm.trans (congrArg Prod.snd t)))
  unfold D at H
  rw [he] at H
  by_contra! hh
  nlinarith [sq_abs (p.2-q.2),sq_abs (r.1-q.1),abs_nonneg (p.2-q.2),abs_nonneg (r.1-q.1)]

noncomputable def fee (s : Pt → ℝ) (R : ℝ) (p : Pt) :=
  (if s p = 0 then -|p.1| else s p * p.1) - R

theorem directions {Y : Set Pt} (hs : spaced Y) (L : ℝ) :
    ∃ (s : Pt → ℝ) (R : ℝ), 1 ≤ R ∧
      (∀ p, |s p| ≤ 1 ∧ fee s R p ≤ 0 ∧
        (R < |p.1| → fee s R p = -|p.1| - R ∧
          (s p ≠ 0 → s p = if p.1 < 0 then 1 else -1))) ∧
      ∀ p ∈ Y, ∀ q ∈ Y, D p q = 1 → |p.2| ≤ L →
        (p.2 = q.2 → s p = s q) ∧ (s p = 0 → p.2 ≠ q.2 → 1/2 ≤ |p.2-q.2|) := by
  classical
  obtain ⟨R,c,hR,hc⟩ := cuts hs L
  let s : Pt → ℝ := fun p =>
    if |p.2| ≤ L ∧ ∃ t, hole Y p.2 t then (if p.1 < c p.2 then 1 else -1) else 0
  refine ⟨s,R,hR,?_,?_⟩
  · intro p
    have sb : |s p| ≤ 1 := by unfold s; split_ifs <;> norm_num
    have tail (hp : R < |p.1|) (hz : s p ≠ 0) : s p = if p.1 < 0 then 1 else -1 := by
      unfold s at *
      split_ifs at hz ⊢ <;> try contradiction
      all_goals try rfl
      all_goals
        obtain ⟨ht,_⟩ : |p.2| ≤ L ∧ ∃ t, hole Y p.2 t := by assumption
        rcases abs_le.mp (hc _ ht).1 with ⟨l,r⟩
        rcases lt_abs.mp hp with h|h <;> linarith
    have eq (hp : R < |p.1|) : fee s R p = -|p.1| - R := by
      unfold fee
      split
      · rfl
      next hz =>
        rw [tail hp hz]
        split
        next ht => rw [abs_of_neg ht]; ring
        next ht => rw [abs_of_nonneg (le_of_not_gt ht)]; ring
    refine ⟨sb,?_,fun hp => ⟨eq hp,tail hp⟩⟩
    rcases lt_or_ge R |p.1| with hp|hp
    · rw [eq hp]; linarith [abs_nonneg p.1]
    unfold fee
    split
    · linarith [abs_nonneg p.1]
    · have e := mul_le_mul_of_nonneg_right sb (abs_nonneg p.1)
      rw [← abs_mul] at e
      linarith [le_abs_self (s p*p.1)]
  · intro p hp q hq hd hl
    constructor
    · intro he
      have hx := abs_le.mp (small p q hd.le).1
      unfold s
      rw [← he]
      split
      next h =>
        have hg := (hc _ hl).2 h.2
        have ap := lt_abs.mp (hg p hp rfl)
        have aq := lt_abs.mp (hg q hq he.symm)
        split_ifs <;> first | rfl | rcases ap with u|u <;> rcases aq with v|v <;> linarith
      · rfl
    · intro hz hn
      apply fullGap hs hq hn
      intro hh
      simp [s,hl,hh] at hz
      split at hz <;> norm_num at hz

noncomputable def amp (s : Pt → ℝ) (R H a : ℝ) (p : Pt) :=
  max 0 (H-p.2+a*fee s R p)

noncomputable def V (s : Pt → ℝ) (R H a : ℝ) (p : Pt) : Pt :=
  (s p * a * amp s R H a p, -amp s R H a p)

noncomputable def work (v : Pt → Pt) (p q : Pt) :=
  (q.1-p.1)*((v q).1-(v p).1)+(q.2-p.2)*((v q).2-(v p).2)

theorem workRev (v : Pt → Pt) (p q : Pt) : work v p q = work v q p := by unfold work; ring

theorem same (s : Pt → ℝ) (R H a : ℝ) {p q : Pt} (he : s p = s q)
    (hh : p.2 = q.2 ∨ s p ≠ 0) : 0 ≤ work (V s R H a) p q := by
  by_cases hz : s p = 0
  · simp [work,V,← he,hz,hh.resolve_right (not_not.mpr hz)]
  let t := fun r : Pt => H-r.2+a*fee s R r
  have e : work (V s R H a) p q = (t q - t p) * (max 0 (t q) - max 0 (t p)) := by
    simp only [work,V,amp,t,fee,← he,ite_eq_right hz]
    ring
  rw [e]
  rcases le_total (t p) (t q) with h|h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (max_le_max le_rfl h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (max_le_max le_rfl h))

theorem steep (s : Pt → ℝ) (R H a : ℝ)
    (hb : ∀ p, |s p| ≤ 1 ∧ fee s R p ≤ 0) (hH : 0 < H)
    (ha : 0 < a) (ha' : a ≤ 1/4) (haH : a*H ≤ 1/16)
    {p q : Pt} (hp : 0 ≤ p.2) (hx : |p.1-q.1| ≤ 1) (hy : 1/2 ≤ q.2-p.2)
    (hf : fee s R q - fee s R p ≤ 1) :
    0 ≤ work (V s R H a) p q := by
  let u := amp s R H a p
  let v := amp s R H a q
  have hu : 0 ≤ u := le_max_left _ _
  have hv : 0 ≤ v := le_max_left _ _
  have bd (x : Pt) (hx : 0 ≤ x.2) : amp s R H a x ≤ H :=
    max_le hH.le (by linarith [mul_nonpos_of_nonneg_of_nonpos ha.le (hb x).2])
  have est : |(q.1-p.1)*(s q*a*v-s p*a*u)| ≤ a*v+a*u := by
    rw [abs_mul]
    have dx : |q.1-p.1| ≤ 1 := by rwa [abs_sub_comm]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) dx)
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos ha,abs_of_nonneg hu,abs_of_nonneg hv]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha.le (hb q).1) hv)
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha.le (hb p).1) hu)
  have ev : a*v+a*u ≤ (q.2-p.2)*(u-v) := by
    rcases hv.eq_or_lt with h0|h0
    · rw [← h0,mul_zero,zero_add,sub_zero]
      exact mul_le_mul_of_nonneg_right (by linarith) hu
    have step : 1/4 ≤ u-v := by
      have lo : H-p.2+a*fee s R p ≤ u := le_max_right _ _
      have he : v = H-q.2+a*fee s R q := max_eq_right (by
        change 0 < max 0 (H-q.2+a*fee s R q) at h0
        exact ((lt_max_iff.mp h0).resolve_left (lt_irrefl _)).le)
      rw [he]
      linarith [mul_le_mul_of_nonneg_left hf ha.le]
    have up : u ≤ H := bd _ hp
    have vp : v ≤ H := bd _ (by linarith)
    linarith [mul_le_mul_of_nonneg_left up ha.le, mul_le_mul_of_nonneg_left vp ha.le,
      mul_le_mul hy step (by norm_num) (by linarith)]
  change 0 ≤ (q.1-p.1)*(s q*a*v-s p*a*u)+(q.2-p.2)*(-v - -u)
  linarith [(abs_le.mp est).1]

theorem near (s : Pt → ℝ) (R H : ℝ) (hb : ∀ p, fee s R p ≤ 0)
    (p q : Pt) (hy : p.2 < q.2) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 ≤ work (V s R H a) p q := by
  by_cases h : H ≤ p.2
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 < a := ha
    have hz (x : Pt) (hx : H ≤ x.2) : amp s R H a x = 0 :=
      max_eq_left (by linarith [mul_nonpos_of_nonneg_of_nonpos ha'.le (hb x)])
    simp [work,V,hz p h,hz q (h.trans hy.le)]
  have h₀ : 0 < work (V s R H 0) p q := by
    have hm : max 0 (H-q.2) < max 0 (H-p.2) := by
      rw [max_eq_right (by linarith : 0 ≤ H-p.2)]
      exact max_lt (by linarith) (by linarith)
    simp only [work,V,amp,mul_zero,zero_mul,add_zero,sub_self,zero_add]
    exact mul_pos (by linarith) (by linarith)
  have hc : ContinuousAt (fun a => work (V s R H a) p q) 0 := by
    unfold work V amp
    fun_prop
  exact ((continuousAt_const.eventually_lt hc h₀).filter_mono nhdsWithin_le_nhds).mono
    fun _ h => h.le

theorem motion {Y : Set Pt} (hs : spaced Y) (hn : ∀ p ∈ Y, 0 ≤ p.2)
    {z : Pt} (hz : z ∈ Y) :
    ∃ v : Pt → Pt, v z ≠ 0 ∧ {p ∈ Y | v p ≠ 0}.Finite ∧
      ∀ p ∈ Y, ∀ q ∈ Y, D p q = 1 → 0 ≤ work v p q := by
  let H := z.2+1
  have hH : 0 < H := by unfold H; linarith [hn z hz]
  obtain ⟨s,R,hR,hb,hc⟩ := directions hs (H+1)
  let K := {p ∈ Y | |p.1| ≤ R+3 ∧ |p.2| ≤ H+1}
  have hk : K.Finite := grid hs _ _
  have ev : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ p ∈ K, ∀ q ∈ K, p.2 < q.2 → 0 ≤ work (V s R H a) p q := by
    refine hk.eventually_all.mpr fun p _ => hk.eventually_all.mpr fun q _ => ?_
    by_cases h : p.2 < q.2
    · exact (near s R H (fun x => (hb x).2.1) p q h).mono fun _ e _ => e
    exact Eventually.of_forall fun _ h' => (h h').elim
  have evz : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < amp s R H a z := by
    have e : ContinuousAt (fun a => amp s R H a z) 0 := by unfold amp; fun_prop
    exact (continuousAt_const.eventually_lt e (show 0 < amp s R H 0 z by
      simp [amp,H])).filter_mono nhdsWithin_le_nhds
  have evb : ∀ᶠ a in 𝓝[>] (0:ℝ), a*H < 1/16 := by
    have e : ContinuousAt (fun a : ℝ => a*H) 0 := by fun_prop
    exact (e.eventually_lt continuousAt_const (by norm_num : (0:ℝ)*H < 1/16)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a,⟨⟨⟨he,hz'⟩,haH⟩,ha'⟩,ha⟩ := ((((ev.and evz).and evb).and
    ((eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num)).filter_mono nhdsWithin_le_nhds)).and
      (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin)).exists
  let v := V s R H a
  have high (x : Pt) (h : H ≤ x.2) : v x = 0 := by
    have h0 : amp s R H a x = 0 := max_eq_left
      (by linarith [mul_nonpos_of_nonneg_of_nonpos ha.le (hb x).2.1])
    simp [v,V,h0]
  have fin : {p ∈ Y | v p ≠ 0}.Finite := by
    apply (grid hs (R+H/a) H).subset
    intro p hp
    have hy := hn _ hp.1
    have ht : p.2 < H := lt_of_not_ge (fun e => hp.2 (high p e))
    refine ⟨hp.1,?_,by rw [abs_of_nonneg hy]; exact ht.le⟩
    rcases le_or_gt |p.1| R with e|e
    · exact le_trans e (le_add_of_nonneg_right (by positivity))
    by_contra! h'
    have h0 : amp s R H a p = 0 := by
      unfold amp
      rw [((hb p).2.2 e).1]
      apply max_eq_left
      have h1 := (div_lt_iff₀ ha).mp (show H/a < |p.1| - R by linarith)
      nlinarith [mul_nonneg ha.le (show 0 ≤ R by linarith)]
    exact hp.2 (by simp [v,V,h0])
  have pos (p : Pt) (hp : p ∈ Y) (q : Pt) (hq : q ∈ Y) (heq : D p q = 1)
      (hpy : p.2 ≤ q.2) : 0 ≤ work v p q := by
    by_cases h : H ≤ p.2
    · simp [work,high _ h,high _ (h.trans hpy)]
    obtain ⟨dx,dy⟩ := small p q heq.le
    have yp : |p.2| ≤ H+1 := by rw [abs_of_nonneg (hn _ hp)]; linarith
    have yq : |q.2| ≤ H+1 := by rw [abs_of_nonneg (hn _ hq)]; linarith [(abs_le.mp dy).1]
    rcases hpy.eq_or_lt with h0|h0
    · exact same _ _ _ _ ((hc _ hp _ hq heq yp).1 h0) (.inl h0)
    rcases le_or_gt |p.1| (R+1) with he'|he'
    · have ht : |q.1| ≤ R+3 := by
        linarith [abs_sub_abs_le_abs_sub q.1 p.1,abs_sub_comm q.1 p.1]
      exact he p ⟨hp,by linarith,yp⟩ q ⟨hq,ht,yq⟩ h0
    have hxp : R < |p.1| := by linarith
    have hxq : R < |q.1| := by linarith [abs_sub_abs_le_abs_sub p.1 q.1]
    obtain ⟨fp,sp⟩ := (hb p).2.2 hxp
    obtain ⟨fq,sq⟩ := (hb q).2.2 hxq
    have handle (d : 1/2 ≤ |p.2-q.2|) : 0 ≤ work v p q := by
      rw [abs_of_neg (sub_neg.mpr h0)] at d
      apply steep _ _ _ _ (fun x => ⟨(hb x).1,(hb x).2.1⟩) hH ha ha'.le haH.le
        (hn _ hp) dx (by linarith)
      rw [fp,fq]
      linarith [abs_sub_abs_le_abs_sub p.1 q.1]
    by_cases up : s p = 0
    · exact handle ((hc _ hp _ hq heq yp).2 up h0.ne)
    by_cases uq : s q = 0
    · apply handle
      rw [abs_sub_comm]
      exact (hc _ hq _ hp ((rev _ _).trans heq) yq).2 uq h0.ne'
    apply same _ _ _ _ _ (.inr up)
    rw [sp up,sq uq]
    obtain ⟨l,r⟩ := abs_le.mp dx
    split_ifs <;> first | rfl | rcases lt_abs.mp hxp with t|t <;> linarith
  refine ⟨v,?_,fin,?_⟩
  · intro hw
    have ht := congrArg Prod.snd hw
    change -amp s R H a z = 0 at ht
    linarith
  · intro p hp q hq e
    rcases le_total p.2 q.2 with h|h
    · exact pos p hp q hq e h
    rw [workRev]
    exact pos q hq p hp ((rev _ _).trans e) h

noncomputable def move (v : Pt → Pt) (t : ℝ) (p : Pt) : Pt :=
  (p.1 + t*(v p).1,p.2 + t*(v p).2)

theorem pair {Y : Set Pt} (hs : spaced Y) (v : Pt → Pt)
    (hw : ∀ p ∈ Y, ∀ q ∈ Y, D p q = 1 → 0 ≤ work v p q)
    (p : Pt) (hp : p ∈ Y) (q : Pt) (hq : q ∈ Y) (hne : p ≠ q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 ≤ D (move v t p) (move v t q) ∧
      (v p ≠ v q → 1 < D (move v t p) (move v t q)) := by
  rcases (hs p hp q hq hne).eq_or_lt with h|h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h₀ : 0 < t := ht
    have e : D (move v t p) (move v t q) =
        1 + 2*t*work v p q + t^2*D (v p) (v q) := by
      rw [h]
      unfold D move work
      dsimp
      ring
    rw [e]
    have h₁ : 0 ≤ 2*t*work v p q := mul_nonneg (by positivity) (hw _ hp _ hq h.symm)
    have h₂ : 0 ≤ D (v p) (v q) := by unfold D; positivity
    refine ⟨by linarith [mul_nonneg (sq_nonneg t) h₂], ?_⟩
    intro hne'
    have h3 : 0 < D (v p) (v q) := by
      by_contra! hl
      unfold D at hl
      apply hne'
      exact Prod.ext (sub_eq_zero.mp (by nlinarith [sq_nonneg ((v p).2-(v q).2)]))
        (sub_eq_zero.mp (by nlinarith [sq_nonneg ((v p).1-(v q).1)]))
    linarith [mul_pos (sq_pos_of_pos h₀) h3]
  · have hc : ContinuousAt (fun t => D (move v t p) (move v t q)) 0 := by
      unfold D move
      fun_prop
    have e : 1 < D (move v 0 p) (move v 0 q) := by simpa [move,D] using h
    exact ((continuousAt_const.eventually_lt hc e).filter_mono nhdsWithin_le_nhds).mono
      fun _ t => ⟨t.le,fun _ => t⟩

theorem exterior {Y : Set Pt} (hs : spaced Y) (v : Pt → Pt)
    (hw : ∀ p ∈ Y, ∀ q ∈ Y, D p q = 1 → 0 ≤ work v p q)
    (p : Pt) (hp : p ∈ Y) (hn : v p ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q ∈ Y, v q = 0 → 1 < D (move v t p) q := by
  let K := {q ∈ Y | |q.1| ≤ |p.1|+2 ∧ |q.2| ≤ |p.2|+2}
  have hk : K.Finite := grid hs _ _
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q ∈ K, v q = 0 → 1 < D (move v t p) q := by
    refine hk.eventually_all.mpr fun q hq => ?_
    by_cases hv : v q = 0
    · have hne : p ≠ q := fun e => hn (e.symm ▸ hv)
      filter_upwards [pair hs v hw p hp q hq.1 hne] with t ht _
      have e : move v t q = q := by simp [move,hv]
      rw [← e]
      exact ht.2 (by rwa [hv])
    exact Eventually.of_forall fun _ h => (hv h).elim
  have hc : ContinuousAt (fun t => D (move v t p) p) 0 := by unfold D move; fun_prop
  have he := hc.eventually_lt continuousAt_const (show D (move v 0 p) p < 1 by simp [D,move])
  filter_upwards [ev,he.filter_mono nhdsWithin_le_nhds] with t ht hd q hq hv
  by_contra! h
  obtain ⟨h₁,h₂⟩ := small _ _ h
  obtain ⟨k₁,k₂⟩ := small _ _ hd.le
  have bound (a b c : ℝ) (l : |a-b| ≤ 1) (r : |a-c| ≤ 1) : |b| ≤ |c|+2 := by
    linarith [abs_sub_abs_le_abs_sub b a,abs_sub_comm b a,abs_sub_abs_le_abs_sub a c]
  exact (ht q ⟨hq,bound _ _ _ h₁ k₁,bound _ _ _ h₂ k₂⟩ hv).not_ge h

end U05PlaneOpening

open U05PlaneOpening Filter Topology

theorem Conjectures.EdgePublic.GeoHalfPlaneUnitCoverage : (by
  classical
  exact (let d2 := fun (p q : ℝ×ℝ) => (p.1-q.1)^2+(p.2-q.2)^2
let sep := fun (F : Finset (ℝ×ℝ)) => ∀ p ∈ F, ∀ q ∈ F, p ≠ q → 1 ≤ d2 p q
∀ X : Set (ℝ×ℝ), (∀ p ∈ X, 0 ≤ p.2) →
 (∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ d2 p q) →
 (∀ F J : Finset (ℝ×ℝ), (∀ p ∈ F, p ∈ X) → sep J →
   (∀ p ∈ J, ∀ q ∈ X, q ∉ (F : Set (ℝ×ℝ)) → 1 < d2 p q) →
   J.sum (fun p => p.2) ≤ F.sum (fun p => p.2)) →
 ∀ q : ℝ×ℝ, 0 < q.2 → ∃ p ∈ X, d2 p q < 1)) := by
  classical
  intro d2 sep X nn dist opt z hz
  by_contra! miss
  let Y := insert z X
  have hs : spaced Y := by
    intro p hp q hq hn
    rcases Set.mem_insert_iff.mp hp with rfl|hpX <;> rcases Set.mem_insert_iff.mp hq with rfl|hqX
    · exact (hn rfl).elim
    · rw [rev]; exact miss q hqX
    · exact miss p hpX
    · exact dist p hpX q hqX hn
  have hY : z ∈ Y := Set.mem_insert _ _
  have nonneg : ∀ p ∈ Y, 0 ≤ p.2 := by
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl|hp
    · exact hz.le
    exact nn p hp
  obtain ⟨v,hv,hfin,hw⟩ := motion hs nonneg hY
  let S := hfin.toFinset
  have mem (p) : p ∈ S ↔ p ∈ Y ∧ v p ≠ 0 := hfin.mem_toFinset
  have hzS : z ∈ S := (mem z).mpr ⟨hY,hv⟩
  let R := S.erase z
  have sr (p) (hp : p ∈ R) : p ∈ X :=
    (Set.mem_insert_iff.mp ((mem p).mp (Finset.mem_of_mem_erase hp)).1).resolve_left
      (Finset.ne_of_mem_erase hp)
  have nz : z ∉ X := by
    intro h
    have e : 1 ≤ D z z := miss z h
    norm_num [D] at e
  have inside : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      1 ≤ D (move v t p) (move v t q) := by
    refine S.eventually_all.mpr fun p hp => S.eventually_all.mpr fun q hq => ?_
    by_cases he : p = q
    · exact Eventually.of_forall fun _ h => (h he).elim
    exact (pair hs v hw p ((mem p).mp hp).1 q ((mem q).mp hq).1 he).mono fun _ h _ => h.1
  have outside : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ q ∈ Y, v q = 0 → 1 < D (move v t p) q :=
    S.eventually_all.mpr fun p hp =>
      exterior hs v hw p ((mem p).mp hp).1 ((mem p).mp hp).2
  have cont : ContinuousAt (fun t => ∑ p ∈ S, (move v t p).2) 0 := by
    unfold move
    fun_prop
  have gain : (∑ p ∈ R, p.2) < ∑ p ∈ S, (move v 0 p).2 := by
    simp only [move,zero_mul,add_zero]
    rw [← Finset.sum_erase_add S Prod.snd hzS]
    exact lt_add_of_pos_right _ hz
  obtain ⟨t,⟨hi,ho⟩,hg⟩ := ((inside.and outside).and
    ((continuousAt_const.eventually_lt cont gain).filter_mono nhdsWithin_le_nhds)).exists
  have inj : Set.InjOn (move v t) ↑S := by
    intro p hp q hq e
    by_contra h
    have hh := hi p hp q hq h
    norm_num [e,D] at hh
  have bound := opt R (S.image (move v t)) sr (by
    intro p hp q hq h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact hi a ha b hb (fun e => h (congrArg _ e))) (by
    intro p hp q hq hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    have hqY : q ∈ Y := Set.mem_insert_of_mem z hq
    exact ho a ha q hqY (by
      by_contra hv'
      exact hn (Finset.mem_erase.mpr ⟨fun e => nz (e ▸ hq),(mem q).mpr ⟨hqY,hv'⟩⟩)))
  rw [Finset.sum_image inj] at bound
  exact hg.not_ge bound
