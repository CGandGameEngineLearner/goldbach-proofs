import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ClC02QPrice
import Conjectures.Bsd.ShaStarGrowStepV1.ClC06aPriceOps
import Conjectures.Bsd.ShaStarGrowStepV1.ClC07aModAddPad

noncomputable section

namespace Conjectures.Bsd.SgCloneCompactV1.Mod

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.SgCloneCompactV1
open Conjectures.Bsd.SgCloneCompactV1.P
open Filter Topology

-- === Eigenvector ===





open Filter Topology

structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Extract

variable {X : Type*} (E : Extract X)

def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}

lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
  intro p hp x _
  exact ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩

def half (x : X) (a b : ℝ) : Set (X → ℝ) :=
  {p | ∀ z, a * p z ≤ b * p (E.act x z)}

def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)

lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)

lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)

def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b

lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc

lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)

lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _

def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)

lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  let f (n : ℕ) (y : X) := p ((E.act x)^[n] y) / b ^ n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x) := by
    ext; simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, div_mul_eq_div_div, ← div_eq_inv_mul]
  have fo (n) : E.ok (f n) ∧ E.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [fs]
      exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
        E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
  have fn n := E.nonneg (fo n).1

  let t (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ _ _
  have t1 (n) : 1 ≤ t n E.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
  have toK (n) : E.ok (t n) ∧ E.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [ts]
      exact ⟨E.add ih.1 (fo _).1, E.keeps_add ih.2 (fo _).2⟩
  have tel (n) (y) : t n (E.act x y) = b * (t n y + f (n+1) y - p y) := by
    have fact (m) : f m (E.act x y) = b * f (m+1) y := by
      simp [fs, mul_inv_cancel_left₀ hb.ne']
    induction n with
    | zero => simpa [t0, f0] using fact 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, fact]
      ring

  let g (n) := (t n E.e)⁻¹ • t n
  have tp (n) := zero_lt_one.trans_le (t1 n)
  have gm n : g n ∈ E.slice :=
    ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le, inv_mul_cancel₀ (tp n).ne'⟩
  have gk n := E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le

  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q,hq,hq'⟩ := E.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in u, g n ∈ E.slice from .of_forall gm))
  have tend : Tendsto g u (𝓝 q) := hq'
  have tq := tendsto_pi_nhds.mp tend
  refine ⟨q, hq, fun x a c h => (E.closed_half ..).mem_of_tendsto tend
    (.of_forall fun n => gk n x a c h), ?_⟩

  by_cases hs : Summable (fun n => f n E.e)
  · have hng : ¬E.growth p x b := by
      intro hg
      obtain ⟨n,hl,hr⟩ := (hg.and_eventually
        (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
    refine ⟨Or.inr ?_, fun h => (hng h).elim⟩
    intro y
    rw [neg_mul, neg_mul, one_mul, neg_le_neg_iff, ← add_zero (q y)]
    obtain ⟨C,hC⟩ := E.bound y
    have fz : Tendsto (fun n => f (n+1) y) u (𝓝 0) := by
      refine squeeze_zero (fun n => fn _ _) (fun n => hC _ (fo _).1) ?_
      simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
    refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [tel, mul_left_comm]
    gcongr
    rw [mul_sub, mul_add]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
  · suffices h : q ∈ E.half x b 1 from ⟨Or.inl h, fun _ => h⟩
    have ts' : Tendsto (fun n => t n E.e) u atTop := by
      simp only [t, Finset.sum_apply]
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => fn n E.e)).mp hs).comp
        ((tendsto_add_atTop_nat 1).mono_left ul)
    intro y
    rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
    refine le_of_tendsto_of_tendsto (((tq y).sub
      (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [tel, ← mul_sub, mul_left_comm b]
    gcongr
    · exact (inv_pos.mpr (tp n)).le
    · exact le_add_of_nonneg_right (fn _ _)

lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  have qn := E.nonneg hq.1
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (q x)))).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : q x < b)
    rcases h x b ((qn _).trans_lt hb) with inc|dec
    · have := inc E.e
      rw [E.unit hq.1, hq.2, one_mul, mul_one] at this
      exact (hb.not_ge this).elim
    · simpa using dec y
  · rcases (qn x).eq_or_lt with hx | hx
    · simpa [← hx] using qn (E.act x y)
    refine le_of_tendsto_of_tendsto
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    rcases h x b hb.1 with inc|dec
    · simpa using inc y
    · have := dec E.e
      rw [E.unit hq.1, hq.2, neg_one_mul, mul_one, neg_le_neg_iff] at this
      exact (hb.2.not_ge this).elim

theorem find {p} (hp : p ∈ E.slice) (x : X) :
    ∃ q ∈ E.slice, (∀ y z, q (E.act y z) = q y * q z) ∧
      ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨p,hp,by simp⟩
    let b := s.max' hne
    obtain ⟨q,hq,_,_,h⟩ := E.step hp x b.property.1
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
      (E.nonneg hq.1 _)).trans (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim (ct.inter_iInter_nonempty
    (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1) (fun _ => E.closed_split ..) ?_) ?_
  swap
  · rintro q ⟨⟨hq,ht⟩,hs⟩
    refine ⟨q,hq,E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq',ht'⟩, hs'⟩ := ih
      obtain ⟨q,hq,hk,hs,_⟩ := E.step hq' a.1 a.2.2
      refine ⟨q, ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)

end Extract


-- === Extract ===




open Filter

variable {M : Type*} [CommMonoid M] {p q : M → ℝ}

def OrbitCone (p q : M → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) →
      a * q x ≤ ∑ i, b i * q (y i)

namespace OrbitCone

lemma coeff_le (h : OrbitCone p q) {a b : ℝ} {x y : M}
    (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by
  simpa using h a (fun _ : Unit => b) x (fun _ => y) (by simpa using hh)

lemma le_mul (h : OrbitCone p q) {b : ℝ} {x y : M}
    (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := by
  rw [← one_mul (q x)]
  apply h.coeff_le
  simpa using hh

lemma le (h : OrbitCone p q) {x y : M}
    (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := by
  rw [← one_mul (q y)]
  apply h.le_mul
  simpa using hh

lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x : M} {b : ℝ}
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa using hh

lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x : M} {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) :
    q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y (by simpa using hh)

lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) (x : M) : 0 ≤ q x := by
  rw [← one_mul (q x), ← zero_mul (q x)]
  exact h.coeff_le fun _ => by rw [zero_mul, one_mul]; apply hp

lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1

theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q : M →* ℝ, OrbitCone p q ∧
      ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  let E : Extract M := {
    ok := OrbitCone p
    e := 1
    act := (· * ·)
    nonneg h := h.nonneg hn
    smul h c hc I _ a b x y hh := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h a b x y hh) hc
    add h h' I _ a b x y hh := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact add_le_add (h a b x y hh) (h' a b x y hh)
    shift h z I _ a b x y hh :=
      h a b (z * x) (fun i => z * y i) fun t => by
        simpa only [mul_assoc, mul_left_comm z] using hh (z * t)
    unit _ _ := congrArg _ (mul_one _)
    commute _ _ _ _ := congrArg _ (mul_left_comm ..)
    bound z := by
      obtain ⟨C, h⟩ := hb z
      exact ⟨C, fun q hq => hq.le_mul (by simpa using h)⟩
    closed := by
      simp only [OrbitCone, Set.ofPred_forall]
      repeat' refine isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
  }
  obtain ⟨q, ⟨hq, h1⟩, hm, hg⟩ := E.find (p := p) ⟨refl p, hu⟩ x
  refine ⟨⟨⟨q, h1⟩, hm⟩, hq, fun b h => ?_⟩
  simpa [E] using hg b h

end OrbitCone

-- === Cost ===




namespace Separation


variable {S X Y : Type} [Finite X] [Finite Y]
  {L : Layout S X} {M : Layout S Y} {t t' : X → ℚ} {u : Y → ℚ}
  {x y z w : Obj ℚ S}

abbrev item (L : Layout S X) (t : X → ℚ) : Obj ℚ S := (Raw.of L t).obj

lemma item_mul (L : Layout S X) (t : X → ℚ) (M : Layout S Y) (u : Y → ℚ) :
    item L t * item M u = item (L.prod M) (tmul t u) := rfl

variable [Finite S] [Nonempty S]

def Pre : Obj ℚ S → Obj ℚ S → Prop :=
  Quotient.lift₂ (fun r s : Raw ℚ S => Comparison r.lay r.val s.lay s.val) (by
    intro r s r' s' f g
    change Raw.Rel r r' at f
    change Raw.Rel s s' at g
    exact propext
      ⟨fun h => (Comparison.of_res f.res).trans (h.trans (Comparison.of_res g.symm.res)),
       fun h => (Comparison.of_res f.symm.res).trans (h.trans (Comparison.of_res g.res))⟩)

namespace Pre

lemma obj {r s : Raw ℚ S} :
    Pre r.obj s.obj ↔ Comparison r.lay r.val s.lay s.val := Iff.rfl

lemma item_iff : Pre (item L t) (item M u) ↔ Comparison L t M u := Iff.rfl

lemma trans (h : Pre x y) (h' : Pre y z) : Pre x z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact obj.mpr ((obj.mp h).trans (obj.mp h'))

lemma mul (h : Pre x y) (h' : Pre z w) : Pre (x*z) (y*w) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction z using Obj.induct; induction w using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj, obj]
  exact (obj.mp h).tmul (obj.mp h')

lemma res (h : y.Res x) : Pre x y := by
  induction x using Obj.induct; induction y using Obj.induct
  exact obj.mpr (Comparison.of_res (Obj.res_obj.mp h))

lemma refl (x : Obj ℚ S) : Pre x x := res (Obj.Res.refl x)

end Pre

structure UnitData (S : Type) [Finite S] where
  raw : Raw ℚ S
  whole : ∀ x, Whole (raw.val x)
  unit : ∃ x, raw.val x = 1
  label : raw.obj.Res (item (Layout.shared id Bool) (shared S Bool ℚ))

namespace UnitData

variable (d : UnitData S) {n m : ℕ}

omit [Nonempty S] in
lemma ne : d.raw.obj ≠ 0 := by
  obtain ⟨x,hx⟩ := d.unit
  intro e
  rw [Raw.obj_zero.mp e] at hx
  exact zero_ne_one hx

lemma step (h : n ≤ m) : Pre (d.raw.obj ^ n) (d.raw.obj ^ m) := by
  induction m, h using Nat.le_induction with
  | base => exact Pre.refl _
  | succ m h ih =>
    rw [pow_succ]
    simpa only [mul_one] using ih.mul (Pre.res (Obj.Res.one d.ne))

lemma add (h : Pre (item L t) (d.raw.obj ^ n)) (h' : Pre (item L t') (d.raw.obj ^ n)) :
    Pre (item L (t+t')) (d.raw.obj ^ (n+1)) := by
  rw [pow_succ]
  refine Pre.trans ?_ ((Pre.refl _).mul (Pre.res d.label))
  rw [← Raw.power_obj] at h h' ⊢
  change Pre _ (item (d.raw.lay.pow n) (tpow d.raw.val n)) at h h'
  change Pre _ (item (d.raw.lay.pow n) (tpow d.raw.val n) * _)
  rw [item_mul, Pre.item_iff]
  obtain ⟨x,hx⟩ := d.unit
  exact comparison_add (Pre.item_iff.mp h) (Pre.item_iff.mp h')
    (fun _ => Whole.prod (fun _ _ => d.whole _)) ⟨fun _ => x, by simp [hx]⟩

lemma cofinal (x : Obj ℚ S) : ∃ n : ℕ, Pre x (d.raw.obj ^ n) := by
  classical
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  let a (i j : r.X) := (if j = i then (1 : ℚ) else 0) * r.val i
  have e : r.val = ∑ i, a i := by
    funext j
    simp [a, Finset.sum_apply]
  have p (i) : r.lay.Pure (a i) :=
    (Layout.pure_eq r.lay.local_id (r.lay.local_const _ i)).mul (r.lay.pure_const _)
  have h (s : Finset r.X) :
      Pre (item r.lay (∑ i ∈ s, a i)) (d.raw.obj ^ (s.card + 1)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, show item r.lay 0 = 0 from Raw.obj_zero.mpr rfl]
      exact Pre.res (Obj.Res.zero _)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      refine d.add ?_ ih
      refine Pre.trans ?_ (d.step (show 1 ≤ s.card + 1 by omega))
      rw [pow_one]
      exact Pre.res (Obj.Res.pure (r := Raw.of r.lay (a i)) d.ne (p i))
  refine ⟨(Finset.univ (α := r.X)).card + 1, ?_⟩
  change Pre (item r.lay r.val) _
  rw [e]
  exact h Finset.univ

open scoped Classical

def need (x : Obj ℚ S) : ℕ := Nat.find (d.cofinal x)

lemma need_le : d.need x ≤ n ↔ Pre x (d.raw.obj ^ n) :=
  ⟨fun h => (Nat.find_spec (d.cofinal x)).trans (d.step h), Nat.find_min' (d.cofinal x)⟩

lemma need_spec (x : Obj ℚ S) : Pre x (d.raw.obj ^ d.need x) := d.need_le.mp le_rfl

def cost (x : Obj ℚ S) : ℝ := 2 ^ d.need x

lemma cost_nonneg (x : Obj ℚ S) : 0 ≤ d.cost x := by unfold cost; positivity

lemma cost_one : d.cost 1 = 1 := by
  have : d.need 1 ≤ 0 := d.need_le.mpr (by rw [pow_zero]; exact Pre.refl _)
  rw [cost, Nat.eq_zero_of_le_zero this, pow_zero]

lemma cost_bound : d.cost x ≤ 2 ^ n ↔ Pre x (d.raw.obj ^ n) := by
  rw [cost, pow_le_pow_iff_right₀ one_lt_two, d.need_le]

lemma cost_mono (h : Pre x y) : d.cost x ≤ d.cost y :=
  d.cost_bound.mpr (h.trans (d.need_spec y))

lemma cost_mul (x y : Obj ℚ S) : d.cost (x*y) ≤ d.cost x * d.cost y := by
  unfold cost
  rw [← pow_add]
  apply d.cost_bound.mpr
  rw [pow_add]
  exact (d.need_spec x).mul (d.need_spec y)

lemma cost_add (L : Layout S X) (t t' : X → ℚ) :
    d.cost (item L (t+t')) ≤ 2*d.cost (item L t) + 2*d.cost (item L t') := by
  apply (d.cost_bound.mpr (d.add
    (d.need_le.mp (le_max_left _ _)) (d.need_le.mp (le_max_right _ _)))).trans
  rw [pow_succ']
  rcases le_total (d.need (item L t)) (d.need (item L t')) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (mul_nonneg zero_le_two (d.cost_nonneg _))
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (d.cost_nonneg _))

end UnitData

structure Point (S : Type) [Finite S] [Nonempty S] where
  q : Obj ℚ S →* ℝ
  nonneg (x : Obj ℚ S) : 0 ≤ q x
  zero : q 0 = 0
  mono {x y : Obj ℚ S} : Pre x y → q x ≤ q y
  binary {X : Type} [Finite X] (L : Layout S X) (t t' : X → ℚ) :
    q (item L (t+t')) ≤ 4 * max (q (item L t)) (q (item L t'))

theorem separate (d : UnitData S) (x : Obj ℚ S) {k : ℕ} (hk : 0 < k) :
    (∀ᶠ n : ℕ in atTop, Pre (x ^ n) (d.raw.obj ^ (k*n))) ∨
    ∃ p : Point S, p.q d.raw.obj ≤ 2 ∧ 2 ^ k ≤ p.q x := by
  obtain ⟨q,hq,hg⟩ := OrbitCone.extract d.cost_nonneg d.cost_one
    (fun z => ⟨_, d.cost_mul z⟩) x
  rcases lt_or_ge (q x) (2 ^ k) with h | h
  · left
    exact (hg _ h).mono fun n hn =>
      d.cost_bound.mp (by rw [pow_mul]; exact hn.le)
  right
  have hzero : q 0 = 0 := by
    by_contra hz
    have e : q x = 1 :=
      mul_right_cancel₀ hz (by rw [← map_mul, mul_zero, one_mul])
    exact (one_lt_pow₀ one_lt_two hk.ne').not_ge (e ▸ h)
  refine ⟨⟨q, hq.nonneg d.cost_nonneg, hzero, fun h =>
    hq.le (fun z => d.cost_mono (h.mul (Pre.refl z))), ?_⟩, ?_, h⟩
  · intro X _ L t t'
    have hc (z : Obj ℚ S) :
        d.cost (item L (t+t') * z) ≤
          2*d.cost (item L t * z) + 2*d.cost (item L t' * z) := by
      obtain ⟨r,rfl⟩ := z.exists_rep
      rw [show r.obj = item r.lay r.val from rfl, item_mul, item_mul, item_mul,
        show tmul (t+t') r.val = tmul t r.val + tmul t' r.val from
          funext (fun _ => add_mul ..)]
      exact d.cost_add _ _ _
    have ha := hq 1 (fun _ : Bool => 2) (item L (t+t'))
      (fun i => if i then item L t else item L t') (fun z => by simpa using hc z)
    simp only [one_mul, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at ha
    rw [show (4:ℝ) = 2 + 2 by norm_num, add_mul]
    exact ha.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) zero_le_two)
      (mul_le_mul_of_nonneg_left (le_max_right ..) zero_le_two))
  · have hh : d.cost d.raw.obj ≤ 2 := by
      rw [← pow_one (2 : ℝ), d.cost_bound, pow_one]
      exact Pre.refl _
    exact (hq.bound (map_one q) (d.cost_mul _)).trans hh

end Separation

end Conjectures.Bsd.SgCloneCompactV1.Mod
