import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ClC06bCompactDet
import Conjectures.Bsd.ShaStarGrowStepV1.ClC07cModCrit
import Conjectures.Bsd.ShaStarGrowStepV1.ClC09TwistMatch

noncomputable section

namespace Conjectures.Bsd.SgCloneCompactV1.Clone

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaStarGrowV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.SgCloneCompactV1
open Conjectures.Bsd.SgCloneCompactV1.P
open Conjectures.Bsd.SgCloneCompactV1.Mod
open Conjectures.Bsd.SgCloneCompactV1.Twist
open Filter Topology
open scoped Classical

variable {S : Type} {C : SgCut S}

lemma log_bits (n : ℕ) : Real.log (Nat.card (SgBits n)) = n * Real.log 2 := by
  simp [SgBits, Nat.card_eq_fintype_card]

lemma hit_pull {T I : Type} [Fintype I] [Nonempty I] {W : Finset S → ℝ} {p : SgRate W}
    (g : T → S) (f : I → T) (t : T) {D : ℝ} {N : ℕ} :
    SgHit (pr_pull p g) f t D N ↔ SgHit p (g ∘ f) (g t) D N := by
  simp only [SgHit, pr_pull_val, SgCvLay, Layout.map_prod, Layout.map_atom, Layout.shared,
    Layout.map_pi, Function.comp_apply]

lemma sg_on_wall (C : SgCut S) : C.root ∈ C.wall := by
  simpa [SgCut.wall] using And.intro C.left_out C.right_out

lemma together_root (C : SgCut S) (x : S) : SgTogether C x C.root := by
  by_cases h : x ∈ C.right
  · exact .inr ⟨fun g => Set.disjoint_left.mp C.disjoint g h, C.left_out⟩
  exact .inl ⟨h, C.right_out⟩

private def toTwistCut (C : SgCut S) : Cut S :=
  ⟨C.left, C.right, C.disjoint, C.root, C.left_out, C.right_out⟩

def bits (A : Token S) (q : MPrice S) : ℝ :=
  A.cost q / Real.log 2

lemma bits_val (A : Token S) (q : MPrice S) :
    q.price.val A.lay A.tensor = ↑(bits A q * Real.log 2) := by
  rw [bits, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']; exact A.val _

def Good (C : SgCut S) (A : Token S) : Prop :=
  (∃ F : Fork (toTwistCut C) A.lay, F.Fixed A.tensor) ∧
    (∀ x, Whole (A.tensor x)) ∧ (∃ x, A.tensor x = 1)

lemma Good.mul {A B : Token S} (ha : Good C A) (hb : Good C B) : Good C (Token.mul A B) := by
  obtain ⟨⟨F, hF⟩, w, x, hx⟩ := ha
  obtain ⟨⟨G, hG⟩, v, y, hy⟩ := hb
  exact ⟨⟨_, Fork.Fixed.prod hF hG⟩, fun _ => Whole.mul (w _) (v _),
    (x, y), by change A.tensor x * B.tensor y = 1; rw [hx, hy, one_mul]⟩

lemma good_base : Good C (Token.base S) :=
  ⟨⟨_, Fork.fixedLeft (fun _ _ _ _ => trivial) _⟩, fun _ => Whole.one, (), rfl⟩

def mint (C : SgCut S) : AddSubgroup (MPrice S → ℝ) where
  carrier := {g | ∃ A B, Good C A ∧ Good C B ∧ ∀ q, g q = bits A q - bits B q}
  zero_mem' := ⟨_, _, good_base, good_base, by simp⟩; add_mem' := by
    rintro _ _ ⟨_, _, a, b, f⟩ ⟨_, _, a', b', g⟩
    refine ⟨_, _, a.mul a', b.mul b', fun q => ?_⟩
    simp only [Pi.add_apply, f, g, bits, Token.cost_mul]
    ring
  neg_mem' := by
    rintro _ ⟨_, _, a, b, f⟩
    exact ⟨_, _, b, a, by simp [f]⟩

def Page (C : SgCut S) (e : S → S) :=
  (∀ x, e x ∉ C.right) ∨ (∀ x, e x ∉ C.left)

lemma together_page {x y} (h : SgTogether C x y) :
    ∃ e, Page C e ∧ e x = x ∧ e y = y ∧ ∀ z ∈ C.wall, e z = z := by
  rcases h with h | h
  · refine ⟨fun z => if z ∈ C.right then x else z,
      .inl (by intro z; dsimp only; split; exact h.1; assumption),
      ite_eq_right h.1, ite_eq_right h.2, fun _ hw => ite_eq_right (fun g => hw (.inr g))⟩
  · refine ⟨fun z => if z ∈ C.left then x else z,
      .inr (by intro z; dsimp only; split; exact h.1; assumption),
      ite_eq_right h.1, ite_eq_right h.2, fun _ hw => ite_eq_right (fun g => hw (.inl g))⟩

def thread (x y : S) (n : ℕ) : Token S :=
  ⟨_, Layout.wire x y (SgBits n), wire _ _, fun h => by
    have := congrFun h (default, default)
    simp [wire] at this⟩

lemma bits_thread (x y : S) (n : ℕ) (q : MPrice S) :
    bits (thread x y n) q = n * q.d x y := by
  rw [bits, div_eq_iff (Real.log_pos one_lt_two).ne']
  exact (mprice_real_pair q x y (SgBits n)).trans (by rw [log_bits]; ring)

variable [Fintype S] [Nonempty S]

lemma page_mem {e} (h : Page C e) (A : Token S) :
    (fun q => bits A (mpricePull q e)) ∈ mint C := by
  obtain ⟨t, w, ⟨x, g⟩, a, b⟩ := normalize A.lay A.ne
  let T : Token S := ⟨_, A.lay.map e, t,
    fun ht => one_ne_zero (g.symm.trans (congrFun ht x))⟩
  refine ⟨T, _, ⟨?_, w, x, g⟩, good_base, fun q => ?_⟩
  · rcases h with h | h
    · exact ⟨_, Fork.fixedLeft (L := A.lay.map e) (fun s hs _ _ z hz => (h z (hz ▸ hs)).elim) _⟩
    · exact ⟨_, Fork.fixedRight (L := A.lay.map e) (fun s hs _ _ z hz => (h z (hz ▸ hs)).elim) _⟩
  · have v : A.cost (mpricePull q e) = T.cost q := by
      rw [← WithBot.coe_eq_coe, ← A.val, ← T.val]
      exact le_antisymm (q.preserves e a) (q.preserves e b)
    simp [bits, v, Token.cost_base]

lemma together_money {x y} (h : SgTogether C x y) (n : ℕ) :
    (fun q : MPrice S => n * q.d x y) ∈ mint C := by
  obtain ⟨e, g, hx, hy, _⟩ := together_page h
  simpa [bits_thread, mpricePull_d, hx, hy] using page_mem g (thread x y n)

lemma stack (A B : Token S) :
    ∃ D : Token S, ∀ q,
      max (bits A q) (bits B q) ≤ bits D q ∧
      bits D q ≤ max (bits A q) (bits B q) + q.W Finset.univ := by
  obtain ⟨D, h⟩ := Token.exists_stack A B
  refine ⟨D, fun q => ?_⟩
  unfold bits
  have l := Real.log_pos one_lt_two
  rw [max_div_div_right l.le]
  refine ⟨div_le_div_of_nonneg_right (h q).1 l.le, ?_⟩
  refine (div_le_div_of_nonneg_right (h q).2 l.le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ l.ne']

private lemma onePenalty {p : MPrice S} {v : S} {x y} (h : SgTogether C x y) (hv : v ∈ C.wall)
    (hp : p.d v C.root = 1) :
    ∃ K : ℝ, ∀ n : ℕ, ∃ g ∈ mint C, g p ≤ K ∧ ∀ q,
      |(n : ℝ) * (q.d x y - p.d x y * q.d v C.root)| ≤ g q := by
  obtain ⟨e, he, ex, ey, ez⟩ := together_page h
  refine ⟨(mpricePull p e).W Finset.univ + 2, fun n => ?_⟩
  let m := ⌊n * p.d x y⌋₊
  have mh : (m : ℝ) ≤ n * p.d x y :=
    Nat.floor_le (mul_nonneg (by positivity) (mprice_d_nonneg p ..))
  have mh' : n * p.d x y < m + (1 : ℝ) := Nat.lt_floor_add_one _
  obtain ⟨D, hd⟩ := stack (thread x y (2 * n)) (thread v C.root (2 * m))
  replace hd := fun q => hd (mpricePull q e)
  simp only [bits_thread, mpricePull_d, ex, ey, ez _ hv, ez _ (sg_on_wall C), Nat.cast_mul,
    Nat.cast_ofNat] at hd
  have r := together_root C v
  refine ⟨_, (mint C).add_mem ((mint C).sub_mem ((mint C).sub_mem
    (page_mem he D) (together_money h n)) (together_money r m)) (together_money r 1), ?_, ?_⟩
  · have g := (hd p).2
    simp only [Pi.add_apply, Pi.sub_apply, hp, Nat.cast_one, mul_one] at g ⊢
    rw [max_eq_left (by linarith only [mh])] at g
    linarith only [mh', g]
  · intro q
    have r0 := mprice_d_nonneg q v C.root
    obtain ⟨g, g'⟩ := max_le_iff.mp (hd q).1
    simp only [Pi.add_apply, Pi.sub_apply, Nat.cast_one]
    rw [abs_le]
    constructor
    · linear_combination g' + q.d v C.root * mh'.le
    · linear_combination g + r0 + q.d v C.root * mh

lemma penalty {p : MPrice S} {v : S} (hv : v ∈ C.wall) (hp : p.d v C.root = 1) :
    ∃ K : ℝ, ∀ n : ℕ, ∃ g ∈ mint C, g p ≤ K ∧ ∀ q x y, SgTogether C x y →
      |(n : ℝ) * (q.d x y - p.d x y * q.d v C.root)| ≤ g q := by
  let I := {i : S × S // SgTogether C i.1 i.2}
  choose K g hg hp h using fun i : I => onePenalty i.2 hv hp
  refine ⟨∑ i, K i, fun n => ⟨∑ i, g i n, (mint C).sum_mem (fun i _ => hg i n), ?_, ?_⟩⟩
  · rw [Finset.sum_apply]; exact Finset.sum_le_sum (fun i _ => hp i n)
  · intro q x y t
    rw [Finset.sum_apply]
    exact (h ⟨(x, y), t⟩ n q).trans (Finset.single_le_sum
      (fun i _ => (abs_nonneg _).trans (h i n q)) (Finset.mem_univ _))

private lemma doubleCost {a b : S} (p : MPrice S) (n : ℕ) :
    p.price.val (.wire a b (SgBits n ⊕ SgBits n)) (wire _ _) =
      ↑(((n + 1) * p.d a b) * Real.log 2) := by
  rw [pr_val_wire]
  have e : Nat.card (SgBits n ⊕ SgBits n) = 2 ^ (n + 1) := by
    simp [Nat.card_eq_fintype_card, SgBits, pow_succ]; ring
  rw [e, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact congrArg _ (show p.price.d a b * _ = _ by change p.d a b * _ = _; ring)

private lemma compare {a b : S} (n : ℕ) (A B : Token S)
    (h : ∀ q : MPrice S, (n + 1) * q.d a b ≤ bits B q - bits A q) :
    Mod.Comparison (A.lay.prod (Layout.wire a b (SgBits n ⊕ SgBits n)))
      (tmul A.tensor (wire _ _)) B.lay B.tensor := by
  refine comparison_iff.mpr ?_
  intro W r hr
  let q : MPrice S := ⟨W, r, fun f _ _ _ _ _ _ _ _ hc => hr (Mod.Comparison.map hc f)⟩
  change q.price.val _ _ ≤ q.price.val _ _
  rw [q.price.val_tmul, bits_val, bits_val, doubleCost, ← WithBot.coe_add,
    WithBot.coe_le_coe, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [h q]) (Real.log_pos one_lt_two).le

lemma pay {I : Type} [Fintype I] [Nonempty I] {a b : S} {p : MPrice S} {f : I → S}
    {D : ℝ} {N : ℕ} (ha : a ∉ C.right) (hb : b ∉ C.left) (collapse : p.d a b = 0)
    (cover : C.wall ⊆ Set.range f)
    (hit : SgHit p.price f a D N) :
    ∃ n ≥ N, ∀ g ∈ mint C, g p ≤ 2 * n * D → ∃ q : MPrice S, g q < (n + 1) * q.d a b := by
  obtain ⟨m, n, hn, w, whole, price⟩ := hit
  refine ⟨n, hn, ?_⟩
  rintro g ⟨B, A, ⟨⟨G, hG⟩, wB, u⟩, ⟨⟨F, hF⟩, wA, -⟩, eq⟩ bound
  rw [eq] at bound
  by_contra! contra
  simp_rw [eq] at contra
  let := Fintype.ofFinite A.label
  let := Fintype.ofFinite B.label
  have bad := p.preserves id (match_cv (C := toTwistCut C) ha hb f cover
    (compare n A B contra) F G hF hG wA wB u w whole)
  simp only [Layout.map_id] at bad
  rw [pr_val_shared, ← WithBot.coe_add] at price
  have nz : sgCv I w ≠ 0 := fun hz => (bot_le.trans_lt price).ne' (p.price.val_eq_bot.mpr hz)
  rw [fp_val_eq_real _ _ nz, WithBot.coe_lt_coe] at price
  have move :
      p.price.real (SgCvLay f a _ _) (sgCv I w) -
        p.price.real (SgCvLay f b _ _) (sgCv I w) ≤ 0 := by
    refine (le_of_abs_le (pr_move_leg p.price _ (sgCv I w) a b)).trans ?_
    change p.d a b * _ ≤ 0
    rw [collapse, zero_mul]
  have nz' : cv I w ≠ 0 := nz
  simp only [p.price.val_tmul, bits_val, pr_val_shared] at bad
  rw [fp_val_eq_real p.price.toFlexPrice (cvLay f a (SgBits m) (SgBits n)) nz',
      fp_val_eq_real p.price.toFlexPrice (cvLay f b (SgBits m) (SgBits n)) nz'] at bad
  simp only [← WithBot.coe_add, WithBot.coe_le_coe] at bad
  change bits A p * Real.log 2 +
      (p.price.real (SgCvLay f a (SgBits m) (SgBits n)) (sgCv I w) +
        p.price.real (SgCvLay f b (SgBits m) (SgBits n)) (sgCv I w)) ≤ _ at bad
  linarith only [price, bad, move, mul_le_mul_of_nonneg_right bound (Real.log_pos one_lt_two).le]

theorem approx {I : Type} [Fintype I] [Nonempty I] {a b v : S} {p : MPrice S} {f : I → S}
    (ha : a ∉ C.right) (hb : b ∉ C.left)
    (collapse : p.d a b = 0) (cover : C.wall ⊆ Set.range f)
    (hv : v ∈ C.wall) (hp : p.d v C.root = 1)
    (da : p.d a C.root = 1) (db : p.d b C.root = 1)
    {ε : ℝ} (hε : 0 < ε) (hit : ∀ N, SgHit p.price f a (1 - ε / 4) N) :
    ∃ q : MPrice S, (∀ x y, SgTogether C x y → |q.d x y - p.d x y| ≤ ε) ∧
      q.d a C.root + q.d b C.root - q.d a b ≤ ε := by
  obtain ⟨K, payroll⟩ := penalty hv hp
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (K + 3) / ε)
  obtain ⟨n, hn, cross⟩ := pay ha hb collapse cover (hit N)
  have margin : 2 * (K + 3) < n * ε := (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast hn))
  obtain ⟨g, hg, k, pen⟩ := payroll (n + 1)
  let m := ⌊((n + 1) * ε)⌋₊
  have lo : (n + 1) * ε < m + (1 : ℝ) := Nat.lt_floor_add_one _
  have hi : (m : ℝ) ≤ (n + 1) * ε := Nat.floor_le (by positivity)
  have claim := cross _ ((mint C).sub_mem ((mint C).add_mem hg ((mint C).add_mem
    (together_money (together_root C a) (n + 1)) (together_money (together_root C b) (n + 1))))
    (together_money (together_root C v) m))
  simp only [Pi.sub_apply, Pi.add_apply, Nat.cast_add, Nat.cast_one, hp, da, db] at claim
  obtain ⟨r, bad⟩ := claim (by linarith only [margin, hε, lo, k])
  let d := r.d v C.root
  have Npos : (0 : ℝ) < n + 1 := by positivity
  have triangle : r.d a b ≤ r.d a C.root + r.d b C.root := by
    rw [mprice_d_comm r b C.root]; exact mprice_d_triangle r a C.root b
  have gn := (abs_nonneg _).trans (pen r _ _ (together_root C a))
  have gz : g r < (n + 1) * (ε * d) := by
    dsimp [d]
    have d0 : 0 ≤ r.d v C.root := mprice_d_nonneg r v C.root
    have _h := mul_le_mul_of_nonneg_left hi d0
    have _t := mul_le_mul_of_nonneg_left triangle Npos.le
    linarith only [bad, _h, _t]
  have dp := pos_of_mul_pos_right (pos_of_mul_pos_right (gn.trans_lt gz) Npos.le) hε.le
  refine ⟨mpriceScale r d⁻¹ (by positivity), fun x y h => ?_, ?_⟩
  · have g0 := (pen r x y h).trans gz.le
    rw [Nat.cast_add, Nat.cast_one, abs_mul, abs_of_pos Npos, mul_le_mul_iff_right₀ Npos] at g0
    rw [mpriceScale_d, mul_comm, ← div_eq_mul_inv, div_sub' dp.ne', abs_div, abs_of_pos dp,
      div_le_iff₀ dp, mul_comm d]
    exact g0
  · rw [mpriceScale_d, mpriceScale_d, mpriceScale_d, ← mul_add, ← mul_sub, inv_mul_le_iff₀ dp]
    apply (mul_le_mul_iff_right₀ Npos).mp
    dsimp [d]
    linear_combination bad + gn + (r.d v C.root) * hi

private lemma small {S : Type} {C : SgCut S} {d : S → S → ℝ} {a b v : S}
    (h : SgReady C d a b v) (t : Finset S) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MPrice S,
      (∀ x ∈ t, ∀ y ∈ t, SgTogether C x y → |q.d x y - d x y| ≤ ε) ∧
      q.d a C.root + q.d b C.root - q.d a b ≤ ε := by
  let s := ({a, b, v, C.root} : Finset S) ∪ t
  let i : s → S := Subtype.val
  let c : SgCut s := ⟨i ⁻¹' C.left, i ⁻¹' C.right, C.disjoint.preimage _,
    ⟨C.root, by simp [s]⟩, C.left_out, C.right_out⟩
  let a' : s := ⟨a, by simp [s]⟩
  let b' : s := ⟨b, by simp [s]⟩
  let v' : s := ⟨v, by simp [s]⟩
  let f : c.wall → s := Subtype.val
  have : Nonempty s := ⟨a'⟩
  have : Nonempty c.wall := ⟨⟨_, sg_on_wall c⟩⟩
  obtain ⟨p, pd, hit⟩ := h.supply (i ∘ f) (fun x => x.property)
    (show 1 - ε / 4 < 1 by linarith)
  have eq x y : (mpricePull p i).d x y = d (i x) (i y) := by simp [mpricePull_d, pd]
  obtain ⟨q, near, endpt⟩ := approx (C := c) (p := mpricePull p i) (a := a') (b := b') (v := v')
    (f := f) h.left h.right ((eq ..).trans h.collapse) (fun x hx => ⟨⟨x, hx⟩, rfl⟩) h.wall
    ((eq ..).trans h.unit) ((eq ..).trans h.one) ((eq ..).trans h.two)
    hε (fun n => (hit_pull i f a').mpr (hit n))
  obtain ⟨r, hr⟩ := (show Function.Injective i from Subtype.val_injective).hasLeftInverse
  have qr x y : (mpricePull q r).d (i x) (i y) = q.d x y := by rw [mpricePull_d, hr, hr]
  simp_rw [eq, ← qr] at near
  rw [← qr, ← qr b', ← qr a' b'] at endpt
  exact ⟨_, fun x hx y hy => near ⟨x, Finset.mem_union_right _ hx⟩
    ⟨y, Finset.mem_union_right _ hy⟩, endpt⟩

theorem ready_clone {S : Type} {C : SgCut S} {d : S → S → ℝ} {a b v : S}
    (h : SgReady C d a b v) : ∃ p : MPrice S,
    (∀ x y, SgTogether C x y → p.d x y = d x y) ∧ p.d a b = 2 := by
  let B := Finset S × ℕ
  let u : Ultrafilter B := Ultrafilter.of atTop
  have nlim : Tendsto (fun z : B => z.2) u atTop :=
    tendsto_atTop.2 (fun n => Ultrafilter.of_le atTop
      (eventually_atTop.mpr ⟨(∅, n), fun _ h => h.2⟩))
  let fee (z : B) := 1 / (z.2 + (1 : ℝ))
  have lim : Tendsto fee u (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp nlim
  choose q near endpt using fun z : B => small h z.1 (show 0 < fee z by unfold fee; positivity)
  have reach x y (ht : SgTogether C x y) :
      Tendsto (fun z => (q z).d x y) u (𝓝 (d x y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
    exact Ultrafilter.of_le atTop (eventually_atTop.mpr ⟨({x, y}, 0), fun z hz => by
      rw [Real.dist_eq]
      exact near z x (hz.1 (by simp)) y (hz.1 (by simp)) ht⟩)
  have bd x y : ∃ K, ∀ᶠ z in u, (q z).d x y ≤ K := by
    have tend := (reach _ _ (together_root C x)).add (reach _ _ (together_root C y))
    refine ⟨_, (tend.eventually (ge_mem_nhds (lt_add_one _))).mono (fun z hz => le_trans ?_ hz)⟩
    rw [mprice_d_comm _ y]
    exact mprice_d_triangle ..
  obtain ⟨p, hp⟩ := mprice_compact u q bd
  have same x y ht := tendsto_nhds_unique (hp x y) (reach x y ht)
  refine ⟨p, same, ?_⟩
  have g := le_of_tendsto_of_tendsto' (((hp ..).add (hp ..)).sub (hp ..)) lim endpt
  have t := mprice_d_triangle p a C.root b
  rw [mprice_d_comm p C.root b] at t
  linarith only [t, g, same _ _ (together_root C a), same _ _ (together_root C b), h.one, h.two]

end Conjectures.Bsd.SgCloneCompactV1.Clone
