import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup001

-- Progression
noncomputable section
namespace DM.Grid
open MeasureTheory

abbrev Pair (n : ℕ) := ZMod n × ZMod n
variable {n d : ℕ} [NeZero n] {R B H : ℝ} {K : Pt → ℂ}

def repr (q : Pair n) : Rem n :=
  (⟨q.1.val,q.1.val_lt⟩,⟨q.2.val,q.2.val_lt⟩)

lemma shift_bd (q : Rem n) : |(shift q).1| ≤ 1 ∧ |(shift q).2| ≤ 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [shift,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le),
    div_le_iff₀ hn,one_mul]
  exact ⟨by exact_mod_cast q.1.isLt.le,by exact_mod_cast q.2.isLt.le⟩

lemma repr_spec (q : Pair n) : red n (val (repr q)) = q := by
  simp [red,val,repr]

lemma repr_eq (q : Rem n) : repr (red n (val q)) = q := by
  simp [repr,red,val,ZMod.val_natCast_of_lt q.1.isLt,ZMod.val_natCast_of_lt q.2.isLt]

def tile (q : Pair n) (p : Ix) := join n (repr q,p)

lemma tile_red (q : Pair n) (p : Ix) : red n (tile q p) = q :=
  (red_join n (repr q) p).trans (repr_spec q)

lemma recover (q : Pair n) (p : Ix) (hp : red n p = q) : ∃ v, tile q v = p := by
  obtain ⟨⟨r,v⟩,rfl⟩ := (join n).surjective p
  rw [red_join] at hp
  subst q
  exact ⟨v,by rw [tile,repr_eq]⟩

lemma times_unit {q : Pair n} (hq : IsCoprime q.1 q.2) {p : Ix}
    (hp : red n (dilate d p) = q) : IsUnit (d:ZMod n) := by
  obtain ⟨a,b,e⟩ := hq
  rw [← hp] at e
  simp only [red,dilate,Int.cast_mul,Int.cast_natCast] at e
  refine isUnit_iff_exists_inv.mpr ⟨a*p.1+b*p.2,?_⟩
  linear_combination e

omit [NeZero n] in
lemma times_repr (hd : IsUnit (d:ZMod n)) (q : Pair n) :
    ∃ u : Pair n, ∀ p, red n (dilate d p) = q ↔ red n p = u := by
  obtain ⟨t,ht⟩ := hd.exists_right_inv
  have aux (a b : ZMod n) : (d:ZMod n)*a=b ↔ a=t*b := by
    rw [← hd.mul_right_inj (b := a) (c := t*b), ← mul_assoc,ht,one_mul]
  exact ⟨(t*q.1,t*q.2),fun p => by
    simp only [red,dilate,Prod.ext_iff,Int.cast_mul,Int.cast_natCast,aux]⟩

lemma count_class (K : Pt → ℂ) (q : Pair n) (R : ℝ) :
    count K R (fun p => red n p = q) =
      (((n:ℝ)^2)⁻¹) • riemann K (R/n) (shift (repr q)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e : ((n:ℝ)^2)⁻¹ * ((R/n)^2)⁻¹ = (R^2)⁻¹ := by
    rw [div_pow,inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul]
  rw [count,riemann,← tsum_const_smul'']
  apply tsum_eq_tsum_of_ne_zero_bij (fun v => tile q v.val)
  · exact fun u v huv => Subtype.ext (congrArg Prod.snd ((join n).injective huv))
  · intro p hp
    by_cases h : red n p = q
    · obtain ⟨v,rfl⟩ := recover q p h
      rw [Function.mem_support,ite_eq_left h] at hp
      refine ⟨⟨v,?_⟩,rfl⟩
      unfold tile at hp
      rw [point_join] at hp
      rw [Function.mem_support,smul_smul,e]
      exact hp
    exact (hp (ite_eq_right h)).elim
  · rintro ⟨v,_⟩
    rw [tile_red,ite_eq_left rfl,tile,point_join,smul_smul,e]

end DM.Grid
end

-- Primitive
noncomputable section
namespace DM.Grid
open Finset MeasureTheory
open scoped Classical

variable {n d : ℕ} [NeZero n] {R S B H : ℝ} {K J : Pt → ℂ} {q u : Pair n}

def unitRows (K : Pt → ℂ) (R : ℝ) (q : Pair n) :=
  count K R (fun p => red n p = q ∧ factor p = 1)

def level (K : Pt → ℂ) (R : ℝ) (q : Pair n) (d : ℕ) :=
  count K (R/d) (fun p => red n (dilate d p) = q)

def term (K : Pt → ℂ) (R : ℝ) (q : Pair n) (d : ℕ) :=
  mob d * ((((d:ℝ)^2)⁻¹) • level K R q d)

omit [NeZero n] in
theorem primitive (hk : Test B K) (hr : 0 < R) (q : Pair n) :
    unitRows K R q = ∑' d, term K R q d := by
  let g (p : Ix) := if red n p = q then ((R^2)⁻¹:ℝ) • K (point R p) else 0
  have hz : g 0 = 0 := by simp [g,zero_factor hk.zero]
  have hf : (Function.support g).Finite := by
    refine (hk.finite hr).subset fun p hp hn => hp ?_
    change K (point R p) = 0 at hn
    simp [g,hn]
  refine Eq.trans ?_ ((rearrange g hf).trans ?_)
  · apply tsum_congr
    intro p
    simp only [g]
    split_ifs <;> simp_all only [and_self,not_true_eq_false,mul_zero,mul_one,
      and_false,false_and]
  refine tsum_congr fun d => ?_
  by_cases hd : d = 0
  · subst d
    simp [term,mob]
  have dh : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  rw [multiples hd g hz,term,level,count,← tsum_const_smul'']
  congr 1
  apply tsum_congr
  intro p
  have e : point R (dilate d p) = point (R/d) p := by
    simp only [point,dilate,Int.cast_mul,Int.cast_natCast,Prod.mk.injEq]
    constructor <;> field_simp
  simp only [g,e]
  split
  · rw [smul_smul]
    congr 1
    field_simp
  · rw [smul_zero]

lemma norm_mob (d : ℕ) : ‖mob d‖ ≤ 1 := by
  rw [mob,Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

omit [NeZero n] in
lemma term_bound (hk : Test B K) (hr : 0 < R) (q : Pair n) (d : ℕ) :
    ‖term K R q d‖ ≤ 9*B^3 * ((d:ℝ)^2)⁻¹ := by
  by_cases hd : d = 0
  · simp [hd,term]
  have hpos : 0 < (d:ℝ) := by positivity
  rw [term,norm_mul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((d:ℝ)^2)⁻¹),
    mul_comm (9*B^3)]
  exact (mul_le_of_le_one_left (by positivity) (norm_mob _)).trans
    (mul_le_mul_of_nonneg_left (hk.total (div_pos hr hpos) _) (by positivity))

lemma cls_large (hk : Test B K) (hH : 1 ≤ H) (hr : n * H ≤ R) (q : Pair n) :
    ‖count K R (fun p => red n p = q) - ((n:ℝ)^2)⁻¹ • (∫ x, K x)‖ ≤ 72 * B^3 / H := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he := (le_div_iff₀' (by linarith : (0:ℝ) < n)).mpr hr
  rw [count_class,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((n:ℝ)^2)⁻¹)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hn))).trans
    ((hk.approx (shift_bd _) (hH.trans he)).trans
      (div_le_div_of_nonneg_left (by have := hk.one; positivity) (by linarith) he))

lemma level_large (hk : Test B K) (hj : Test B J) (hq : IsCoprime q.1 q.2)
    (hu : IsCoprime u.1 u.2) (hH : 1 ≤ H) (hr : n * H^2 ≤ R) (hs : n * H^2 ≤ S)
    (hd : 0 < d) (hD : (d:ℝ) ≤ H) (e : (∫ x, K x) = ∫ x, J x) :
    ‖level K R q d - level J S u d‖ ≤ 144*B^3 / H := by
  have hpos : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  by_cases h : IsUnit (d:ZMod n)
  · obtain ⟨x,hx⟩ := times_repr h q
    obtain ⟨y,hy⟩ := times_repr h u
    unfold level count
    simp_rw [hx,hy]
    have hm : n*H*(d:ℝ) ≤ (n:ℝ)*H^2 := by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left hD (by positivity)
    have ha := cls_large hk hH ((le_div_iff₀ hpos).mpr (hm.trans hr)) x
    have hb := cls_large hj hH ((le_div_iff₀ hpos).mpr (hm.trans hs)) y
    rw [e] at ha
    refine (norm_sub_le_norm_sub_add_norm_sub _ (((n:ℝ)^2)⁻¹ • (∫ z, J z)) _).trans ?_
    rw [norm_sub_rev (((n:ℝ)^2)⁻¹ • (∫ z, J z))]
    exact (add_le_add ha hb).trans_eq (by ring)
  have a (p : Ix) : ¬red n (dilate d p) = q := fun hp => h (times_unit hq hp)
  have b (p : Ix) : ¬red n (dilate d p) = u := fun hp => h (times_unit hu hp)
  simp only [level,count,ite_eq_right (a _),ite_eq_right (b _),tsum_zero,sub_self,norm_zero]
  have := hk.one
  positivity

end DM.Grid
end

-- Compare
noncomputable section
namespace DM.Grid
open Finset MeasureTheory

lemma inv_sum (A : Finset ℕ) (Y : ℝ) (h : 0 ≤ Y) (ha : ∀ d ∈ A, Y < (d:ℝ)) :
    ∑ d ∈ A, ((d:ℝ)^2)⁻¹ ≤ 2 / ((⌊Y⌋₊:ℝ)+1) := by
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (sum_Ioo_inv_sq_le ⌊Y⌋₊ (A.sup id + 1))
    intro d hd
    exact mem_Ioo.mpr ⟨Nat.floor_lt h |>.mpr (ha _ hd),Nat.lt_succ_of_le (le_sup (f := id) hd)⟩

lemma combine (F : ℕ → ℂ) {B H : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hbig : ∀ d : ℕ, ‖F d‖ ≤ 18 * B^3 * ((d:ℝ)^2)⁻¹)
    (hsmall : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ H → ‖F d‖ ≤ 144*B^3/H * ((d:ℝ)^2)⁻¹) :
    ‖∑' d, F d‖ ≤ 324 * B^3 / H := by
  have hs : Summable (fun d => ‖F d‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbig
      ((Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).mul_left _)
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le fun A => ?_)
  rw [← sum_filter_add_sum_filter_not A (fun d : ℕ => (d:ℝ) ≤ H)]
  have h0 : ‖F 0‖ = 0 := le_antisymm (by simpa using hbig 0) (norm_nonneg _)
  have main (D : Finset ℕ) (hd : ∀ d ∈ D, (d:ℝ) ≤ H) :
      ∑ d ∈ D, ‖F d‖ ≤ 144*B^3/H * 2 := by
    have he : (∑ d ∈ D.erase 0, ‖F d‖) = ∑ d ∈ D, ‖F d‖ := by
      refine sum_subset (erase_subset 0 D) fun d hmem hnon => ?_
      rwa [not_not.mp (fun h => hnon (mem_erase.mpr ⟨h,hmem⟩))]
    rw [← he]
    refine le_trans (sum_le_sum fun d hd' =>
      hsmall d (Nat.pos_of_ne_zero (mem_erase.mp hd').1) (hd d (mem_of_mem_erase hd'))) ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using inv_sum (D.erase 0) 0 le_rfl
      (fun d hd' => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mem_erase.mp hd').1))
  have tail (D : Finset ℕ) (hd : ∀ d ∈ D, H < (d:ℝ)) :
      ∑ d ∈ D, ‖F d‖ ≤ 18*B^3 * (2/H) := by
    refine le_trans (sum_le_sum fun d _ => hbig d) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((inv_sum D H (by linarith) hd).trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.lt_floor_add_one H).le)) (by positivity)
  exact (add_le_add (main _ (fun _ h => (mem_filter.mp h).2))
    (tail _ (fun _ h => not_le.mp (mem_filter.mp h).2))).trans_eq (by ring)

variable {n : ℕ} [NeZero n] {R S B H : ℝ} {K J : Pt → ℂ} {q u : Pair n}

theorem compare (hk : Test B K) (hj : Test B J) (hq : IsCoprime q.1 q.2)
    (hu : IsCoprime u.1 u.2) (hH : 1 ≤ H) (hr : n * H^2 ≤ R) (hs : n * H^2 ≤ S)
    (e : (∫ x, K x) = ∫ x, J x) :
    ‖unitRows K R q - unitRows J S u‖ ≤ 324 * B^3 / H := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hr' : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hs' : 0 < S := lt_of_lt_of_le (by positivity) hs
  have summ (A : Pt → ℂ) (a : Test B A) (T : ℝ) (ht : 0 < T) (v : Pair n) :
      Summable (term A T v) :=
    Summable.of_norm_bounded ((Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).mul_left _)
      (term_bound a ht v)
  rw [primitive hk hr',primitive hj hs',← (summ K hk R hr' q).tsum_sub (summ J hj S hs' u)]
  refine combine _ hk.one hH (fun d => ?_) (fun d hd hD => ?_)
  · exact (norm_sub_le ..).trans ((add_le_add (term_bound hk hr' q d)
      (term_bound hj hs' u d)).trans_eq (by ring))
  rw [term,term,← mul_sub,← smul_sub,norm_mul,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((d:ℝ)^2)⁻¹), mul_comm (144*B^3/H)]
  exact (mul_le_of_le_one_left (by positivity) (norm_mob d)).trans
    (mul_le_mul_of_nonneg_left (level_large hk hj hq hu hH hr hs hd hD e) (by positivity))

end DM.Grid
end
