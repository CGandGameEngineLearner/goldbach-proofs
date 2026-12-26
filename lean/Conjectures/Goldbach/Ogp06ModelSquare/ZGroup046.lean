import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup045

-- TopRatio
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

lemma top_raise (a b : ℝ) (N : ℕ) : (top a N)^(pw b N) = top (a+b) N := by
  rw [top,top,← Real.exp_mul,pw_add]

lemma top_ratio (ha : a < b) (hb : 0 < b) (k : ℕ) :
    vanish (fun N => top a N ^ k / top b N) := by
  intro c d _
  filter_upwards [((grow_ll.left (le_max_left 0 (-d))).add
    ((pw_grow a).left (Nat.cast_nonneg k))).le (max_lt hb ha),grow_ll.nn]
    with N hn hh
  have ht := top_pos a N
  have hu := top_pos b N
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hu,← Real.log_le_log_iff (by positivity) (mul_pos (pw_pos _ _) hu),
    Real.log_pow,log_top,Real.log_mul (pw_pos _ _).ne' hu.ne',log_pw,log_top]
  linarith [mul_le_mul_of_nonneg_right (le_max_right 0 (-d)) hh]

lemma top_over (ha : a < 1) (k : ℕ) : vanish (fun N => top a N ^ k / N) := by
  intro c
  exact (top_ratio ha zero_lt_one k c).congr ((tlog.eventually_gt_atTop 0).mono
    fun _ h => by rw [top_eq h])

lemma rankin_ratio (ha : a < b) :
    vanish (fun N => (top a N / top b N)^(pw (-a) N)) := by
  have hu : 0 < b + -a := by linarith
  intro c
  refine ((inv_top hu c).left (Real.exp_pos 1).le).congr (Eventually.of_forall fun N => ?_)
  rw [Real.div_rpow (top_pos _ _).le (top_pos _ _).le,top_raise,top_raise,add_neg_cancel,
    show top 0 N = Real.exp 1 by rw [top,pw_zero],mul_one_div]

lemma prime_pow_max (ha : p ≤ bottom a N) :
    (p:ℝ)^(pw (-a) N) ≤ 3 := by
  have hx : (p:ℝ) ≤ top a N := (Nat.cast_le.mpr ha).trans (Nat.floor_le (top_pos _ _).le)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg p) hx (pw_pos _ _).le).trans ?_
  rw [top_raise,add_neg_cancel,top,pw_zero]
  linarith [Real.exp_one_lt_d9]
end Scale

end DM
end

-- SafePrimes
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound (invs)

def safe (x y : ℝ) (H m : ℕ) := belt x y H \ Mark.hits (belt x y H) m

lemma safe_sub (x y : ℝ) (H m : ℕ) : safe x y H m ⊆ belt x y H :=
  sdiff_subset

lemma safe_primes (x y : ℝ) (H m : ℕ) : primes (safe x y H m) :=
  fun _ hp => (mem_belt.mp (safe_sub x y H m hp)).2

lemma mem_safe : p ∈ safe x y H m ↔ p ∈ belt x y H ∧ ¬p ∣ m := by
  simp only [safe,Mark.hits,Finset.mem_sdiff,mem_filter]
  tauto

lemma invs_mono {P Q : Finset ℕ} (hp : P ⊆ Q) : invs P ≤ invs Q :=
  sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => by positivity)

lemma invs_hits (hn : 0 < n) (hp : primes P) (hl : ∀ p ∈ P, x ≤ p) (hx : 0 < x) :
    invs (Mark.hits P n) ≤ 2*Real.log n/x := by
  refine (sum_le_card_nsmul _ _ (1/x) (fun p h =>
    one_div_le_one_div_of_le hx (hl p (mem_filter.mp h).1))).trans ?_
  rw [nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (Mark.card hn hp) hx.le

lemma safe_mass (hx : 0 < x) (y : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ H →
      invs (belt x y H)-1 ≤ invs (safe x y H m) := by
  filter_upwards [(grow_log.left (by norm_num : (0:ℝ) ≤ 2)).tall hx] with H hh m hm ht
  rw [safe,invs,invs,sum_sdiff_eq_sub (show Mark.hits (belt x y H) m ⊆ belt x y H from filter_subset _ _)]
  apply sub_le_sub_left
  refine (invs_hits (P:=belt x y H) hm (fun _ h => (mem_belt.mp h).2)
    (fun _ h => ((Nat.floor_lt (top_pos x H).le).mp (mem_belt.mp h).1.1).le) (top_pos x H)).trans ?_
  rw [div_le_one (top_pos x H)]
  exact (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr ht)) (by norm_num)).trans hh.le

lemma safe_cond (hx : 0 < x) (y : ℝ) (l : ℤ) (hl : l ≠ 0) :
    ∀ᶠ H : ℕ in atTop, ∀ m : ℕ, ∀ p ∈ safe x y H m, ¬ p ∣ l.natAbs ∧ m.Coprime p ∧
      (p:ℝ) ≤ Scale.top y H ∧ (p:ℝ)^(Scale.pw (-y) H) ≤ 3 := by
  filter_upwards [(bottom_big hx).eventually_ge_atTop l.natAbs] with H hh m p hp
  obtain ⟨hp,hpm⟩ := mem_safe.mp hp
  obtain ⟨⟨h1,h2⟩,hpr⟩ := mem_belt.mp hp
  exact ⟨Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hl) (hh.trans_lt h1),
    (hpr.coprime_iff_not_dvd.mpr hpm).symm,
    (Nat.cast_le.mpr h2).trans (Nat.floor_le (top_pos _ _).le),prime_pow_max h2⟩
end Twin

end DM
end

-- ScreenSize
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound (invs)

def fraction (x y u : ℝ) (H : ℕ) :=
  Real.exp ((-2)*(invs (belt x y H) - 1)) +
  (Scale.top u H ^ 3 / H + (Scale.top y H / Scale.top u H)^(Scale.pw (-y) H)) *
    Real.exp (6*invs (belt x y H))

lemma fraction_grow (hx : 0 < x) (hy : x ≤ y) (hu : y < u) (hu' : u < 1) :
    grow (-2*(y-x)) (fraction x y u) := by
  have hm := belt_invs hx hy
  have he := ((hm.sub (line.const 1)).mul (-2)).exp
  rw [sub_zero] at he
  exact he.pair (((top_over hu' 3).add (rankin_ratio hu)).mul (hm.mul 6).exp _)

lemma scaled_cost (hm : 0 < m) (hh : 0 < H) (ht : 0 ≤ T) (hz : 0 ≤ Z)
    (hm' : (m:ℝ) ≤ T^2) (hr : S ⊆ P) (σ : ℝ) :
    err (H/m) T Z σ S ≤ (T^3 / H + (Z/T)^σ) * Real.exp (6*invs P) * ((H:ℝ)/m) := by
  rw [err,mul_right_comm _ (Real.exp _),add_mul _ _ ((H:ℝ)/m)]
  apply mul_le_mul _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (invs_mono hr)
    (by norm_num))) (Real.exp_pos _).le (by positivity)
  rw [mul_comm ((H:ℝ)/m)]
  refine add_le_add_left ?_ _
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
  have hs := mul_le_mul_of_nonneg_left hm' (mul_nonneg ht (Nat.cast_nonneg H))
  linarith

lemma safe_bound (hx : 0 < x) (hl : l ≠ 0) (y u : ℝ) (hu : u < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Scale.top u H ^ 2 → ∀ r : ℕ,
      ((sift H m r l (safe x y H m)).card:ℝ) ≤ fraction x y u H * ((H:ℝ)/m) := by
  filter_upwards [safe_mass hx y,safe_cond hx y l hl,eventually_gt_atTop 0,
    (top_over hu 2 (-1)).le (by norm_num : (-1:ℝ) < 0)] with H hs hp hH hv m hm ht r
  rw [pw_zero,div_le_one (Nat.cast_pos.mpr hH)] at hv
  have hh := hs m hm (Nat.cast_le.mp (ht.trans hv))
  have he := (abs_le.mp (sift_err (top_pos _ _).le (pw_pos _ _).le (safe_primes x y H m)
    hm (top_one u H).le (hp m) H r)).2
  refine (sub_le_iff_le_add.mp he).trans ?_
  rw [add_comm,fraction,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (scaled_cost hm hH (top_pos _ _).le (top_pos _ _).le ht (safe_sub x y H m) _)
  exact (rate_hi (safe_primes x y H m)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (by norm_num)))
end Twin

end DM
end

-- Cells
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

def scope (H : ℕ) (l : ℤ) (S : Finset ℕ) :=
  S ⊆ Ioc 0 H ∧ (∀ n ∈ S, 0 < (n:ℤ)+l) ∧ ∀ n ∈ S, move l n ≤ H

lemma scope.sub (h : scope H l S) (hs : Q ⊆ S) : scope H l Q :=
  ⟨hs.trans h.1,fun n hn => h.2.1 n (hs hn),fun n hn => h.2.2 n (hs hn)⟩

lemma scope.left (h : scope H l S) (hn : n ∈ S) : 0 < n :=
  (mem_Ioc.mp (h.1 hn)).1

lemma scope.right (h : scope H l S) (hn : n ∈ S) : 0 < move l n := by
  have := h.2.1 n hn;unfold move;omega

lemma scope_of (h : ShiftBox H X l) : scope H l (OGP.Shift.indices l X) :=
  ⟨fun _ hn => mem_Ioc.mpr ⟨(h.first hn).1,(h.first hn).2.2⟩,
   fun _ hn => (mem_filter.mp hn).2,fun _ hn => (h.second hn).2⟩

lemma part_prime (hp : primes P) (hn : 0 < n) (he : p ∈ P) (hd : p ∣ n) : p ∣ part P n := by
  have h : p ∈ Mark.hits P (part P n) := by
    rw [← Mark.hits_part hp hn]
    exact mem_filter.mpr ⟨he,hd⟩
  exact (mem_filter.mp h).2

def zone (y : ℝ) (H : ℕ) := small (Scale.bottom y H)
lemma zone_p (y : ℝ) (H : ℕ) : primes (zone y H) := small_primes _
lemma belt_zone (x y : ℝ) (H : ℕ) : belt x y H ⊆ zone y H := by
  intro p hp
  obtain ⟨⟨_,h1⟩,h2⟩ := mem_belt.mp hp
  exact mem_small.mpr ⟨h2,h1⟩

lemma cell_regular (hs : scope H l S) (x y : ℝ)
    (hn : n ∈ cell (zone y H) l S a b) :
    a ∣ n ∧ (b:ℤ) ∣ (n:ℤ)+l ∧ bothClear (safe x y H (Nat.lcm a b)) l n := by
  obtain ⟨hnS,ha,hb⟩ := mem_filter.mp hn
  have hv := hs.2.1 n hnS
  subst a b
  refine ⟨part_dvd (zone_p _ _) _,shifted_dvd hv (part_dvd (zone_p _ _) _),?_⟩
  intro p hp
  obtain ⟨h1,h2⟩ := mem_safe.mp hp
  have he := belt_zone _ _ _ h1
  refine ⟨fun hu => h2 ((part_prime (zone_p _ _) (hs.left hnS) he hu).trans
    (Nat.dvd_lcm_left _ _)),?_⟩
  intro hu
  have hd : p ∣ move l n := Int.natCast_dvd_natCast.mp (by
    rwa [move,Int.toNat_of_nonneg hv.le])
  exact h2 ((part_prime (zone_p _ _) (hs.right hnS) he hd).trans (Nat.dvd_lcm_right _ _))

lemma select_cell (hs : scope H l S) (x y : ℝ)
    (he : (cell (zone y H) l S a b).Nonempty) :
    ∃ r ∈ cell (zone y H) l S a b, cell (zone y H) l S a b ⊆
      sift H (Nat.lcm a b) r l (safe x y H (Nat.lcm a b)) := by
  obtain ⟨r,hr⟩ := he
  obtain ⟨hx,hy,_⟩ := cell_regular hs x y hr
  refine ⟨r,hr,fun n hn => ?_⟩
  obtain ⟨ha,hb,hc⟩ := cell_regular hs x y hn
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs.1 (mem_filter.mp hn).1,
    class_both ha hb hx hy⟩,hc⟩
end Twin

end DM
end

-- CellWeight
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

lemma lcm_ceiling (ha : a ∈ sm (Scale.bottom u H) P) (hb : b ∈ sm (Scale.bottom u H) P) :
    (Nat.lcm a b:ℝ) ≤ Scale.top u H ^ 2 := by
  have hm := Nat.le_of_dvd (Nat.mul_pos (sm_pos ha) (sm_pos hb))
    (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
  refine (Nat.cast_le.mpr hm).trans ?_
  rw [Nat.cast_mul,pow_two]
  exact mul_le_mul ((Nat.cast_le.mpr (sm_le ha)).trans (Nat.floor_le (top_pos _ _).le))
    ((Nat.cast_le.mpr (sm_le hb)).trans (Nat.floor_le (top_pos _ _).le))
    (Nat.cast_nonneg _) (top_pos _ _).le

def boxes (y u : ℝ) (H : ℕ) := sm (Scale.bottom u H) (zone y H)

lemma cell_est (hy : 0 < y) (hu : y < u) (hu' : u < 1) (hl : l ≠ 0) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ S, scope H l S → ∀ a ∈ boxes y u H, ∀ b ∈ boxes y u H,
      ((cell (zone y H) l S a b).card:ℝ) ≤
        H*Scale.pw (-2*y+δ) H / ((a:ℝ)*b) := by
  let x := min y (δ/4)
  have hx : 0 < x := lt_min hy (by positivity)
  have he : -2*(y-x) < -2*y+δ := by have : x ≤ δ/4 := min_le_right _ _;linarith
  have hf := fraction_grow hx (min_le_left _ _) hu hu'
  filter_upwards [safe_bound hx hl y u hu',hf.nn,(hf.right (Nat.cast_nonneg l.natAbs)).le he]
    with H hh hp hk S hs a ha b hb
  have ha' := sm_pos ha
  have hb' := sm_pos hb
  rcases (cell (zone y H) l S a b).eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le) (by positivity)
  obtain ⟨r,hr,ht⟩ := select_cell hs x y h
  have hm := Nat.lcm_pos ha' hb'
  obtain ⟨h1,h2,_⟩ := cell_regular hs x y hr
  have he := lcm_lower hl h1 h2
  refine (Nat.cast_le.mpr (card_le_card ht)).trans
    ((hh _ hm (lcm_ceiling ha hb) r).trans ?_)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ fraction x y u H * H * (l.natAbs * (Nat.lcm a b:ℝ)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = H*(fraction x y u H * l.natAbs)*(Nat.lcm a b:ℝ) := by ring
    _ ≤ _ := by gcongr

def short (y u : ℝ) (H n : ℕ) := part (zone y H) n ≤ Scale.bottom u H

lemma short_mem (hn : short y u H n) :
    part (zone y H) n ∈ boxes y u H :=
  mem_filter.mpr ⟨mem_Ioc.mpr ⟨part_pos (zone_p _ _) n,hn⟩,part_smooth (zone_p _ _) n⟩

theorem cell_weight (hy : 0 < y) (hu : y < u) (hu' : u < 1) (hl : l ≠ 0) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ S, scope H l S →
      (∀ n ∈ S, short y u H n ∧ short y u H (move l n)) →
      ∀ W V : ℕ → ℝ, (∀ n, 0 ≤ W n) → (∀ n, 0 ≤ V n) →
      ∑ n ∈ S, W (part (zone y H) n) * V (part (zone y H) (move l n)) ≤
        H*Scale.pw (-2*y+δ) H * (Sound.pop (boxes y u H) W * Sound.pop (boxes y u H) V) := by
  filter_upwards [cell_est hy hu hu' hl hd] with H ht S hs hh W V hw hv
  rw [grouped (part (zone y H)) (fun n => part (zone y H) (move l n))
    (fun n h => short_mem (hh n h).1) (fun n h => short_mem (hh n h).2)
    (fun a b => W a * V b),Sound.pop,Sound.pop,sum_mul,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun b hb => ?_
  exact (mul_le_mul_of_nonneg_right (ht _ hs a ha b hb) (mul_nonneg (hw a) (hv b))).trans_eq
    (by rw [div_mul_div_comm,div_mul_eq_mul_div,mul_div_assoc])
end Twin

end DM
end
