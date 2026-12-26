import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z01Events
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Uniform
import Mathlib

section PartSource
noncomputable section
namespace Shape
open Finset Quarter Complex
open scoped Classical
variable {K k r n : ℕ}

def mean (K k : ℕ) (e : BlkIdx K) := qBlk K k e * sgnBlk K e
abbrev ps (K : ℕ) := support (mBlk K)
abbrev pw (K k : ℕ) := power (mBlk K) (mean K k)
def rem (K k r : ℕ) (z : ℝ) := remainder (ps K r) id (pw K k r) z

lemma ps_bounds (hi : n ∈ ps K r) :
    ((K^2:ℕ):ℝ)^r ≤ (n:ℝ) ∧ (n:ℝ) ≤ (9*((K^2:ℕ):ℝ))^r := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  rw [num,Nat.cast_prod]
  constructor
  · simpa using prod_le_prod₀ (s:=univ) (fun _ _ => Nat.cast_nonneg (α:=ℝ) (K^2))
      (fun i _ => (show ((K^2:ℕ):ℝ) ≤ (mBlk K (a i):ℝ) by exact_mod_cast (m_range (a i)).1))
  · simpa using prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (mBlk K (a i)))
      (fun i _ => (show (mBlk K (a i):ℝ) ≤ 9*((K^2:ℕ):ℝ) by exact_mod_cast (m_range (a i)).2))

lemma mpos (hK : minK ≤ (K:ℝ)) (e : BlkIdx K) : 0 < mBlk K e := by
  exact (lt_of_lt_of_le (by decide) (N_ge hK)).trans_le (m_range e).1

lemma mean_abs (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k) (e : BlkIdx K) :
    |mean K k e| = qBlk K k e := by
  rw [mean,abs_mul,abs_of_nonneg (hq.hq01 e).1,(blk_basic_bounds hK).2.1 e,mul_one]

lemma pw_mass (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k) (r : ℕ) :
    ∑ n ∈ ps K r, |pw K k r n| ≤ (3*(MBlk K k:ℝ))^r := by
  refine (power_mass ..).trans ?_
  simp_rw [mean_abs hK hq]
  exact pow_le_pow_left₀ (sum_nonneg fun e _ => (hq.hq01 e).1) hq.hsum_all r

def qmax (K k : ℕ) : ℝ := 8*((k+1:ℕ):ℝ)/K
lemma qmax_pos (hK : minK ≤ (K:ℝ)) (k : ℕ) : 0 < qmax K k := by
  have := (aBox_bounds hK).hK_pos
  unfold qmax; positivity

lemma pw_bound (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k) (r n : ℕ) :
    |pw K k r n| ≤ qmax K k ^ r := by
  refine power_bound (qmax_pos hK k).le
    (fun e => (mean_abs hK hq e).le.trans (hq.hpt e)) (mpos hK) ?_ r n
  intro l a e he
  have hh := ((mark_dvd hK e e).mpr rfl).trans he
  rw [num,(mark_prime e).prime.dvd_finsetProd_iff] at hh
  obtain ⟨i,_,hi⟩ := hh
  exact ⟨i,((mark_dvd hK e _).mp hi).symm⟩

lemma pw_one (K k : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ ps K 1, pw K k 1 n * g n) = ∑ e, mean K k e * g (mBlk K e) := by
  rw [power_real,←Equiv.sum_comp (Equiv.funUnique (Fin 1) (BlkIdx K)).symm]
  simp [num,row]

lemma pw_mellin (hK : minK ≤ (K:ℝ)) (k r : ℕ) (s : ℂ) :
    (∑ n ∈ ps K r, (pw K k r n:ℂ) * (n:ℂ)^(-s)) =
      (E1Sum K k s)^r / r.factorial := by
  rw [power_complex _ _ _ (fun n => (n:ℂ)^(-s))]
  have hh : (E1Sum K k s)^r = ∏ _ : Fin r, E1Sum K k s := by simp
  rw [hh,E1Sum,Fintype.prod_sum,sum_div]
  refine sum_congr rfl fun a _ => ?_
  have h (i) : (0:ℝ) < mBlk K (a i) := by exact_mod_cast mpos hK (a i)
  have hn : (0:ℝ) < num (mBlk K) a := by
    rw [num,Nat.cast_prod]; exact prod_pos fun i _ => h i
  rw [row,ofReal_div,ofReal_prod,ofReal_natCast,div_mul_eq_mul_div,prod_mul_distrib]
  congr 2
  rw [←ofReal_natCast,Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn.ne'),
      ←ofReal_log hn.le,num,Nat.cast_prod,Real.log_prod (fun i _ => (h i).ne'),
      ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [←ofReal_natCast, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (h i).ne'),←ofReal_log (h i).le]

lemma pw_spec (hK : minK ≤ (K:ℝ)) (k r : ℕ) (w : ℝ) :
    spec (ps K r) (xi id) (pw K k r) w =
      (E1Sum K k (-((w:ℂ)*I)))^r / r.factorial := by
  rw [←pw_mellin hK]
  refine sum_congr rfl fun n hn => ?_
  have hp : (0:ℝ) < n := lt_of_lt_of_le (pow_pos (aBox_bounds hK).hN_pos _) (ps_bounds hn).1
  rw [neg_neg,←ofReal_natCast,Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),←ofReal_log hp.le]
  unfold osc xi
  congr 2; push_cast; simp only [id_eq];ring

end Shape
end
end PartSource

section PartScale
noncomputable section
namespace Endpoint
open Finset

def Interval (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ j : ℕ, a ≤ j → j ≤ b → j ∈ s

lemma Interval.inter {s t : Finset ℕ} (hs : Interval s) (ht : Interval t) :
    Interval (s ∩ t) := by
  intro a ha b hb j hj hj'
  rw [mem_inter] at ha hb ⊢
  exact ⟨hs a ha.1 b hb.1 j hj hj', ht a ha.2 b hb.2 j hj hj'⟩

structure Window (B : ℝ) (s : Finset ℕ) : Prop where
  two : 2 ≤ B
  int : Interval s
  bounds : ∀ d ∈ s, B^4990 ≤ (d:ℝ) ∧ (d:ℝ) ≤ B^5001

structure Frequency (B X : ℝ) : Prop where
  lo : B^10000 ≤ |X|
  hi : |X| ≤ B^10016

variable {B X U V : ℝ} {s : Finset ℕ}

lemma Window.pos (w : Window B s) : 0 < B := by linarith [w.two]
lemma Window.one (w : Window B s) : 1 ≤ B := by linarith [w.two]
lemma Window.npos (w : Window B s) {n : ℕ} (hn : n ∈ s) : 0 < n := by
  have hbp := w.pos
  have h : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) (w.bounds n hn).1
  exact_mod_cast h

def side (b : Bool) (u v : ℕ) : Prop :=
  if b then u ≤ v else u < v

instance (b : Bool) (u v : ℕ) : Decidable (side b u v) := by unfold side; infer_instance

lemma side_ge {b : Bool} {u v : ℕ} (h : side b u v) : u ≤ v := by
  unfold side at h; split at h <;> omega

lemma side_mono {b : Bool} {u v w : ℕ} (h : side b u v) (hv : v ≤ w) : side b u w := by
  unfold side at *; split at h <;> split <;> omega

lemma card_max {t : Finset ℕ} {V : ℝ} (hv : 0 ≤ V)
    (h : ∀ v ∈ t, 1 ≤ v ∧ (v:ℝ) ≤ V) : (t.card:ℝ) ≤ V := by
  have ht : t ⊆ Icc 1 ⌊V⌋₊ := fun v hv' =>
    mem_Icc.mpr ⟨(h v hv').1, Nat.le_floor (h v hv').2⟩
  exact (show (t.card:ℝ) ≤ (⌊V⌋₊:ℝ) by
    exact_mod_cast (show t.card ≤ ⌊V⌋₊ by simpa using card_le_card ht)).trans (Nat.floor_le hv)

lemma scale_range {u v : ℕ} (w : Window B s) (hu : U ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ U*B)
    (hu0 : 0 < U) (hUV : U*V = B^5001) (hs : u*v ∈ s) :
    V / B^12 ≤ (v:ℝ) ∧ (v:ℝ) ≤ V := by
  have hb := w.pos
  have hb1 := w.one
  have h := w.bounds _ hs
  rw [Nat.cast_mul] at h
  constructor
  · rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ hu0).mp
    calc
      _ = B^5001 := hUV
      _ = B^4990 * B^11 := by ring
      _ ≤ (u:ℝ)*v * B^11 := mul_le_mul_of_nonneg_right h.1 (by positivity)
      _ ≤ U*B*v*B^11 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg v)) (by positivity)
      _ = _ := by ring
  · exact (mul_le_mul_iff_right₀ hu0).mp (by
      rw [hUV]; exact (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg v)).trans h.2)

lemma freq_one (w : Window B s) (f : Frequency B X) (hu : 1 ≤ U)
    (hUV : U*V = B^5001) :
    V * B^2400 ≤ |X/U| ∧ |X/U| ≤ V * B^5018 := by
  have hb := w.pos
  have hb1 := w.one
  have hu0 : 0 < U := by linarith
  rw [abs_div, abs_of_pos hu0, le_div_iff₀ hu0, div_le_iff₀ hu0]
  constructor
  · calc
      _ = U * V * B^2400 := by ring
      _ = B^7401 := by rw [hUV]; ring
      _ ≤ B^10000 := pow_le_pow_right₀ hb1 (by decide)
      _ ≤ _ := f.lo
  · calc
      _ ≤ B^10016 := f.hi
      _ ≤ B^10019 := pow_le_pow_right₀ hb1 (by decide)
      _ = U * V * B^5018 := by rw [hUV]; ring
      _ = _ := by ring

lemma freq_diff {u z : ℕ} (w : Window B s) (f : Frequency B X)
    (hu0 : 0 < U) (hu1 : U ≤ B^2500) (hUV : U*V = B^5001)
    (hu : U ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ U*B)
    (hz : U ≤ (z:ℝ)) (hz' : (z:ℝ) ≤ U*B) (hne : u ≠ z) :
    V * B^2400 ≤ |X/u - X/z| ∧ |X/u - X/z| ≤ V * B^5018 := by
  have hb := w.pos
  have hb1 := w.one
  have hup := hu0.trans_le hu
  have hzp := hu0.trans_le hz
  have hv : 0 < V := pos_of_mul_pos_right (by rw [hUV]; positivity) hu0.le
  have hdiff : 1 ≤ |(z:ℝ) - u| := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · have : (u:ℝ) + 1 ≤ z := by exact_mod_cast hl
      linarith [le_abs_self ((z:ℝ) - u)]
    · have : (z:ℝ) + 1 ≤ u := by exact_mod_cast hl
      linarith [neg_le_abs ((z:ℝ) - u)]
  have hmax : |(z:ℝ)-u| ≤ U*B := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show X / u - X / z = X * ((z:ℝ)-u) / ((u:ℝ)*z) by field_simp, abs_div,
    abs_mul, abs_of_pos (mul_pos hup hzp), le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · calc
      _ ≤ V*B^2400*(U*B*(U*B)) := by gcongr
      _ = U*V*U*B^2402 := by ring
      _ ≤ B^5001*B^2500*B^2402 := by rw [hUV]; gcongr
      _ = B^9903 := by ring
      _ ≤ B^10000 := pow_le_pow_right₀ hb1 (by decide)
      _ ≤ _ := f.lo.trans (le_mul_of_one_le_right (abs_nonneg _) hdiff)
  · calc
      _ ≤ B^10016 * (U*B) := by gcongr; exact f.hi
      _ = B^10017 * U := by ring
      _ ≤ B^10019 * U := by gcongr;decide
      _ = (U*V) * B^5018 * U := by rw [hUV]; ring
      _ = V * B^5018 * (U*U) := by ring
      _ ≤ _ := by gcongr

lemma Window.subset (w : Window B s) : s ⊆ Icc 1 ⌊B^5001⌋₊ :=
  fun n hn => mem_Icc.mpr ⟨w.npos hn,Nat.le_floor (w.bounds n hn).2⟩

lemma Window.size (w : Window B s) : (s.card:ℝ) ≤ B^5001 := by
  have hb := w.pos
  exact card_max (by positivity) fun v hv => ⟨w.npos hv,(w.bounds _ hv).2⟩

lemma Window.lt (w : Window B s) (n : ℕ) (hn : n ∈ s) : ⌊B^500⌋₊ < n := by
  have aux (i k : ℕ) (hi : i < k) (hb : B^k ≤ (n:ℝ)) : ⌊B^i⌋₊ < n := by
    have hp := w.pos
    rw [Nat.floor_lt (by positivity)]
    exact lt_of_lt_of_le (pow_lt_pow_right₀ (by linarith [w.two]) hi) hb
  exact aux 500 4990 (by decide) (w.bounds _ hn).1

lemma Window.slice (w : Window B s) (u N : ℕ) :
    Interval ((Icc 1 N).filter (fun v => u*v ∈ s)) := by
  intro a ha b hb j hj hj'
  simp only [mem_filter, mem_Icc] at ha hb ⊢
  exact ⟨⟨ha.1.1.trans hj,hj'.trans hb.1.2⟩, w.int _ ha.2 _ hb.2 _
    (Nat.mul_le_mul_left u hj) (Nat.mul_le_mul_left u hj')⟩

end Endpoint
end
end PartScale

section PartAbel
noncomputable section
namespace Endpoint
open Finset

def Hills (s : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ i ∈ s, a ≤ i → i ≤ b → min (f a) (f b) ≤ f i

lemma abelC {B C : ℝ} (hC : 0 ≤ C) {g : ℕ → ℂ}
    (hg : ∀ s, Window B s → ‖∑ i ∈ s, g i‖ ≤ C)
    (s : Finset ℕ) (hs : Window B s) (f : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ D) (ha : Hills s f) :
    ‖∑ i ∈ s, (f i : ℂ) * g i‖ ≤ D * C := by
  induction s using Finset.strongInductionOn generalizing f D with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simpa using mul_nonneg hD hC
    obtain ⟨n,hns,hm⟩ := exists_min_image s f hn
    let u := s.filter fun i => f n < f i
    have hu : u ⊂ s := ⟨filter_subset .., fun he => (lt_irrefl _ (mem_filter.mp (he hns)).2)⟩
    have hwin : Window B u := by
      refine ⟨hs.two,?_,fun d hd => hs.bounds _ (hu.1 hd)⟩
      intro a ea b eb i hi hi'
      have es := hs.int _ (hu.1 ea) _ (hu.1 eb) i hi hi'
      exact mem_filter.mpr ⟨es,(lt_min (mem_filter.mp ea).2 (mem_filter.mp eb).2).trans_le
        (ha _ (hu.1 ea) _ (hu.1 eb) i es hi hi')⟩
    have hgn := ih u hu hwin (fun i => f i - f n)
      (D-f n) (sub_nonneg.mpr (h n hns).2)
      (fun i hi => ⟨sub_nonneg.mpr (hm i (hu.1 hi)),sub_le_sub (h i (hu.1 hi)).2 le_rfl⟩)
      (by
        intro a ea b eb i ei hi hi'
        dsimp only
        rw [min_sub_sub_right]
        exact sub_le_sub (ha a (hu.1 ea) b (hu.1 eb) i (hu.1 ei) hi hi') le_rfl)
    have he : (∑ i ∈ s, (f i:ℂ) * g i) =
        (∑ i ∈ u, ((f i - f n:ℝ):ℂ) * g i) + (f n:ℂ) * (∑ i ∈ s, g i) := by
      have eq : (∑ i ∈ u, ((f i - f n:ℝ):ℂ) * g i) =
          ∑ i ∈ s, ((f i - f n:ℝ):ℂ) * g i := by
        apply sum_subset hu.1
        intro i hi h0
        have hh := (hm i hi).eq_or_lt.resolve_right (fun h => h0 (mem_filter.mpr ⟨hi,h⟩))
        simp [hh]
      rw [eq,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast;ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real, Real.norm_of_nonneg (h n hns).1]
    exact (add_le_add hgn (mul_le_mul_of_nonneg_left (hg s hs) (h n hns).1)).trans_eq (by ring)

end Endpoint
end
end PartAbel
