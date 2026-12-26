import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup023

-- PreludeLaw
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

lemma icc_eq (n : ℕ) : Icc 1 n = Ioc 0 n := by ext;rw [mem_Icc,mem_Ioc];omega

lemma disc_bound (h : PosMul W) (hf : Character c f) (hb : 0 ≤ B)
    (hu : ∀ n : ℕ, ∑ m ∈ Ioc 0 n, W m ≤ B*n)
    (hx : 0 ≤ x) :
    ‖discrepancy W f c x‖ ≤ (B+|c|)*x := by
  rw [discrepancy,add_mul]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hx,Real.norm_eq_abs]
  refine add_le_add_left ?_ _
  rw [pre,icc_eq]
  refine (norm_sum_le ..).trans (le_trans ?_ ((hu _).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx) hb)))
  apply sum_le_sum
  intro m hm
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h.nn _)]
  exact mul_le_of_le_one_right (h.nn _) (hf.small _ (mem_Ioc.mp hm).1)

lemma disc_approx (hc : 0 ≤ c) (hx : 0 ≤ x)
    (h : RangeBound (fun m => (W m:ℂ)*f m) x c B) :
    ‖discrepancy W f c x‖ ≤ B+c := by
  have he := h _ (Nat.floor_le hx)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at he
  rw [discrepancy,pre,icc_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he ?_)
  rw [mul_comm (⌊x⌋₊:ℂ),← mul_sub,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hc,Real.norm_eq_abs]
  exact mul_le_of_le_one_right hc (abs_le.mpr
    ⟨by linarith [Nat.lt_floor_add_one x],by linarith [Nat.floor_le hx]⟩)

lemma pow_flip {η : ℝ} (h : 0 < x) :
    x^η*x^(1-η) = x := by rw [← Real.rpow_add h,add_sub_cancel,Real.rpow_one]

lemma test_scale {η : ℝ} (h : 1 ≤ x) (hd : η ≤ 1/((n:ℝ)+1)) :
    (x^η)^n ≤ x := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have ht : η*n ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right hd hn).trans
    rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
    linarith
  rw [← Real.rpow_mul_natCast (zero_le_one.trans h)]
  exact (Real.rpow_le_rpow_of_exponent_le h ht).trans_eq (Real.rpow_one _)

lemma choose_scale {η : ℝ} (hx : 1 ≤ x) (hd : η ≤ 1/((n:ℝ)+1)) :
    1 ≤ x^(1-η) := by
  have h1 := (div_le_self (by norm_num : (0:ℝ) ≤ 1)
    (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n) : 1 ≤ (n:ℝ)+1))
  exact Real.one_le_rpow hx (sub_nonneg.mpr (hd.trans h1))
end Sift

end DM
end

-- SharpLaw
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

variable {k d : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}

lemma range_sound (u : Sound)
    (h : RangeBound (plain k a) x (mass k a) B)
    (h' : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → (q:ℝ) ≤ y →
      RangeBound (twisted k a ψ) x 0 B)
    (hu : (u.q:ℝ) ≤ y) :
    RangeBound (fun m => (wt k a m:ℂ)*bare u m) x (center u (mass k a)) B := by
  by_cases he : u.ch = 1
  · simp only [bare,center,he,ite_true,mul_one]
    exact h
  let : NeZero u.q := ⟨u.pos.ne'⟩
  have hs := h' u.q u.ch⁻¹ (inv_ne_one.mpr he) hu
  have hi (m : ℕ) : conj (u.ch⁻¹ m) = u.ch m :=
    (MulChar.star_apply' u.ch⁻¹ (m:ZMod u.q)).trans (by rw [inv_inv])
  simp only [bare,center,ite_eq_right he]
  unfold twisted plain at hs
  simpa only [hi] using hs

lemma from_range (hW : PosMul W) (hu : Upper W) (hc : 0 < c) (hb : 0 < B)
    (hr : ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, y^d ≤ x →
      ∀ a : Sound, (a.q:ℝ) ≤ y →
        RangeBound (fun m => (W m:ℂ)*bare a m) x (center a c) (B*x/y)) :
    uniform W c := by
  obtain ⟨A,hA,hA'⟩ := hu
  obtain ⟨C,hC⟩ := eventually_atTop.mp hr
  let R := max 2 C
  have h2 : 2 ≤ R := le_max_left _ _
  have hR : 1 ≤ R := by linarith
  have hp := zero_lt_one.trans_le hR
  let D := (A+c)*R+(B+c)
  refine ⟨1/((d:ℝ)+1),D,by positivity,by unfold D;positivity,?_⟩
  intro η hη hd M Q u hq x hx hm
  have h0 := bare_char u c
  have hQ : 1 ≤ (Q:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hr' := mul_le_mul_of_nonneg_left hQ hp.le
  rw [mul_one] at hr'
  by_cases he : x^η < R*(Q+1)
  · apply (disc_bound hW h0 hA.le hA' hx).trans
    have hh : (A + c)*R ≤ D := le_add_of_nonneg_right (by positivity)
    have hm' := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hQ)
    have hf := add_le_add_right (center_small u hc.le) A
    have hg := (mul_le_mul hf he.le (by positivity) (by positivity)).trans
      (le_trans (le_of_eq (mul_assoc _ _ _).symm) hm')
    by_cases hx0 : x = 0
    · rw [hx0,mul_zero]; unfold D;positivity
    have hv := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ x^(1-η))
    rwa [mul_assoc (A+|center u c|),pow_flip (lt_of_le_of_ne hx (Ne.symm hx0))] at hv
  have hd' := hr'.trans (le_of_not_gt he)
  have h1 : 1 ≤ x := by
    by_contra! hl
    linarith only [Real.rpow_le_one hx hl.le hη,h2,hd']
  have hQ' : (u.q:ℝ) ≤ x^η :=
    (Nat.cast_le.mpr hq).trans ((le_add_of_nonneg_right zero_le_one).trans
      ((le_mul_of_one_le_left (by positivity) hR).trans (le_of_not_gt he)))
  have hu := hC _ ((le_max_right _ _).trans hd') _ (test_scale h1 hd) u hQ'
  have hb' : 0 ≤ center u c := by unfold center;split <;> positivity
  apply (disc_approx hb' hx hu).trans
  have hy := choose_scale h1 hd
  have hxp := zero_lt_one.trans_le h1
  rw [show B*x/x^η = B*x^(1-η) by
    rw [Real.rpow_sub hxp,Real.rpow_one,mul_div_assoc]]
  have hc' := (le_abs_self _).trans (center_small u hc.le)
  have hn' : B+c ≤ D := le_add_of_nonneg_left (by positivity)
  have hD := hn'.trans (le_mul_of_one_le_right (by unfold D;positivity) hQ)
  exact (add_le_add_right (hc'.trans (le_mul_of_one_le_right hc.le hy)) _).trans
    (by rw [← add_mul];exact mul_le_mul_of_nonneg_right hD (by positivity))

theorem sharp (f : Form N k χ a) (h : ¬CM a) : uniform (wt k a) (mass k a) := by
  obtain ⟨B,d,hB,hd⟩ := effective_range f h
  refine from_range (d := d) (weight f.weights) f.wave.mean (mass_pos f) hB ?_
  filter_upwards [hd] with y hy x hx u hu
  exact range_sound u (hy x hx).1 (hy x hx).2 hu
end Sift

end DM
end

-- Flat
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def flat (P : Finset ℕ) := strip P (fun _ => 1)
def density (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p:ℝ))

lemma flat_mul (hP : primes P) (hp : p.Prime) (hne : p ∉ P) (n : ℕ) :
    flat P (p*n) = flat P n := by
  have h := clear_pow hP hp hne 1
  rw [pow_one] at h
  simp only [flat,strip,clear_mul hP,h,true_and]

lemma flat_rec (hP : primes P) (hp : p.Prime) (hne : p ∉ P) (x : ℝ) :
    pre (flat (insert p P)) (fun _ => 1) x =
      pre (flat P) (fun _ => 1) x - pre (flat P) (fun _ => 1) (x/p) := by
  have he (n : ℕ) :
      (flat (insert p P) n:ℂ) = (flat P n:ℂ) - if p ∣ n then (flat P n:ℂ) else 0 := by
    unfold flat
    rw [strip_insert,OGP.cut];split <;> simp
  simp only [pre,icc_eq,mul_one,he,sum_sub_distrib,Nat.floor_div_natCast]
  congr 1
  rw [← sum_filter,Mark.sum_multiples hp.pos ⌊x⌋₊ (fun n _ => (flat P n:ℂ))]
  simp only [flat_mul hP hp hne]

lemma flat_disc (hP : primes P) (hp : p.Prime) (hne : p ∉ P) (x : ℝ) :
    discrepancy (flat (insert p P)) (fun _ => 1) (density (insert p P)) x =
      discrepancy (flat P) (fun _ => 1) (density P) x -
      discrepancy (flat P) (fun _ => 1) (density P) (x/p) := by
  have he : density (insert p P) = (1-1/(p:ℝ))*density P := prod_insert hne
  rw [discrepancy,discrepancy,discrepancy,he,flat_rec hP hp hne]
  push_cast;ring

lemma flat_start (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hx : 0 ≤ x) :
    ‖discrepancy (flat ∅) (fun _ => 1) (density ∅) x‖ ≤ x^σ := by
  rw [discrepancy,pre,icc_eq]
  simp only [density,prod_empty,flat,strip,clearOf,notMem_empty,false_implies,
    implies_true,ite_true,Complex.ofReal_one,one_mul,sum_const,Nat.card_Ioc,
    Nat.sub_zero,nsmul_eq_mul,mul_one,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
  rcases le_or_gt x 1 with h|h
  · by_cases h' : x = 0
    · rw [h',Nat.floor_zero,Nat.cast_zero,sub_zero,neg_zero];positivity
    have he := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hx (Ne.symm h')) h h1
    rw [Real.rpow_one] at he
    linarith [Nat.cast_nonneg (α:=ℝ) ⌊x⌋₊]
  · linarith [Real.one_le_rpow h.le h0,Nat.lt_floor_add_one x]

theorem flat_rate (hP : primes P) (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (hs : ∀ p ∈ P, Real.log p * (1-σ) ≤ 1) (N : ℕ) :
    rate (flat P) (fun _ => 1) (density P) σ (Real.exp (3*Sound.invs P)) N := by
  induction P using Finset.induction_on with
  | empty =>
    intro x hx _
    simpa only [Sound.invs,sum_empty,mul_zero,Real.exp_zero,one_mul] using flat_start h0 h1 hx
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hr : primes P := fun _ h => hP _ (mem_insert_of_mem h)
    have ht := ih hr (fun _ h => hs _ (mem_insert_of_mem h))
    have h2 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
    have h3 := zero_lt_one.trans_le h2
    have hc := rough_power hp (hs p (mem_insert_self _ _))
    have h4 : 1/(p:ℝ)^σ ≤ 3*(1/(p:ℝ)) := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) h3,one_mul]
      exact hc
    intro x hx hu
    rw [flat_disc hr hp hn]
    apply (norm_sub_le _ _).trans
    refine (add_le_add (ht _ hx hu)
      (ht (x/p) (by positivity) ((div_le_self hx h2).trans hu))).trans ?_
    rw [Real.div_rpow hx h3.le,Sound.invs,Sound.invs,sum_insert hn,mul_add,Real.exp_add]
    have h5 := (add_le_add_left h4 1).trans (Real.add_one_le_exp _)
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
        (by positivity : 0 ≤ x^σ))
end Sift

end DM
end

-- Low
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def sampled (W : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  if n = 0 then (0:ℂ) else (W n:ℂ)*f n

lemma sampled_eq (W : ℕ → ℝ) (f : ℕ → ℂ) (x : ℝ) :
    Arch.sums (sampled W f) x = pre W f x := by
  rw [Arch.sums,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
    show sampled W f 0 = 0 by simp [sampled],zero_add,pre,icc_eq]
  exact sum_congr rfl fun _ h => ite_eq_right (mem_Ioc.mp h).1.ne'

lemma rate.tracks (h : rate W f c σ E N) (he : 0 ≤ E)
    (hx : 0 < x) (hy : y ≤ N) (hs : σ ≤ 1) :
    Arch.tracks (sampled W f) c 0 x y (E/x^(1-σ)) := by
  intro t ht
  have ht' := hx.trans_le ht.1
  have hp := Real.rpow_pos_of_pos hx (1-σ)
  have hh := Real.rpow_le_rpow hx.le ht.1 (sub_nonneg.mpr hs)
  rw [sampled_eq,Arch.main,Complex.ofReal_zero,zero_mul,zero_add,Complex.cpow_one,div_one]
  apply (h _ ht'.le (ht.2.trans hy)).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he
  rw [mul_comm (t^σ)]
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ t^σ)).trans_eq ?_
  rw [← Real.rpow_add ht',sub_add_cancel,Real.rpow_one]

lemma dy_eq {m : ℕ} (hm : 0 < m) :
    Real.log ((2*(m:ℝ))/m) = Window.dy := by
  rw [mul_div_cancel_right₀ _ (by positivity)]
  rfl

lemma arch_eq (W : ℕ → ℝ) (f : ℕ → ℂ) (m : ℕ) (t : ℝ) :
    Arch.sample (sampled W f) t m (2*m) =
      ∑ n ∈ Sound.block m, (W n:ℂ)*f n * ph (t*Real.log n)/n := by
  rw [Arch.sample,Nat.floor_natCast,← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_mul,
    Nat.floor_natCast]
  exact sum_congr rfl fun _ h => by rw [sampled,ite_eq_right (Sound.block_pos h).ne']

open Arch Window

lemma grid_zero (hm : 0 < m) (a : Sound) (h : a.grid) (ht : a.t ≠ 0) :
    integ a.t m (2*m) = 0 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨j,hj⟩ := h
  have h1 : a.t*Real.log 2 = 2*π*j := by
    rw [hj,show Real.log 2 = dy from rfl,div_mul_cancel₀ _ dy_pos.ne']
  rw [integ_ne hm' (by linarith : (m:ℝ) ≤ 2*m) ht,Real.log_mul (by norm_num) hm'.ne',
    mul_add,h1,ph_add,ph_int,one_mul,sub_self,zero_div]

def lowCost (m : ℕ) (σ E y : ℝ) := E/(m:ℝ)^(1-σ)*(3+y)

lemma rate.harmonic (h : rate W f c σ E N) (he : 0 ≤ E)
    (hm : 0 < m) (hn : 2*m ≤ N) (hs : σ ≤ 1) (t : ℝ) (ht : |t| ≤ y) :
    ‖(∑ n ∈ Sound.block m, (W n:ℂ)*f n * ph (t*Real.log n)/n) -
      (c:ℂ)*integ t m (2*m)‖ ≤ lowCost m σ E y := by
  have h0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb := (h.tracks he h0 (by exact_mod_cast hn : 2*(m:ℝ) ≤ N) hs).harmonic
    h0 (by linarith) t
  rw [arch_eq,dy_eq hm,add_zero] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [mul_le_of_le_one_right (by linarith [abs_nonneg t] : 0 ≤ 1+|t|) dy_le]

lemma lowCost_nn (m : ℕ) (σ : ℝ) (he : 0 ≤ E) (hy : 0 ≤ y) :
    0 ≤ lowCost m σ E y := by unfold lowCost;positivity

def avg (a : Sound) (m : ℕ) (c : ℝ) :=
  (center a c:ℂ)*integ a.t m (2*m)

lemma avg_unit (a : Sound) (hm : 0 < m) (h : a.grid) (c : ℝ) :
    avg a m c = if a.t = 0 ∧ a.ch = 1 then (c:ℂ)*dy else 0 := by
  by_cases ht : a.t = 0
  · rw [avg,ht,integ_zero (by positivity : 0 < (m:ℝ)) (by linarith),dy_eq hm]
    by_cases he : a.ch = 1 <;> simp [center,he]
  · rw [avg,grid_zero hm a h ht,mul_zero,ite_eq_right (fun h => ht h.1)]
end Sift

end DM
end

-- LowBlock
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift

variable {N p q n m j : ℕ} {W : ℕ → ℝ} {f : ℕ → ℂ} {P S : Finset ℕ}
  {x y z σ E B c : ℝ}

def small (r : ℕ) := band 1 r

lemma mem_small {r p : ℕ} : p ∈ small r ↔ p.Prime ∧ p ≤ r := by
  rw [small,band,mem_filter,mem_Ioc,Nat.floor_natCast,Nat.floor_one]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.one_lt,h.2⟩,h.1⟩⟩

lemma small_primes (r : ℕ) : primes (small r) := fun _ h => (mem_small.mp h).1

lemma small_rough (r : ℕ) (hn : 0 < n) : clearOf (small r) n ↔ Rough r n := by
  constructor
  · intro h p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact lt_of_not_ge (fun h3 => h p (mem_small.mpr ⟨h1,h3⟩) h2)
  intro h p hp hd
  obtain ⟨h1,h2⟩ := mem_small.mp hp
  exact (h p (h1.mem_primeFactors hd hn.ne')).not_ge h2

lemma flat_eq {r : ℕ} (hn : 0 < n) :
    flat (small r) n = if Rough r n then (1:ℝ) else 0 := by
  simp only [flat,strip,small_rough _ hn]

open Sound

def supported (r : ℕ) (W : ℕ → ℝ) := ∀ n : ℕ, 0 < n → ¬ Rough r n → W n = 0

lemma law.low {r : ℕ} {a : Sound} (h : law N q W c σ E)
    (hf : supported r W) (he : 0 ≤ E)
    (hm : 0 < m) (hn : 2*m ≤ N) (hs : σ ≤ 1) (ha : a.q ≤ q)
    (hq : q ≤ r) (ht : |a.t| ≤ y) :
    ‖read (block m) (fun n => (W n:ℂ)) a - avg a m c‖ ≤ lowCost m σ E y := by
  refine le_trans (le_of_eq ?_) ((h a ha).harmonic he hm hn hs a.t ht)
  unfold avg
  congr 2
  refine sum_congr rfl fun n hh => ?_
  have h1 := block_pos hh
  by_cases h0 : Rough r n
  · rw [Sound.val,bare_rough (ha.trans hq) h1 h0,mul_assoc]
  simp [hf n h1 h0]

lemma flat_block (r m : ℕ) (t : ℝ) :
    ∑ n ∈ block m, (flat (small r) n:ℂ)*1* ph (t*Real.log n)/n =
      ∑ n ∈ roughBlock r m, ph (t*Real.log n)/n := by
  rw [roughBlock,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  rw [flat_eq (block_pos hn)]
  split <;> simp

lemma flat_near {r : ℕ} (h : rate (flat (small r)) (fun _ => 1) (density (small r)) σ E N)
    (he : 0 ≤ E) (hm : 0 < m) (hn : 2*m ≤ N) (hs : σ ≤ 1)
    (a : Sound) (ht : |a.t| ≤ y) (hc : ∀ n ∈ roughBlock r m, a.ch n = 1) :
    ‖read (roughBlock r m) (fun _ => 1) a -
      (density (small r):ℂ)*Arch.integ a.t m (2*m)‖ ≤ lowCost m σ E y := by
  have hh := h.harmonic he hm hn hs a.t ht
  rw [flat_block] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 2
  exact sum_congr rfl fun n hn => by rw [one_mul,Sound.val,hc n hn,one_mul]
end Sift

end DM
end

-- SquareLoss
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift
open Sound

variable {N p r n m : ℕ} {a : Sound} {P : Finset ℕ} {x Y E J : ℝ}

lemma tail_squares (hr : 0 < r) (N : ℕ) : ∑ p ∈ Ioc r N, 1/(p:ℝ)^2 ≤ 1/(r:ℝ) := by
  by_cases h : r ≤ N
  swap
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty];positivity
  let w (i : ℕ) := -(1/(i:ℝ))
  have hh : ∑ p ∈ Ioc r N, 1/(p:ℝ)^2 = ∑ i ∈ Ico r N, 1/((i+1:ℕ):ℝ)^2 := by
    symm
    refine sum_nbij' (fun i => i+1) (fun p => p-1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Ioc];rw [mem_Ico] at hi;omega
    · intro p hp; rw [mem_Ico];rw [mem_Ioc] at hp;omega
    · exact fun _ _ => Nat.add_sub_cancel _ _
    · intro p hp;rw [mem_Ioc] at hp;omega
    · exact fun _ _ => rfl
  rw [hh]
  refine le_trans ?_ ((sum_Ico_sub w h).le.trans ?_)
  · refine sum_le_sum fun i hi => ?_
    have hi' := hr.trans_le (mem_Ico.mp hi).1
    unfold w
    push_cast
    field_simp
    linarith
  · unfold w;linarith [show (0:ℝ) ≤ 1/(N:ℝ) by positivity]

def clean (r n : ℕ) := ∀ p : ℕ, p.Prime → r < p → ¬ p^2 ∣ n

lemma clean.squarefree (hc : clean r n) (hr : Rough r n) (hn : 0 < n) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  exact hc p hp (hr p (hp.mem_primeFactors
    (dvd_trans (dvd_mul_right _ _) hd) hn.ne')) (by rw [sq];exact hd)

lemma square_card (hr : 0 < r) (N : ℕ) :
    (((Ioc 0 N).filter (fun n => ¬clean r n)).card:ℝ) ≤ N/(r:ℝ) := by
  let w (p n : ℕ) : ℝ := if p^2 ∣ n then 1 else 0
  have he (p : ℕ) (hp : p ∈ Ioc r N) :
      ∑ n ∈ Ioc 0 N, w p n ≤ (N:ℝ)*(1/(p:ℝ)^2) := by
    have h0 := hr.trans (mem_Ioc.mp hp).1
    unfold w
    rw [← sum_filter,Mark.sum_multiples (pow_pos h0 2) N (fun _ _ => (1:ℝ)),
      sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one,mul_one_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N (p^2)
  have h1 (n : ℕ) (hn : n ∈ Ioc 0 N) :
      (if ¬clean r n then (1:ℝ) else 0) ≤ ∑ p ∈ Ioc r N, w p n := by
    have hh (p : ℕ) (_ : p ∈ Ioc r N) : 0 ≤ w p n := by unfold w; split <;> simp
    split
    next h =>
      unfold clean at h
      push Not at h
      obtain ⟨p,hp,hg,hd⟩ := h
      have hl := (Nat.le_of_dvd (mem_Ioc.mp hn).1 (dvd_trans (dvd_pow_self p
        (by decide : 2 ≠ 0)) hd)).trans (mem_Ioc.mp hn).2
      exact le_trans (by simp [w,hd]) (single_le_sum hh (mem_Ioc.mpr ⟨hg,hl⟩))
    next => exact sum_nonneg hh
  have hh := sum_le_sum h1
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_comm] at hh
  exact hh.trans ((sum_le_sum he).trans (by
    rw [← mul_sum,div_eq_mul_one_div (N:ℝ)]
    exact mul_le_mul_of_nonneg_left (tail_squares hr N) (Nat.cast_nonneg _)))
end Sift

end DM
end

-- RoughLog
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sift
open Sound

variable {N p r n m : ℕ} {a : Sound} {P : Finset ℕ} {x Y E J : ℝ}

def stripped (r : ℕ) (a : Sound) (n : ℕ) := column r a.val n
def logWave (r : ℕ) (a : Sound) (n : ℕ) := (Real.log n:ℂ)*stripped r a n

lemma band_nat : p ∈ band r N ↔ (r < p ∧ p ≤ N) ∧ p.Prime := by
  simp only [band,mem_filter,mem_Ioc,Nat.floor_natCast]

def logSim (r N : ℕ) (a : Sound) (n : ℕ) :=
  ∑ p ∈ Mark.hits (band r N) n, (Real.log p:ℂ)*a.val p*stripped r a (n/p)

lemma logSim_eq (hn : 0 < n) (r N : ℕ) (a : Sound) :
    logSim r N a n = ((∑ p ∈ Mark.hits (band r N) n, Real.log p:ℝ):ℂ)*stripped r a n := by
  rw [logSim,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨⟨hr,_⟩,h3⟩ := band_nat.mp h1
  have h4 := Mark.pos_div hn h2
  have he : Rough r n ↔ Rough r (n/p) := by
    have h := rough_mul r h3.pos h4
    rw [Nat.mul_div_cancel' h2,rough_prime h3,and_iff_right hr] at h
    exact h
  have hu := a.mul h3.pos h4
  rw [Nat.mul_div_cancel' h2] at hu
  simp only [stripped,Sound.column,he,hu]
  split <;> ring

lemma hits_primes (hn : n ∈ Ioc 0 N) (hr : Rough r n) :
    Mark.hits (band r N) n = n.primeFactors := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  ext p
  rw [Mark.hits,mem_filter,band_nat]
  refine ⟨fun h => h.1.2.mem_primeFactors h.2 h1.ne',?_⟩
  intro h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  exact ⟨⟨⟨hr _ h,(Nat.le_of_dvd h1 hd).trans h2⟩,hp⟩,hd⟩

lemma wave_loss (hn : n ∈ Ioc 0 N) (r : ℕ) (a : Sound) :
    ‖logWave r a n-logSim r N a n‖ ≤ if ¬clean r n then Real.log N else 0 := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast h1
  have hh := Real.log_natCast_nonneg N
  rw [logWave,logSim_eq h1]
  by_cases hr : Rough r n
  swap
  · simp [stripped,Sound.column,hr];split <;> linarith
  have ht : ∑ p ∈ n.primeFactors, Real.log p =
      Real.log ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) := by
    rw [Nat.cast_prod,Real.log_prod (fun p hp =>
      Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  rw [hits_primes hn hr,ht,stripped,Sound.column,ite_eq_left hr,← sub_mul,← Complex.ofReal_sub]
  split
  next =>
    have he := Real.log_le_log (show (0:ℝ) < ↑(∏ p ∈ n.primeFactors, p : ℕ) from
      Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) h1))
      (Nat.cast_le.mpr (Nat.le_of_dvd h1 (Nat.prod_primeFactors_dvd _)))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr he)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr he) (a.bound _)).trans
      ((sub_le_self _ (Real.log_natCast_nonneg _)).trans (Real.log_le_log hn' (Nat.cast_le.mpr h2)))
  next h =>
    rw [Nat.prod_primeFactors_of_squarefree ((not_not.mp h).squarefree hr h1),
      sub_self,Complex.ofReal_zero,zero_mul,norm_zero]
end Sift

end DM
end
