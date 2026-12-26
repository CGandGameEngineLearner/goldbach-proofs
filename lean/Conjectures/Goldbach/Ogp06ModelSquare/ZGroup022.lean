import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup021

-- Factors
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Window

variable {Λ : Finset Sound} {a : Sound} {r M P Q R : ℕ} {S : Finset ℕ} {g : ℕ → ℂ}
  {L E T H B δ Y z y u v : ℝ} {F : ℕ → ℝ}

lemma by_factors {g₁ g₂ : ℕ → ℂ} {D : ℝ} {K : ℕ} (f : Sound → Prop)
    (h1 : Factor P M L E H z y B S g₁ F (fun a => a.inBox Q T ∧ f a))
    (h2 : Factor P M L E H z y B S g₂ F (fun a => a.inBox Q T ∧ ¬f a))
    (hr : Room Y L z y r R) (hz : 1 < z) (hq : Q ≤ r) (ht : T+16*P ≤ 32*Y)
    (hf : ∀ p ∈ band z y, |F p| ≤ 4) (hp : 0 < P) (hM : 0 < M) (hb : 0 ≤ B)
    (hk : K*P ≤ R) (hh : 0 ≤ H)
    (hc : 2*dualPrice R L z y B + K*(H+H) ≤ D)
    (ha : ∀ a : Sound, a.inBox Q T → f a →
      ‖read (roughBlock r M) g a‖ ≤ ‖read (block M) g₁ a‖ + H)
    (hn : ∀ a : Sound, a.inBox Q T → ¬ f a →
      ‖read (roughBlock r M) g a‖ ≤ ‖read (block M) g₂ a‖ + H) :
    peaks r Q K T D (roughBlock r M) g := by
  intro Λ hs hΛ
  have hR (f : Sound → Prop) [DecidablePred f] :
      (Λ.filter f).card*P ≤ R := (Nat.mul_le_mul_right _
        ((card_filter_le _ _).trans hΛ)).trans hk
  have hA := h1.bound_sum hr hz (hs.sub (filter_subset f Λ)) (hR f) hq ht hf hp hM hb
    (fun a hu => ⟨hs.box _ (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩)
    (fun a hu => ha a (hs.box _ (mem_filter.mp hu).1) (mem_filter.mp hu).2)
  have hN := h2.bound_sum hr hz (hs.sub (filter_subset (fun a => ¬ f a) Λ))
    (hR _) hq ht hf hp hM hb
    (fun a hu => ⟨hs.box _ (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩)
    (fun a hu => hn a (hs.box _ (mem_filter.mp hu).1) (mem_filter.mp hu).2)
  rw [← sum_filter_add_sum_filter_not Λ f]
  refine (add_le_add hA hN).trans (le_trans ?_ hc)
  have he := card_filter_add_card_filter_not (s := Λ) f
  have h' : ((Λ.filter f).card:ℝ) + (Λ.filter fun a => ¬ f a).card ≤ K := by
    exact_mod_cast he.le.trans hΛ
  linarith only [mul_le_mul_of_nonneg_right h' (add_nonneg hh hh)]
end Sound

end DM
end

-- Marks
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound

variable {D P S : Finset ℕ} {n d N M Q X : ℕ} {F : ℕ → ℝ} {f : ℕ → ℂ} {B L : ℝ}

def hits (D : Finset ℕ) (n : ℕ) := D.filter (fun p => p ∣ n)
def add (D : Finset ℕ) (F : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ d ∈ hits D n, (F d:ℂ)*f (n/d)

def two (D : Finset ℕ) (F : ℕ → ℝ) (f : ℕ → ℂ) :=
  add D F (add D F f)

lemma pos_div (hn : 0 < n) (hd : d ∣ n) : 0 < n/d :=
  Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)

lemma sum_multiples {A : Type*} [AddCommMonoid A] (hd : 0 < d) (N : ℕ)
    (f : ℕ → ℕ → A) :
    ∑ n ∈ Ioc 0 N with d ∣ n, f n (n/d) =
      ∑ b ∈ Ioc 0 (N/d), f (d*b) b := by
  refine sum_nbij' (fun n => n/d) (fun b => d*b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hh⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨pos_div (mem_Ioc.mp hn).1 hh,Nat.div_le_div_right (mem_Ioc.mp hn).2⟩
  · intro b hb
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd h1,
      (mul_comm d b).le.trans ((Nat.le_div_iff_mul_le hd).mp h2)⟩,dvd_mul_right _ _⟩
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ hd
  · intro n hn;rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

lemma sum_hits {A : Type*} [AddCommMonoid A] (hd : ∀ d ∈ D, 0 < d) (N : ℕ)
    (f : ℕ → ℕ → ℕ → A) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ hits D n, f n d (n/d) =
      ∑ d ∈ D, ∑ b ∈ Ioc 0 (N/d), f (d*b) d b := by
  simp only [hits,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d hh => ?_
  rw [← sum_filter]
  exact sum_multiples (hd d hh) N (fun n b => f n d b)

lemma add_test (hd : ∀ d ∈ D, 0 < d) (N : ℕ)
    (F : ℕ → ℝ) (f g : ℕ → ℂ) :
    ∑ n ∈ Ioc 0 N, add D F f n * g n =
      ∑ d ∈ D, (F d:ℂ) * ∑ b ∈ Ioc 0 (N/d), f b * g (d*b) := by
  simp only [add,sum_mul,mul_sum,mul_assoc]
  exact sum_hits hd N (fun n d b => (F d:ℂ)*(f b*g n))

lemma card (hn : 0 < n) (hp : ∀ p ∈ P, p.Prime) :
    ((hits P n).card:ℝ) ≤ 2*Real.log n := by
  have hs : hits P n ⊆ n.primeFactors := by
    intro p he; obtain ⟨h1,h2⟩ := mem_filter.mp he
    exact Nat.mem_primeFactors.mpr ⟨hp p h1,h2,hn.ne'⟩
  have ht : 2^n.primeFactors.card ≤ n :=
    (pow_card_le_prod _ (fun i => i) 2 (fun _ hi =>
      (Nat.mem_primeFactors.mp hi).1.two_le)).trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2^n.primeFactors.card)
    (show (2:ℝ)^n.primeFactors.card ≤ n by exact_mod_cast ht)
  rw [Real.log_pow] at hl
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (by
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) n.primeFactors.card])
end Mark

end DM
end

-- MarkRead
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound

variable {D P S : Finset ℕ} {n d N M Q X : ℕ} {F : ℕ → ℝ} {f : ℕ → ℂ} {B L : ℝ}

def Short (X : ℕ) (f : ℕ → ℂ) : Prop := ∀ n : ℕ, X < n → f n = 0

lemma Short.add (h : Short X f) (hd : ∀ d ∈ D, d*X ≤ N) (F : ℕ → ℝ) :
    Short N (add D F f) := by
  intro n hn
  refine sum_eq_zero fun d he => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp he
  have hh : X < n/d := by
    by_contra! hl
    exact hn.not_ge ((Nat.mul_div_cancel' h2).ge.trans ((Nat.mul_le_mul_left d hl).trans (hd _ h1)))
  rw [h _ hh,mul_zero]

lemma Short.read (h : Short X f) (hx : X ≤ N) (a : Sound) :
    read (Ioc 0 X) f a = read (Ioc 0 N) f a := by
  refine sum_subset (Ioc_subset_Ioc le_rfl hx) ?_
  intro n hn ho
  have hh := (mem_Ioc.mp hn).1
  have he : X < n := lt_of_not_ge (fun h2 => ho (mem_Ioc.mpr ⟨hh,h2⟩))
  rw [h _ he,zero_mul,zero_div]

lemma one_poly (h : Short X f) (hd : ∀ d ∈ D, 0 < d ∧ d*X ≤ N)
    (F : ℕ → ℝ) (a : Sound) :
    read (Ioc 0 N) (add D F f) a = poly D F a * read (Ioc 0 X) f a := by
  rw [Sound.read,Sound.poly,sum_mul]
  simp only [add,sum_mul,sum_div]
  refine (sum_hits (D:=D) (fun d he => (hd d he).1) N
    (fun n d b => (F d:ℂ)*f b*a.val n/n)).trans ?_
  apply sum_congr rfl
  intro d he
  obtain ⟨h1,h2⟩ := hd d he
  have hx : X ≤ N/d := (Nat.le_div_iff_mul_le h1).mpr ((mul_comm _ _).le.trans h2)
  rw [h.read hx,Sound.read,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [Sound.mul a h1 (mem_Ioc.mp hb).1,Nat.cast_mul]
  ring

lemma two_poly (h : Short X f) (hd : ∀ d ∈ D, 0 < d ∧ d*X ≤ M ∧ d*M ≤ N)
    (F : ℕ → ℝ) (a : Sound) :
    read (Ioc 0 N) (two D F f) a = poly D F a ^ 2 * read (Ioc 0 X) f a := by
  have hh := h.add (fun d he => (hd d he).2.1) F
  rw [two,one_poly hh (fun d he => ⟨(hd d he).1,(hd d he).2.2⟩),
    one_poly h (fun d he => ⟨(hd d he).1,(hd d he).2.1⟩),sq,mul_assoc]

lemma two_sub (D : Finset ℕ) (F : ℕ → ℝ) (g h : ℕ → ℂ) (n : ℕ) :
    two D F (fun b => g b-h b) n = two D F g n - two D F h n := by
  simp only [two,add,mul_sub,sum_sub_distrib]
end Mark

end DM
end

-- MarkSquare
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound

variable {D P S : Finset ℕ} {n d N M Q X : ℕ} {F : ℕ → ℝ} {f : ℕ → ℂ} {B L : ℝ}

lemma add_bound (hn : 0 < n) (hp : ∀ p ∈ P, p.Prime)
    (hf : ∀ p ∈ P, |F p| ≤ 4) (hb : 0 ≤ B)
    (hg : ∀ b, 0 < b → b ≤ n → ‖f b‖ ≤ B) :
    ‖add P F f n‖ ≤ 2*Real.log n*(4*B) := by
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (card hn hp) (by positivity : 0 ≤ 4*B)))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro p he
  obtain ⟨h1,h2⟩ := mem_filter.mp he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hf p h1) (hg _ (pos_div hn h2) (Nat.div_le_self _ _)) (norm_nonneg _) (by norm_num)

lemma abs_val (hn : 0 < n) (hp : ∀ p ∈ P, p.Prime)
    (hf : ∀ p ∈ P, |F p| ≤ 4) (f : ℕ → ℂ) :
    ‖add P F f n‖^2 ≤ 32*Real.log n * ∑ p ∈ hits P n, ‖f (n/p)‖^2 := by
  have h (p) (he : p ∈ hits P n) : ‖(F p:ℂ)*f (n/p)‖ ≤ 4*‖f (n/p)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf _ (mem_filter.mp he).1) (norm_nonneg _)
  have hh := sum_mul_sq_le_sq_mul_sq (hits P n) (fun _ => (4:ℝ)) (fun p => ‖f (n/p)‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le ..).trans (sum_le_sum h)) 2).trans
    (hh.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)))
  rw [sum_const,nsmul_eq_mul]
  linarith only [card hn hp]

lemma sqsum_nn (S : Finset ℕ) (g : ℕ → ℂ) : 0 ≤ sqsum S g :=
  sum_nonneg fun _ _ => by positivity

lemma inner (d : ℕ) (N : ℕ) (f : ℕ → ℂ) :
    ∑ b ∈ Ioc 0 (N/d), ‖f b‖^2 / ((d*b:ℕ):ℝ) ≤ (1/(d:ℝ))*sqsum (Ioc 0 N) f := by
  rw [Sound.sqsum,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc le_rfl (Nat.div_le_self N d)) (fun _ _ _ => by positivity))
  exact sum_le_sum fun _ _ => le_of_eq (by rw [Nat.cast_mul];ring)

def markCost (N : ℕ) (P : Finset ℕ) := 32*Real.log N*invs P

lemma second (hp : ∀ p ∈ P, p.Prime) (hf : ∀ p ∈ P, |F p| ≤ 4) (N : ℕ) (f : ℕ → ℂ) :
    sqsum (Ioc 0 N) (add P F f) ≤ markCost N P * sqsum (Ioc 0 N) f := by
  have hl := Real.log_natCast_nonneg N
  have hm (n) (hn : n ∈ Ioc 0 N) :
      ‖add P F f n‖^2/n ≤ 32*Real.log N * (∑ p ∈ hits P n, ‖f (n/p)‖^2/n) := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    have hk := Real.log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr h2)
    rw [← sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((abs_val h1 hp hf f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by norm_num)) (sum_nonneg fun _ _ => sq_nonneg _)))
      (Nat.cast_nonneg _)
  refine (sum_le_sum hm).trans ?_
  rw [← mul_sum,markCost,mul_assoc (32*Real.log N)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_hits (fun p hh => (hp p hh).pos) N (fun n _ b => ‖f b‖^2/n),
    Sound.invs,sum_mul]
  exact sum_le_sum fun p _ => inner p N f
end Mark

end DM
end

-- Exclude
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Exclude

variable {N k q m n : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}

def neu (q : ℕ) (χ : DirichletCharacter ℂ N) : DirichletCharacter ℂ (N*q^2) :=
  DirichletCharacter.changeLevel (dvd_mul_right _ _) χ

lemma neu_nat (q : ℕ) (χ : DirichletCharacter ℂ N) (n : ℕ) :
    neu q χ n = χ n * ((1:DirichletCharacter ℂ q) n)^2 := by
  by_cases h1 : n.Coprime N
  · by_cases h2 : n.Coprime q
    · have hu := h1.mul_right (h2.pow_right 2)
      rw [neu,Sound.lift_ch _ _ hu,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2 h2)]
      ring
    · have hn : ¬ n.Coprime (N*q^2) :=
        fun h => h2 (h.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _))
      rw [MulChar.apply_eq_zero_iff.mpr (mt ((ZMod.isUnit_iff_coprime _ _).mp) hn),
        MulChar.apply_eq_zero_iff.mpr (mt ((ZMod.isUnit_iff_coprime _ _).mp) h2)]
      ring
  · have hn : ¬ n.Coprime (N*q^2) := fun h => h1 (h.of_dvd_right (dvd_mul_right _ _))
    rw [MulChar.apply_eq_zero_iff.mpr (mt ((ZMod.isUnit_iff_coprime _ _).mp) hn),
      MulChar.apply_eq_zero_iff.mpr (mt ((ZMod.isUnit_iff_coprime _ _).mp) h1)]
    ring

lemma neu_int {u v w d : ℤ} (h : u*d-v*w=1) (hw : ((N*q^2 : ℕ) : ℤ) ∣ w)
    (χ : DirichletCharacter ℂ N) :
    twistNeb χ (1:DirichletCharacter ℂ q) d = neu q χ d := by
  obtain ⟨l,hl⟩ := hw
  have hc : IsCoprime d ((N*q^2 : ℕ) : ℤ) := by
    refine ⟨u,-v*l,?_⟩
    rw [hl] at h
    linear_combination h
  have he := char_unit (1:DirichletCharacter ℂ q) h
    (dvd_trans (by exact_mod_cast
      (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) N)) ⟨l,hl⟩)
  have hu : IsUnit (d:ZMod q) := MulChar.apply_ne_zero_iff.mp
    (show (1:DirichletCharacter ℂ q) d ≠ 0 from fun h0 => by rw [h0,norm_zero] at he;exact zero_ne_one he)
  rw [twistNeb,neb,neb,MulChar.one_apply hu,one_pow,mul_one,neu,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hc]

lemma psi_value (ψ : DirichletCharacter ℂ q) {r : ℕ} (hr : r ∈ (m.gcd n).divisors) :
    ψ m * ψ n = ψ r ^ 2 * ψ (m*n/r^2) := by
  have hd := (Nat.mem_divisors.mp hr).1
  have h0 : r^2 ∣ m*n := by
    rw [sq]
    exact mul_dvd_mul (dvd_trans hd (Nat.gcd_dvd_left _ _))
      (dvd_trans hd (Nat.gcd_dvd_right _ _))
  rw [← map_mul,← map_pow,← map_mul,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,
    Nat.mul_div_cancel' h0]
end Exclude

end DM
end

-- NewForm
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Exclude

variable {N k q m n : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}

def remove (q : ℕ) (a : ℕ → ℂ) := twist a (1:DirichletCharacter ℂ q)

theorem form (f : Form N k χ a) [NeZero q] : Form (N*q^2) k (neu q χ) (remove q a) := by
  obtain ⟨C,hc⟩ := form_bound f
  have he := hc.twist f.summ (1:DirichletCharacter ℂ q)
  refine ⟨Nat.mul_pos f.level (pow_pos (NeZero.pos q) _),f.weight,
    by simp [remove,twist,f.zero],by simp [remove,twist,f.one],
    Fourier.twist f.summ _,⟨_,he.pos,he.growth⟩,?_,?_⟩
  · intro u v w d h hw z hz
    rw [remove,twist_rule f _ u v w d h hw z hz,neu_int h hw]
  · intro m n hm hn
    let ψ : DirichletCharacter ℂ q := 1
    change a m*ψ m * (a n*ψ n) = _
    rw [mul_mul_mul_comm,f.hecke m n hm hn,sum_mul]
    apply sum_congr rfl
    intro r hr
    rw [neu_nat,psi_value ψ hr,remove,twist]
    unfold ψ
    ring

lemma value (a : ℕ → ℂ) (h : n.Coprime q) : remove q a n = a n := by
  rw [remove,twist,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h),mul_one]

lemma noncm (hq : 0 < q) (h : ¬CM a) : ¬CM (remove q a) := by
  rintro ⟨s,h1,φ,h2,h3,m,hm⟩
  refine h ⟨s,h1,φ,h2,h3,q+1+m,?_⟩
  intro p hp hpr
  have he := hm p (by omega) hpr
  rw [value a (hpr.coprime_iff_not_dvd.mpr
    (show ¬p ∣ q from fun h4 => by have := Nat.le_of_dvd hq h4;omega))] at he
  exact he

lemma wt_remove (k : ℕ) (a : ℕ → ℂ) (n q : ℕ) :
    wt k (remove q a) n = if n.Coprime q then wt k a n else 0 := by
  split
  next h => rw [wt,wt,normalized,normalized,value a h]
  next h =>
    have hz : (1:DirichletCharacter ℂ q) n = 0 :=
      MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp h)
    simp [remove,twist,wt,normalized,hz]

lemma stripped (k : ℕ) (a : ℕ → ℂ) {p J : ℕ} (hp : p.Prime) (j : ℕ)
    (he : 0 < j) :
    wt k (remove J.factorial a) (p^j) = if J < p then wt k a (p^j) else 0 := by
  have h : (p^j).Coprime J.factorial ↔ J < p := by
    rw [Nat.coprime_pow_left_iff he,hp.coprime_iff_not_dvd,
      Nat.Prime.dvd_factorial hp,not_le]
  simp only [wt_remove,h]
end Exclude

end DM
end
