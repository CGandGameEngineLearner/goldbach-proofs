import Conjectures.Goldbach.Ogp06ModelDivisor.Waves.Step
import Conjectures.Goldbach.Ogp06ModelDivisor.Waves.Restore

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

lemma chord (hz : ‖z‖ = 1) (n : ℕ) : ‖z^n - 1‖ ≤ n * ‖z-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,show z^n * z - 1 = z^n*(z-1)+(z^n-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,hz,one_pow,one_mul,Nat.cast_succ]
    linarith

lemma chord_pow (hz : ‖z‖ = 1) {a b : ℕ} (h : a ≤ b) :
    ‖z^b - z^a‖ ≤ ((b:ℝ)-a) * ‖z-1‖ := by
  rw [show z^b - z^a = z^a*(z^(b-a)-1) by
    rw [mul_sub,← pow_add,Nat.add_sub_of_le h,mul_one],norm_mul,norm_pow,hz,one_pow,one_mul,
    ← Nat.cast_sub h]
  exact chord hz _

lemma chord_pair (hz : ‖z‖ = 1) (a b : ℕ) :
    1 - ((a:ℝ)-b)^2 * (1-z.re) ≤ (z^a * conj (z^b)).re := by
  have he : ‖z^a-z^b‖ ≤ |(a:ℝ)-b| * ‖z-1‖ := by
    rcases le_total a b with h|h
    · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      exact chord_pow hz h
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    exact chord_pow hz h
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,sq_abs,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub,Complex.normSq_sub] at hh
  simp only [Complex.normSq_eq_norm_sq,norm_pow,hz,one_pow,norm_one,map_one,mul_one] at hh
  linarith

def lobe (z : ℂ) := ‖∑ j ∈ range 6, z^j‖^2

lemma lobe_expand (z : ℂ) :
    lobe z = ∑ a ∈ range 6, ∑ b ∈ range 6, (z^a * conj (z^b)).re := by
  rw [lobe,← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
    map_sum,sum_mul_sum]
  simp only [Complex.re_sum]

lemma lobe_lb (hz : ‖z‖ = 1) : 36 - 210 * (1-z.re) ≤ lobe z := by
  rw [lobe_expand]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ =>
    sum_le_sum fun b _ => chord_pair hz a b)
  simp only [sum_sub_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul]
  norm_num [sum_range_succ]

lemma lobe_compare (hz : ‖z‖ = 1) (hx : 0 ≤ x) (hy : x ≤ 4) :
    36*x - 4*lobe z ≤ 210*x*(1-z.re) := by
  have hb : 0 ≤ lobe z := sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left (lobe_lb hz) hx,mul_le_mul_of_nonneg_right hy hb]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

def Flat (S : Finset ℕ) (f : ℕ → ℂ) : Prop :=
  (∀ p ∈ S, ‖f p‖ = 1) ∧
  ∀ j : ℕ, 0 < j → j < 6 → ‖∑ p ∈ S, f p ^ j / p‖ ≤ 1

lemma pow_gap_re (hz : ‖z‖ = 1) (h : b ≤ a) : (z^a * conj (z^b)).re = (z^(a-b)).re := by
  have h₁ : ‖z^b‖ = 1 := by rw [norm_pow,hz,one_pow]
  rw [show z^a = z^(a-b)*z^b by rw [← pow_add,Nat.sub_add_cancel h],
    mul_assoc,times_conj h₁,mul_one]

lemma Flat.off (h : Flat S f) (ha : a ∈ range 6) (hb : b ∈ range 6) (hne : a ≠ b) :
    ∑ p ∈ S, (f p ^ a * conj (f p ^ b)).re / p ≤ 1 := by
  suffices ∀ a b : ℕ, a ∈ range 6 → b < a →
      ∑ p ∈ S, (f p ^ a * conj (f p ^ b)).re / p ≤ 1 by
    rcases lt_or_gt_of_ne hne with h₁|h₁
    · refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) (this b a hb h₁)
      rw [← Complex.conj_re (f p ^ a * _),map_mul,starRingEnd_self_apply,mul_comm]
    exact this a b ha h₁
  intro a b ha hb
  have h₁ := h.2 (a-b) (by omega) (by have := mem_range.mp ha;omega)
  refine le_trans (le_of_eq ?_) ((Complex.re_le_norm _).trans h₁)
  rw [Complex.re_sum]
  exact sum_congr rfl fun p hp => by
    rw [pow_gap_re (h.1 p hp) hb.le,← Complex.ofReal_natCast,Complex.div_ofReal_re]

lemma Flat.pair (h : Flat S f) (ha : a ∈ range 6) (hb : b ∈ range 6) :
    (∑ p ∈ S, (f p ^ a * conj (f p ^ b)).re / p) ≤
      (if a=b then Pairs.mass S else 0) + 1 := by
  by_cases he : a=b
  · subst b
    rw [ite_eq_left rfl]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right zero_le_one)
    exact sum_congr rfl fun p hp => by
      rw [pow_gap_re (h.1 p hp) le_rfl,Nat.sub_self,pow_zero,Complex.one_re]
  rw [ite_eq_right he,zero_add]
  exact h.off ha hb he

lemma Flat.lobe (h : Flat S f) :
    ∑ p ∈ S, Spectrum.lobe (f p) / p ≤ 6 * Pairs.mass S + 36 := by
  simp only [lobe_expand,sum_div]
  rw [sum_comm]
  conv_lhs => enter [2,a];rw [sum_comm]
  refine le_trans (sum_le_sum fun a ha => sum_le_sum fun b hb => h.pair ha hb) ?_
  simp [sum_add_distrib,sum_ite_eq,card_range,nsmul_eq_mul]
  norm_num [sum_range_succ]
  <;> linarith

lemma tw_pow (χ : DirichletCharacter ℂ Q) (hn : 0 < n) (t : ℝ) (hj : 0 < j) :
    tw χ t n ^ j = tw (χ ^ j) (j*t) n := by
  rw [tw,tw,mul_pow,MulChar.pow_apply' _ hj.ne',phase_exp hn,phase_exp hn,
    ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma flat_high (h : High H 1) (hH : 4 ≤ H) (hl : 1 ≤ log H) (hz : ‖z‖ = 1)
    (hq : 0 < Q) (hq' : (Q:ℝ) ≤ exp x) (χ : DirichletCharacter ℂ Q)
    (hr : region H x y) (ht : |t| ≤ 2*(H:ℝ)^2) (ht' : log H ^ (6:ℝ) ≤ |t|) :
    Flat (arena x y) (fun p => z * tw χ t p) := by
  have hqH := Nat.cast_le.mp (hq'.trans ((Real.exp_le_exp.mpr hr.2.1).trans hr.2.2))
  refine ⟨fun p hp => ?_,fun j hj hj' => ?_⟩
  · rw [norm_mul,hz,one_mul]
    exact unit_tw _ (arena_coprime hp hq hq') (arena_mem.mp hp).1.pos _
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : (j:ℝ) ≤ 6 := by exact_mod_cast hj'.le
  have h₃ : (4:ℝ) ≤ H := by exact_mod_cast hH
  have ht₁ : |(j:ℝ)*t| ≤ (H:ℝ)^4 := by
    rw [abs_mul,abs_of_pos (Nat.cast_pos.mpr hj)]
    refine (mul_le_mul h₂ ht (abs_nonneg _) (by norm_num)).trans ?_
    have hh : (12:ℝ) ≤ (H:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (H:ℝ))]
  have ht₂ : log H ^ ((1:ℝ)+5) ≤ |(j:ℝ)*t| := by
    rw [abs_mul,abs_of_pos (Nat.cast_pos.mpr hj),show (1:ℝ)+5=6 by norm_num]
    exact ht'.trans (le_mul_of_one_le_left (abs_nonneg _) h₁)
  have hu := (h.cancel x y hr Q hq hqH (χ^j) _ ht₁ (.inr ht₂)).2
  have he (p : ℕ) (hp : p ∈ arena x y) :
      (z * tw χ t p)^j / (p:ℂ) = z^j * (tw (χ^j) (j*t) p / p) := by
    rw [mul_pow,tw_pow χ (arena_mem.mp hp).1.pos t hj,mul_div_assoc]
  rw [sum_congr rfl he,← mul_sum,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact hu.trans (by rw [Real.rpow_neg_one];exact inv_le_one_of_one_le₀ hl)

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

def chordCost (W : ℕ → ℝ) (S : Finset ℕ) (f : ℕ → ℂ) :=
  ∑ p ∈ S, W p / p * (1-(f p).re)

def costSq (W : ℕ → ℝ) (S : Finset ℕ) := ∑ p ∈ S, (W p / p)^2

def tap (W : ℕ → ℝ) (f : ℕ → ℂ) (p : ℕ) := ((W p / p : ℝ):ℂ) * f p

def block (W : ℕ → ℝ) (S : Finset ℕ) (f : ℕ → ℂ) :=
  ∏ p ∈ S, (1 + tap W f p)

lemma tap_norm (hw : Weight W) (hf : ‖f p‖ = 1) : ‖tap W f p‖ = W p / p := by
  rw [tap,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hw.pos p) (Nat.cast_nonneg _)),hf,mul_one]

lemma Flat.cost (h : Flat S f) (hw : Weight W) (hp : ∀ p ∈ S, W p ≤ 4) :
    36 * unionMass W S - 4 * (6 * Pairs.mass S + 36) ≤ 210 * chordCost W S f := by
  refine le_trans (sub_le_sub (le_refl _) (mul_le_mul_of_nonneg_left h.lobe
    (by norm_num : (0:ℝ) ≤ 4))) ?_
  rw [unionMass,chordCost,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hP => ?_
  have he := div_le_div_of_nonneg_right (lobe_compare (h.1 p hP) (hw.pos p)
    (hp p hP)) (Nat.cast_nonneg p (α:=ℝ))
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

lemma cost_save (h : Flat S f) (hw : Weight W) (hp : ∀ p ∈ S, W p ≤ 4)
    (h₁ : (409/1000:ℝ)*Y ≤ unionMass W S) (h₂ : Pairs.mass S ≤ (411/1000:ℝ)*Y)
    (h₃ : 1000 ≤ Y) :
    (22/1000:ℝ)*Y ≤ chordCost W S f := by
  linarith only [h.cost hw hp,h₁,h₂,h₃]

lemma term_exp (z : ℂ) : ‖1 + z‖ ≤ exp (z.re + ‖z‖^2/2) := by
  have he := Real.add_one_le_exp (2 * (z.re + ‖z‖^2/2))
  rw [two_mul,Real.exp_add,← sq] at he
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_one,one_mul,
    Complex.conj_re,Complex.normSq_eq_norm_sq]
  linarith only [he]

lemma block_bound (hw : Weight W) (hu : ∀ p ∈ S, ‖f p‖ = 1) :
    ‖block W S f‖ ≤ exp (unionMass W S - chordCost W S f + costSq W S/2) := by
  rw [block,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => term_exp _)).trans_eq ?_
  rw [← Real.exp_sum,unionMass,chordCost,costSq,← sum_sub_distrib,sum_div,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun p hp => by
    rw [tap_norm hw (hu p hp),tap,Complex.re_ofReal_mul]
    ring

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

lemma exp_approx (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) :
    ‖(∏ p ∈ S, (1+f p)) - Complex.exp (∑ p ∈ S, f p)‖ ≤
      exp (∑ p ∈ S, ‖f p‖) * ∑ p ∈ S, ‖f p‖^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have ht := ih fun _ h => hf _ (mem_insert_of_mem h)
    have hn := hf p (mem_insert_self _ _)
    have hv : ‖1+f p - Complex.exp (f p)‖ ≤ ‖f p‖^2 := by
      rw [norm_sub_rev,← sub_sub]
      exact Complex.norm_exp_sub_one_sub_id_le hn
    have hu : ‖1+f p‖ ≤ exp ‖f p‖ := by
      exact (norm_add_le _ _).trans (by rw [norm_one,add_comm];exact Real.add_one_le_exp _)
    have he : ‖Complex.exp (∑ p ∈ S, f p)‖ ≤ exp (∑ p ∈ S, ‖f p‖) := by
      rw [Complex.norm_exp,Real.exp_le_exp]
      exact (Complex.re_le_norm _).trans (norm_sum_le _ _)
    simp only [prod_insert hp,sum_insert hp,Complex.exp_add,Real.exp_add]
    rw [show ∀ a b c d : ℂ, a*b-c*d=a*(b-d)+(a-c)*d by intros;ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul hu ht (norm_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul hv he (norm_nonneg _) (sq_nonneg _))).trans ?_
    have h₁ := Real.one_le_exp (norm_nonneg (f p))
    rw [mul_add,add_comm]
    apply add_le_add
    · exact (le_mul_of_one_le_left (by positivity) h₁).trans_eq (by ring)
    exact le_of_eq (by ring)

lemma exp_second (h : ‖z‖ ≤ X) :
    ‖Complex.exp z - 1 - z‖ ≤ exp X * (3 * ‖z‖^2) := by
  have ht := Real.one_le_exp ((norm_nonneg _).trans h)
  rcases le_or_gt ‖z‖ 1 with hl|hl
  · exact (Complex.norm_exp_sub_one_sub_id_le hl).trans (le_trans (by
      linarith [sq_nonneg ‖z‖] : ‖z‖^2 ≤ 3*‖z‖^2) (le_mul_of_one_le_left (by positivity) ht))
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [Complex.norm_exp,norm_one]
  have hv := Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans h)
  have h₁ := le_self_pow₀ hl.le (by decide : 2 ≠ 0)
  have h₂ := le_mul_of_one_le_left (sq_nonneg ‖z‖) ht
  have h₃ := le_mul_of_one_le_right (Real.exp_pos X).le (hl.le.trans h₁)
  linarith only [hv,h₁,h₂,h₃,ht]

lemma product_rest (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) :
    ‖(∏ p ∈ S, (1+f p)) - 1 - ∑ p ∈ S, f p‖ ≤ exp (∑ p ∈ S, ‖f p‖) *
      ((∑ p ∈ S, ‖f p‖^2) + 3*‖∑ p ∈ S, f p‖^2) := by
  rw [mul_add]
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans
    (add_le_add (exp_approx hf) (exp_second (norm_sum_le S f))))
  congr 1
  ring

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

lemma root_pow (M m j : ℕ) :
    DeltaShift.phase M m ^ j = DeltaShift.phase M ((j:ℤ)*m) := by
  induction j with
  | zero => simp [DeltaShift.phase_zero]
  | succ j ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,DeltaShift.phase_add]

lemma root_sum (hm : 0 < M) (ha : a < M) (hb : b < M) :
    (∑ m ∈ range M, DeltaShift.phase M m ^ a * conj (DeltaShift.phase M m ^ b)) =
      if b=a then (M:ℂ) else 0 := by
  simp only [root_pow,← DeltaShift.phase_neg,← DeltaShift.phase_add,← sub_eq_add_neg,
    ← sub_mul]
  simp only [DeltaShift.orthogonality hm,diff_range hb ha]

variable {ι : Type*} {R₀ : Finset ι} {cnt : ι → ℕ} {val : ι → ℂ}

lemma one_degree (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ i ∈ R₀, val i * z^(cnt i)‖ ≤ B) (b : ℕ) :
    ‖∑ i ∈ R₀, if b=cnt i then val i else 0‖ ≤ B := by
  let M := max b (R₀.sup cnt)+1
  have hm : 0 < M := by unfold M;omega
  have hb : b < M := Nat.lt_succ_of_le (le_max_left _ _)
  have hh (i : ι) (hi : i ∈ R₀) : cnt i < M :=
    Nat.lt_succ_of_le ((le_sup (f:=cnt) hi).trans (le_max_right _ _))
  have he : (∑ i ∈ R₀, if b=cnt i then val i else 0) * M =
      ∑ m ∈ range M, (∑ i ∈ R₀, val i * DeltaShift.phase M m ^ cnt i) *
        conj (DeltaShift.phase M m ^ b) := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm (s:=range M)]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum,root_sum hm (hh i hi) hb]
    split <;> simp
  apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ) by positivity)
  rw [← Complex.norm_natCast M,← norm_mul,he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B ?_).trans_eq ?_)
  · intro m _
    rw [norm_mul,Complex.norm_conj,norm_pow,DeltaShift.phase_norm,one_pow,mul_one]
    exact h _ (DeltaShift.phase_norm M m)
  rw [card_range,nsmul_eq_mul,Complex.norm_natCast,mul_comm]

lemma low_degree (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ i ∈ R₀, val i * z^(cnt i)‖ ≤ B) (k : ℕ) :
    ‖∑ i ∈ R₀ with cnt i ≤ k, val i‖ ≤ ((k:ℝ)+1)*B := by
  have he (i : ι) : (if cnt i ≤ k then val i else 0) =
      ∑ b ∈ range (k+1), if b=cnt i then val i else 0 := by
    simp
  rw [sum_filter]
  simp_rw [he]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun b _ => one_degree h b)).trans_eq ?_)
  rw [nsmul_eq_mul,card_range,Nat.cast_succ]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

abbrev Bundle := Finset ℕ × Finset ℕ

variable {b₁ b₂ : Bundle}

def choices (S I : Finset ℕ) := S.powerset ×ˢ (I.powerset.filter fun B => 2 ≤ B.card)
def combine (b : Bundle) := b.1 ∪ b.2
def num (b : Bundle) := ∏ p ∈ combine b, p
def portion (S I : Finset ℕ) (k : ℕ) :=
  ((choices S I).filter fun b => (combine b).card ≤ k).image num

lemma member : b₁ ∈ choices S I ↔ b₁.1 ⊆ S ∧ b₁.2 ⊆ I ∧ 2 ≤ b₁.2.card := by
  simp [choices]

lemma combine_sub (h : b₁ ∈ choices S I) : combine b₁ ⊆ S ∪ I :=
  union_subset_union (member.mp h).1 (member.mp h).2.1

lemma combine_disjoint (h : b₁ ∈ choices S I) (hd : Disjoint S I) : Disjoint b₁.1 b₁.2 :=
  Disjoint.mono (member.mp h).1 (member.mp h).2.1 hd

lemma unpack (h : b₁ ∈ choices S I) (hd : Disjoint S I) :
    (combine b₁ ∩ S, combine b₁ ∩ I) = b₁ := by
  obtain ⟨h₁,h₂,-⟩ := member.mp h
  refine Prod.ext ?_ ?_ <;> dsimp only [combine] <;> ext p <;> simp only [mem_inter,mem_union]
  · exact ⟨fun ⟨ha,hb⟩ => ha.resolve_right (fun hc => disjoint_left.mp hd hb (h₂ hc)),
      fun ha => ⟨.inl ha,h₁ ha⟩⟩
  · exact ⟨fun ⟨ha,hb⟩ => ha.resolve_left (fun hc => disjoint_left.mp hd (h₁ hc) hb),
      fun ha => ⟨.inr ha,h₂ ha⟩⟩

lemma num_primes (hs : PrimeSet (S ∪ I)) (h : b₁ ∈ choices S I) :
    (num b₁).primeFactors = combine b₁ :=
  Nat.primeFactors_prod (hs.sub (combine_sub h))

lemma num_inj (hs : PrimeSet (S ∪ I)) (hd : Disjoint S I)
    (h : b₁ ∈ choices S I) (h' : b₂ ∈ choices S I) (he : num b₁ = num b₂) : b₁ = b₂ := by
  have hc : combine b₁ = combine b₂ := by rw [← num_primes hs h,he,num_primes hs h']
  exact (unpack h hd).symm.trans (by rw [hc,unpack h' hd])

lemma portion_mem (hs : PrimeSet (S ∪ I)) (hd : Disjoint S I) :
    n ∈ portion S I k ↔ Squarefree n ∧ n.primeFactors ⊆ S ∪ I ∧
      2 ≤ (n.primeFactors ∩ I).card ∧ n.primeFactors.card ≤ k := by
  constructor
  · intro hn
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    obtain ⟨hb,hk⟩ := mem_filter.mp hb
    have he := num_primes hs hb
    have hv := Nat.squarefree_prod_primeFactors (num b)
    rw [he] at hv ⊢
    have hw : combine b ∩ I = b.2 := congrArg Prod.snd (unpack hb hd)
    rw [hw]
    exact ⟨hv,combine_sub hb,(member.mp hb).2.2,hk⟩
  rintro ⟨hn,h₁,h₂,h₃⟩
  let b := (n.primeFactors ∩ S, n.primeFactors ∩ I)
  have he : combine b = n.primeFactors := by
    dsimp only [combine,b]
    rw [← inter_union_distrib_left,inter_eq_left.mpr h₁]
  refine mem_image.mpr ⟨b,mem_filter.mpr ⟨member.mpr ⟨inter_subset_right,
    inter_subset_right,h₂⟩,by rw [he];exact h₃⟩,?_⟩
  rw [num,he,Nat.prod_primeFactors_of_squarefree hn]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {b₁ b₂ : Bundle}

lemma weight_prod (hw : Weight W) (hs : PrimeSet S) :
    W (∏ p ∈ S,p) = ∏ p ∈ S,W p := by
  induction S using Finset.induction_on with
  | empty => simp [hw.one]
  | @insert p S hp ih =>
    have h₁ := hs p (mem_insert_self _ _)
    have h₂ := hs.sub (subset_insert p S)
    have hc : p.Coprime (∏ q ∈ S,q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes h₁ (h₂ q hq)).mpr (by rintro rfl;contradiction)
    rw [prod_insert hp,hw.mul _ _ hc,ih h₂,prod_insert hp]

lemma val_prod (a : Mode) (S : Finset ℕ) (T : ℝ) :
    a.val T (∏ p ∈ S,p) = ∏ p ∈ S,a.val T p := by
  induction S using Finset.induction_on with
  | empty => simp [Mode.val,tw,phase]
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,← ih]
    exact tw_mul _ _ _ _

lemma tap_prod (hw : Weight W) (hs : PrimeSet S) (a : Mode) (z : ℂ) (T : ℝ) :
    tap W (a.val T) (∏ p ∈ S,p) * z ^ S.card = ∏ p ∈ S,tap W (fun q => z*a.val T q) p := by
  simp only [tap,weight_prod hw hs,val_prod,Nat.cast_prod,← prod_div_distrib,
    Complex.ofReal_prod,prod_mul_distrib,prod_const]
  ring

lemma powers_tail (f : ℕ → ℂ) (I : Finset ℕ) :
    (∑ B ∈ I.powerset with 2 ≤ B.card, ∏ p ∈ B,f p) =
    (∏ p ∈ I, (1+f p)) - 1 - ∑ p ∈ I,f p := by
  have ht (B : Finset ℕ) : (∏ p ∈ B,f p) =
      (if 2 ≤ B.card then ∏ p ∈ B,f p else 0) +
      (if B.card = 0 then ∏ p ∈ B,f p else 0) +
      (if B.card = 1 then ∏ p ∈ B,f p else 0) := by
    split_ifs <;> first | omega | simp
  rw [prod_one_add,sum_congr rfl (fun B (_ : B ∈ I.powerset) => ht B)]
  simp only [sum_add_distrib,← sum_filter,← powersetCard_eq_filter,powersetCard_zero,
    powersetCard_one,sum_map,sum_singleton,prod_empty,Function.Embedding.coeFn_mk,
    prod_singleton]
  ring

lemma factor_full (hw : Weight W) (hs : PrimeSet (S ∪ I)) (hd : Disjoint S I)
    (a : Mode) (T : ℝ) (z : ℂ) :
    (∑ b ∈ choices S I,tap W (a.val T) (num b) * z^(combine b).card) =
    block W S (fun q => z*a.val T q) * (block W I (fun q => z*a.val T q) - 1 -
      ∑ p ∈ I,tap W (fun q => z*a.val T q) p) := by
  rw [block,block,← powers_tail,prod_one_add,sum_mul_sum,← sum_product']
  refine sum_congr rfl fun b hb => ?_
  rw [num,tap_prod hw (hs.sub (combine_sub hb)),combine,prod_union (combine_disjoint hb hd)]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {b₁ b₂ : Bundle}

lemma tail_bound (hw : Weight W) (hu : ∀ p ∈ I, ‖a₁.val T p‖ = 1)
    (hc : ∀ p ∈ I, W p / p ≤ 1) (hz : ‖z‖ = 1) :
    ‖block W I (fun q => z*a₁.val T q) - 1 - ∑ p ∈ I,tap W (fun q => z*a₁.val T q) p‖ ≤
    exp (unionMass W I) * (costSq W I + 3*‖beat W I T a₁‖^2) := by
  let f := tap W (fun q => z*a₁.val T q)
  have hf (p : ℕ) (hp : p ∈ I) : ‖f p‖ = W p/p :=
    tap_norm hw (by rw [norm_mul,hz,hu p hp,one_mul])
  have hs : (∑ p ∈ I,f p) = z * beat W I T a₁ := by
    rw [beat,mul_sum]
    exact sum_congr rfl fun p _ => by simp only [f,tap];ring
  refine (product_rest (f:=f) (S:=I) (fun p hp => (hf p hp).le.trans (hc p hp))).trans_eq ?_
  rw [sum_congr rfl hf,sum_congr rfl (fun p hp => congrArg (fun x : ℝ => x^2) (hf p hp)),
    hs,norm_mul,hz,one_mul]
  rfl

lemma cap_bound (hw : Weight W) (hs : PrimeSet (S ∪ I)) (hd : Disjoint S I)
    (hu : ∀ p ∈ I, ‖a₁.val T p‖ = 1) (hc : ∀ p ∈ I, W p / p ≤ 1)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → Flat S (fun q => z*a₁.val T q))
    (hp : ∀ p ∈ S, W p ≤ 4) (h₁ : (409/1000:ℝ)*Y ≤ unionMass W S)
    (h₂ : Pairs.mass S ≤ (411/1000:ℝ)*Y) (h₃ : 1000 ≤ Y) (k : ℕ) :
    ‖beat W (portion S I k) T a₁‖ ≤ ((k:ℝ)+1) *
      (exp (unionMass W S + unionMass W I - 22/1000*Y + costSq W S/2) *
      (costSq W I + 3*‖beat W I T a₁‖^2)) := by
  have hi : Set.InjOn num ↑((choices S I).filter fun b => (combine b).card ≤ k) :=
    fun _ hb _ hb' he => num_inj hs hd (mem_filter.mp hb).1 (mem_filter.mp hb').1 he
  rw [beat,portion,sum_image hi]
  refine low_degree (val:=fun b => tap W (a₁.val T) (num b))
    (cnt:=fun b => (combine b).card) ?_ _
  intro z hz
  rw [factor_full hw hs hd,norm_mul]
  have hh := hf z hz
  refine (mul_le_mul (block_bound hw hh.1) (tail_bound hw hu hc hz) (norm_nonneg _)
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add]
  have hi' : 0 ≤ costSq W I := sum_nonneg fun _ _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [cost_save hh hw hp h₁ h₂ h₃]

end OGP.Spectrum
end
end
