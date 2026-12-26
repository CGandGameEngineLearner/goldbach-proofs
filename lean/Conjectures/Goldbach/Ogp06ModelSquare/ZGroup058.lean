import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup057

-- Faint
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

variable {e : ℕ → ℂ} {U : ℕ → ℝ} {B' : ℝ}

lemma shadow_bound (hw : PosMul W) (ht : ∀ p ∈ marks H, W p ≤ 4)
    (ha : |alpha (onRough W j) c H| ≤ Scale.pw grain H) (n : ℕ) :
    ‖(shadow W j c H n:ℂ)‖ ≤ (4*Scale.pw grain H) * front W (root H) n *
      (hits (marks H) n).card := by
  have hp := tag_bound hw ht n
  have hu := (front_mul hw (root H)).nn n
  rw [Complex.norm_real,Real.norm_eq_abs,shadow,shell,abs_mul,abs_of_nonneg (mul_nonneg hu hp.1)]
  exact (mul_le_mul ha (mul_le_mul_of_nonneg_left hp.2 hu) (mul_nonneg hu hp.1)
    (pw_pos _ _).le).trans_eq (by ring)

lemma routine.shadow (hw : Tame J κ Z W) (ht : ∀ p ∈ marks H, W p ≤ 4)
    (ha : |alpha (onRough W j) c H| ≤ Scale.pw grain H) (ho : 72*Z*Scale.pw grain H ≤ Scale.pw 1 H) :
    routine J κ H (fun n => (Twin.shadow W j c H n:ℂ)) := by
  have hz : 0 ≤ Z := zero_le_one.trans hw.base
  have he := (mul_le_mul_of_nonneg_right (show 4*Z ≤ 72*Z by linarith) (pw_pos grain H).le).trans ho
  refine routine.of_le (by decide : 1 ≤ 12) he (fun n hn => ?_)
  refine (shadow_bound hw.toPosMul ht ha n).trans ?_
  have hu : front W (root H) n ≤ Z * major J κ n :=
    hw.dvd hn (part_dvd (small_primes _) _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num)
    (pw_pos grain H).le)) (hits_tau hn (marks_prime H)) (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (pw_pos grain H).le)
      (mul_nonneg hz (major_nn _ _ _)))).trans_eq ?_
  ring

lemma compare_spent (hf : Dom V f) (hp : 0 ≤ B') (hu : ∀ n, 0 ≤ U n)
    (hs : spentBy V H l S U A) (he : ∀ n ∈ S, ‖g n‖ ≤ B' * U n) :
    ∑ n ∈ S, ‖g n * f (move l n)‖ ≤ B' * (H * Scale.pw A H) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hp)
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul (he n hn) (hf.bd _) (norm_nonneg _) (mul_nonneg hp (hu n))

lemma compare_exact (hf : Dom V f) (hu : ∀ n, 0 ≤ U n) (hs : spentBy V H l S U A) :
    ∑ n ∈ S, ‖(U n:ℂ) * f (move l n)‖ ≤ H * Scale.pw A H := by
  refine le_trans (sum_le_sum (fun n _ => ?_)) hs
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu _)]
  exact mul_le_mul_of_nonneg_left (hf.bd _) (hu _)

lemma shadow_simple (h : SoundPair J l x y u H n) (hw : PosMul W)
    (ht : ∀ p ∈ marks H, W p ≤ 4) (hn : 0 < n)
    (ha : |alpha (onRough W j) c H| ≤ Scale.pw grain H) :
    ‖(shadow W j c H n:ℂ)‖ ≤ (4*Scale.pw (2*grain) H)*front W (root H) n := by
  have he := (hits_omega (marks_prime H) hn).trans h.left.count
  refine (shadow_bound hw ht ha n).trans ?_
  have hp := (front_mul hw (root H)).nn n
  have hg := pw_pos grain H
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (4*Scale.pw grain H) * front W (root H) n)).trans_eq ?_
  rw [two_mul,pw_add]
  ring
end Twin

end DM
end

-- Payroll
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

variable {U : ℕ → ℝ} {e : ℕ → ℂ}

def pay (H : ℕ) := (H:ℝ) * Scale.pw (-(59/10000)) H

lemma pay_nn (H : ℕ) : 0 ≤ pay H := mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le

lemma pay_bound (hh : 0 ≤ ll H) (he : A ≤ -(59/10000)) : H * Scale.pw A H ≤ pay H :=
  mul_le_mul_of_nonneg_left (pw_mono hh he) (Nat.cast_nonneg _)

lemma pay_mul (hh : 0 ≤ ll H) (he : A + B ≤ -(59/10000)) :
    Scale.pw A H * (H * Scale.pw B H) ≤ pay H := by
  rw [mul_left_comm,← pw_add]
  exact pay_bound hh he

lemma pay_4 (hh : 0 ≤ ll H) (h4 : 4 ≤ Scale.pw grain H) (he : grain + A + B ≤ -(59/10000)) :
    (4*Scale.pw A H) * (H * Scale.pw B H) ≤ pay H := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (pw_pos _ _).le)
    (mul_nonneg (Nat.cast_nonneg H) (pw_pos B H).le)).trans ?_
  rw [← pw_add]
  exact pay_mul hh he

lemma dust_bill (hl : Ledger W V J l x y u H i) (hs : SetOK J l x y u H S)
    (hw : PosMul W) (hj : J ≤ root H) (ht : ∀ p ∈ marks H, W p ≤ 4)
    (hh : 0 ≤ ll H) (h4 : 4 ≤ Scale.pw grain H) (he : ∀ n, ‖e n‖ ≤ saving H) (hf : Dom V f) :
    ∑ n ∈ S, ‖dust W H e n * f (move l n)‖ ≤ pay H := by
  have h1 : Allowed W J H (front W (root H)) := Or.inr ⟨root H,hj,le_rfl,rfl⟩
  have hp := hl.both S hs _ h1
  refine le_trans (compare_spent hf (B':=4*Scale.pw (grain+(-1/100)) H)
    (mul_nonneg (by norm_num) (pw_pos _ _).le) (h1.nn hw) hp ?_)
    (pay_4 hh h4 (by norm_num [grain]))
  intro n hn
  refine (dust_bound (hs.good n hn) hw ht hh (hs.range.left hn) he).trans_eq ?_
  rw [saving,pw_add]
  ring

lemma shadow_bill (hw : PosMul W) (ht : ∀ p ∈ marks H, W p ≤ 4)
    (hh : 0 ≤ ll H) (h4 : 4 ≤ Scale.pw grain H)
    (ha : |alpha (onRough W j) c H| ≤ Scale.pw grain H) (hf : Dom V f)
    (hs : SetOK J l x y u H S) (hp : spentBy V H l S (front W (root H)) (-(2/100))) :
    ∑ n ∈ S, ‖(shadow W j c H n:ℂ) * f (move l n)‖ ≤ pay H :=
  (compare_spent hf (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (pw_pos (2*grain) H).le)
    (front_mul hw (root H)).nn hp (fun n hn =>
      shadow_simple (hs.good n hn) hw ht (hs.range.left hn) ha)).trans
    (pay_4 hh h4 (by norm_num [grain]))

lemma exact_bill (hh : 0 ≤ ll H) (hf : Dom V f) (hw : PosMul U)
    (hp : spentBy V H l S U (-(2/100))) :
    ∑ n ∈ S, ‖(U n:ℂ)*f (move l n)‖ ≤ pay H :=
  (compare_exact hf hw.nn hp).trans (pay_bound hh (by norm_num))
end Twin

end DM
end

-- Accounts
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

variable {e : ℕ → ℂ}

structure Account (W V : ℕ → ℝ) (J j : ℕ) (κ Z c : ℝ) (l : ℤ) (x y u : ℝ) (H i : ℕ) :
    Prop where
  first : Tame J κ Z W
  second : Tame J κ Z V
  ll : 0 ≤ Scale.ll H
  mark : ∀ p ∈ marks H, W p ≤ 4
  root : J ≤ Scale.root H
  root' : j ≤ Scale.root H
  mild : |alpha (onRough W j) c H| ≤ Scale.pw grain H
  head : 72*Z*Scale.pw grain H ≤ Scale.pw 1 H
  hz : Z ≤ Scale.pw 1 H
  hz' : Z ≤ Scale.pw x H
  four : 4 ≤ Scale.pw grain H
  ledger : Ledger W V J l x y u H i
  tail : ∀ S, scope H l S → (∀ n ∈ S, ¬SoundPair J l x y u H n) → light J κ l H S
  look : ∀ n, SoundPair J l x y u H n → 2*n ≤ H →
    ∀ p ∈ hits (marks H) (crumb H n), useAt H (crumb H n/p)
  log : (H:ℝ)/Real.log H ≤ pay H

lemma accounts (hw : Tame J κ Z W) (hv : Tame J κ Z V) (hb : Base j (onRough W j) c)
    (h : Control J κ l x y u) (hl : l ≠ 0) (i : ℕ) :
    ∀ᶠ H : ℕ in atTop, Account W V J j κ Z c l x y u H i := by
  have hx : 0 < x := by linarith [h.big]
  filter_upwards [grow_ll.nn,hw.mark_growth,(bottom_big origin).eventually_ge_atTop J,
    (bottom_big origin).eventually_ge_atTop j,hb.abs_alpha.le grain_pos,overhead hw.base,
    (pw_big zero_lt_one).eventually_ge_atTop Z,(pw_big hx).eventually_ge_atTop Z,
    (pw_big grain_pos).eventually_ge_atTop 4,ledger hw hv h hl i,h.tail,look_up x,
    tlog.eventually_gt_atTop 0] with H hh ht hj hj' ha ho hz hz' h4 hd he hh' hp
  refine ⟨hw,hv,hh,ht,hj,hj',ha,ho,hz,hz',h4,hd,he,hh' J l y u,?_⟩
  have hu := pay_bound hh (by norm_num : (-1:ℝ) ≤ -(59/10000))
  rwa [pw_neg,pw_one hp,mul_one_div] at hu

def delta (W : ℕ → ℝ) (j : ℕ) (c : ℝ) (H n : ℕ) : ℂ := W n - (shadow W j c H n:ℂ)

def gap (W : ℕ → ℝ) (j : ℕ) (c x : ℝ) (H : ℕ) (e : ℕ → ℂ) (n : ℕ) : ℂ :=
  delta W j c H n - bid W j c (3*x) H e n

lemma gap_eq (h : SoundPair J l x y u H n) (ha : Account W V J j κ Z c l x y u H i)
    (hn : 0 < n) (hs : 2*n ≤ H) (e : ℕ → ℂ) :
    gap W j c x H e n = (if (hits (marks H) n).card ≤ 2 then (W n:ℂ) else 0) + dust W H e n := by
  rw [gap,delta,bid_eq h ha.first ha.hz' ha.root' ha.ll hn (ha.look n h hs) c e]
  split <;> split <;> first | omega | ring
end Twin

end DM
end

-- BadCost
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

variable {e : ℕ → ℂ} {U : ℕ → ℝ}

def dotSum (S : Finset ℕ) (l : ℤ) (f g : ℕ → ℂ) :=
  ∑ n ∈ S, g n * f (move l n)

lemma dot_sub (S : Finset ℕ) (l : ℤ) (f g β : ℕ → ℂ) :
    dotSum S l f (fun n => g n - β n) = dotSum S l f g - dotSum S l f β := by
  simp only [dotSum,sub_mul,sum_sub_distrib]

lemma dot_piece (S : Finset ℕ) (l : ℤ) (f g : ℕ → ℂ) (E : ℕ → Prop) [DecidablePred E] :
    ‖dotSum S l f g‖ ≤ ‖dotSum (S.filter E) l f g‖ +
      ‖dotSum (S.filter fun n => ¬E n) l f g‖ := by
  unfold dotSum
  rw [← sum_filter_add_sum_filter_not S E]
  exact norm_add_le .. 

lemma dot_abs (S : Finset ℕ) (l : ℤ) (f g : ℕ → ℂ) :
    ‖dotSum S l f g‖ ≤ ∑ n ∈ S, ‖g n * f (move l n)‖ := norm_sum_le ..

lemma Account.bad (ha : Account W V J j κ Z c l x y u H i) (hf : Dom V f)
    (hs : scope H l S) (h : ∀ n ∈ S, ¬SoundPair J l x y u H n)
    (hg : routine J κ H g) : ‖dotSum S l f g‖ ≤ pay H :=
  (hg.tiny ha.second ha.hz hs (ha.tail S hs h) hf).trans (pay_bound ha.ll (by norm_num))

lemma Account.bad_delta (ha : Account W V J j κ Z c l x y u H i) (hf : Dom V f)
    (hs : scope H l S) (h : ∀ n ∈ S, ¬SoundPair J l x y u H n) :
    ‖dotSum S l f (delta W j c H)‖ ≤ 2 * pay H := by
  unfold delta;rw [dot_sub,two_mul]
  exact (norm_sub_le ..).trans (add_le_add
    (ha.bad hf hs h (routine.allowed ha.first ha.hz (Or.inl rfl)))
    (ha.bad hf hs h (routine.shadow ha.first ha.mark ha.mild ha.head)))

lemma Account.bad_gap (ha : Account W V J j κ Z c l x y u H i) (hf : Dom V f)
    (hs : scope H l S) (h : ∀ n ∈ S, ¬SoundPair J l x y u H n) (he : ∀ n, ‖e n‖ ≤ saving H) :
    ‖dotSum S l f (gap W j c x H e)‖ ≤ 3 * pay H := by
  unfold gap;rw [dot_sub]
  refine (norm_sub_le ..).trans ((add_le_add (ha.bad_delta hf hs h)
    (ha.bad hf hs h (routine.bid ha.first ha.root ha.mark ha.ll _ ha.mild ha.head he))).trans_eq ?_)
  ring

lemma Account.root_ok (ha : Account W V J j κ Z c l x y u H i) :
    Allowed W J H (front W (Scale.root H)) := Or.inr ⟨_,ha.root,le_rfl,rfl⟩

lemma Account.atyp (ha : Account W V J j κ Z c l x y u H i) (hf : Dom V f)
    (hs : scope H l S) (h : ∀ n ∈ S, ¬ASingle.Typical eta H i (move l n)) :
    ‖dotSum S l f (delta W j c H)‖ ≤ 4 * pay H := by
  let E := SoundPair J l x y u H
  have h1 : SetOK J l x y u H (S.filter E) :=
    ⟨hs.sub (filter_subset _ _),fun _ hn => (mem_filter.mp hn).2⟩
  have h2 := ha.ledger.atyp _ h1 (fun n hn => h n (mem_filter.mp hn).1)
  have h3 := exact_bill ha.ll hf ha.first.toPosMul (h2 W (Or.inl rfl))
  have h4 := shadow_bill ha.first.toPosMul ha.mark ha.ll ha.four ha.mild hf h1
    (h2 _ ha.root_ok)
  refine (dot_piece _ _ _ _ E).trans (le_trans (add_le_add (b:=pay H+pay H) ?_
    (ha.bad_delta hf (hs.sub (filter_subset _ _)) (fun _ hn => (mem_filter.mp hn).2))) ?_)
  · unfold delta;rw [dot_sub]
    exact (norm_sub_le ..).trans (add_le_add ((dot_abs ..).trans h3) ((dot_abs ..).trans h4))
  · exact le_of_eq (by ring)
end Twin

end DM
end

-- GapSum
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

open OGP.Shift (indices)

variable {e : ℕ → ℂ}

lemma Account.main_gap (ha : Account W V J j κ Z c l x y u H i) (hf : Dom V f)
    (hs : SetOK J l x y u H S) (ho : ∀ n ∈ S, 2*n ≤ H) (he : ∀ n, ‖e n‖ ≤ saving H) :
    ‖dotSum S l f (gap W j c x H e)‖ ≤ pay H + pay H := by
  let F := fun n => (hits (marks H) n).card ≤ 2
  have hp := ha.ledger.tags (S.filter F) (hs.sub (filter_subset _ _))
    (fun _ hn => (mem_filter.mp hn).2)
  have hh := compare_exact hf ha.first.nn hp
  have hc := dust_bill ha.ledger hs ha.first.toPosMul ha.root ha.mark ha.ll ha.four he hf
  refine (dot_abs ..).trans (le_trans ?_ (add_le_add hh hc))
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  rw [gap_eq (hs.good n hn) ha (hs.range.left hn) (ho n hn),add_mul]
  refine (norm_add_le ..).trans (add_le_add_left ?_ _)
  split <;> simp

lemma Account.gap_sum (ha : Account W V J j κ Z c l x y u H i) (hf : Dom V f)
    (hs : scope H l S) (ho : ∀ n ∈ S, 2*n ≤ H) (he : ∀ n, ‖e n‖ ≤ saving H) :
    ‖dotSum S l f (gap W j c x H e)‖ ≤ 5*pay H := by
  let E := SoundPair J l x y u H
  have h1 : SetOK J l x y u H (S.filter E) :=
    ⟨hs.sub (filter_subset _ _),fun _ hn => (mem_filter.mp hn).2⟩
  refine (dot_piece _ _ _ _ E).trans ((add_le_add
    (ha.main_gap hf h1 (fun n hn => ho n (mem_filter.mp hn).1) he)
    (ha.bad_gap hf (hs.sub (filter_subset _ _)) (fun _ hn => (mem_filter.mp hn).2) he)).trans_eq ?_)
  ring

lemma Account.recover_sum (ha : Account W V J j κ Z c l x y u H i) (hf : Dom V f)
    (hx : ShiftBox H X l) (he : ∀ n, ‖e n‖ ≤ saving H)
    (hb : ‖dotSum (chosen H i X l) l f (bid W j c (3*x) H e)‖ ≤ (H:ℝ)/Real.log H) :
    ‖dotSum (indices l X) l f (delta W j c H)‖ ≤ 10 * pay H := by
  have hs := scope_of hx
  have hg : scope H l (chosen H i X l) := hs.sub (filter_subset _ _)
  have ho : ∀ n ∈ chosen H i X l, 2*n ≤ H := by
    intro n hn
    have hh := hx.first (mem_filter.mp hn).1
    have ht := hx.2.1
    omega
  have he' := ha.gap_sum hf hg ho he
  unfold gap at he'
  rw [dot_sub] at he'
  have hu : ‖dotSum (chosen H i X l) l f (delta W j c H)‖ ≤ 5*pay H+pay H := by
    refine le_trans ?_ (add_le_add he' (hb.trans ha.log))
    exact norm_le_norm_sub_add _ _
  let E := fun n => ASingle.Typical eta H i (move l n)
  have hh := ha.atyp hf (hs.sub (filter_subset (fun n => ¬E n) _))
    (fun _ hn => (mem_filter.mp hn).2)
  exact (dot_piece _ _ _ _ E).trans ((add_le_add hu hh).trans_eq (by ring))
end Twin

end DM
end

-- FirstComparison
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

open OGP.Shift (indices)

lemma unit_dom : Dom (fun _ => 1) (fun _ => (1:ℂ)) :=
  ⟨fun _ => by simp,rfl,by simp⟩

lemma unit_robust : Robust (fun _ => 1) := by
  intro A
  refine ⟨A+1,by omega,2,by norm_num,?_⟩
  filter_upwards [tlog.eventually_ge_atTop 1] with H hh s _ g _ hc f hf
  refine (hc f hf.bd hf.unit hf.mul).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hh)) (pow_le_pow_right₀ hh (by omega))) (by norm_num)

lemma pay_saving (K : ℝ) (hk : 0 ≤ K) {a : ℝ} (ha : -(59/10000) < a) :
    ∀ᶠ H : ℕ in atTop, K*pay H ≤ H*Scale.pw a H := by
  filter_upwards [((pw_grow _).left hk).le ha] with H hh
  rw [pay,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

theorem first_compare (hw : Tame J κ Z W) (hv : Tame J κ Z V) (hb : Base j (onRough W j) c)
    (h : Control J κ l x y u) (hl : l ≠ 0) (hr : Robust V) :
    ∀ᶠ H : ℕ in atTop, ∀ X, ShiftBox H X l → ∀ f, Dom V f →
      ‖dotSum (indices l X) l f (fun n => (W n:ℂ)) -
        dotSum (indices l X) l f (fun n => (shadow W j c H n:ℂ))‖ ≤ H * Scale.pw (-(58/10000)) H := by
  have hd : 200 ≤ 3*x := by linarith [h.big]
  obtain ⟨k,k',ht⟩ := hb.bilinear hd hr (3*x+2)
  filter_upwards [ht,hw.supply (3*x),accounts hw hv hb h hl k,accounts hw hv hb h hl k',
    pay_saving 10 (by norm_num) (by norm_num : -((59:ℝ)/10000) < -(58/10000))]
    with H hh hs h1 h2 hp X hx f hf
  obtain ⟨e,he,hg⟩ := hh
  obtain ⟨i,hi,hc⟩ := hg X l hx _ hs
  have ha : Account W V J j κ Z c l x y u H i := hi.elim (fun h => h.symm ▸ h1)
    (fun h => h.symm ▸ h2)
  rw [← dot_sub]
  exact (ha.recover_sum hf hx he (hc f hf)).trans hp
end Twin

end DM
end
