import Conjectures.TriangleLogSaving.Fb08.Continuous
import Conjectures.TriangleLogSaving.Fb08.Smooth
import Conjectures.TriangleLogSaving.Fb08.Rectangle
import Conjectures.TriangleLogSaving.Fb08.Multiplicative

-- Apply the character Mellin estimate to both prime variables separately.
-- The exact sum over the first prime is retained in the continuous term.
-- Dyadic shells allow its integral to cancel the positive component.

noncomputable section
namespace FB08
open scoped Classical
open Filter Finset

theorem grh_mem_primesI {l u : ℝ} {p : ℕ} (hl : 0 ≤ l) :
    p ∈ primesI l u ↔ l < (p:ℝ) ∧ (p:ℝ) ≤ u ∧ Nat.Prime p := by
  rw [primesI, mem_filter, mem_Ioc, Nat.floor_lt hl]
  by_cases hp : p.Prime
  · by_cases hu : 0 ≤ u
    · rw [Nat.le_floor_iff hu, and_assoc]
    · have hn : u < 0 := lt_of_not_ge hu
      have hn' : ¬ (p:ℝ) ≤ u := not_le.mpr (hn.trans_le (Nat.cast_nonneg _))
      have h0 : ¬ p ≤ ⌊u⌋₊ := by rw [Nat.floor_of_nonpos hn.le]; exact not_le.mpr hp.pos
      simp [hn',h0]
  · simp [hp]

theorem grh_primesI_band {X : ℕ} {R u : ℝ}
    (hR : (X:ℝ)^(42/100:ℝ) ≤ R) (hu : u ≤ (X:ℝ)^(43/100:ℝ)) :
    primesI R u ⊆ band X := by
  change primesI R u ⊆ primesI _ _
  intro p hp
  have h0 : 0 ≤ (X:ℝ)^(42/100:ℝ) := by positivity
  have h := (grh_mem_primesI (h0.trans hR)).mp hp
  exact (grh_mem_primesI h0).mpr ⟨hR.trans_lt h.1,h.2.1.trans hu,h.2.2⟩

theorem grh_primesI_card {R u : ℝ} (hR : 0 < R) (hu : u ≤ 2*R) :
    ((primesI R u).card:ℝ) ≤ 2*R := by
  have hsub : primesI R u ⊆ Ioc 0 ⌊2*R⌋₊ := by
    intro p hp
    obtain ⟨_,h,pr⟩ := (grh_mem_primesI hR.le).mp hp
    exact mem_Ioc.mpr ⟨pr.pos,(Nat.le_floor_iff (by positivity)).mpr (h.trans hu)⟩
  have hcount := card_le_card hsub
  rw [Nat.card_Ioc, Nat.sub_zero] at hcount
  exact (Nat.cast_le.mpr hcount).trans (Nat.floor_le (by positivity))

private lemma split_primesI {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (z : ℕ → ℂ) :
    (∑ p ∈ primesI a c, z p) = (∑ p ∈ primesI a b, z p) + ∑ p ∈ primesI b c, z p := by
  have hb := ha.trans hab
  have hsplit : primesI a c = primesI a b ∪ primesI b c := by
    ext p
    rw [mem_union,grh_mem_primesI ha,grh_mem_primesI ha,grh_mem_primesI hb]
    constructor
    · rintro ⟨h1,h2,hp⟩
      rcases le_or_gt (p:ℝ) b with h|h
      · exact Or.inl ⟨h1,h,hp⟩
      · exact Or.inr ⟨h,h2,hp⟩
    · rintro (⟨h1,h2,hp⟩|⟨h1,h2,hp⟩)
      · exact ⟨h1,h2.trans hbc,hp⟩
      · exact ⟨hab.trans_lt h1,h2,hp⟩
  rw [hsplit, sum_union]
  refine disjoint_left.mpr fun p hp hq => ?_
  exact ((grh_mem_primesI hb).mp hq).1.not_ge ((grh_mem_primesI ha).mp hp).2.1

private theorem grh_dyadic_aux (z : ℕ → ℂ) (a b H : ℝ)
    (ha : 0 < a) (hH : 0 ≤ H)
    (h : ∀ l u : ℝ, a ≤ l → l ≤ u → u ≤ b → u ≤ 2*l →
      ‖∑ p ∈ primesI l u, z p‖ ≤ H)
    (k : ℕ) (c : ℝ) (hac : a ≤ c) (hcb : c ≤ b) (hck : c ≤ 2^k*a) :
    ‖∑ p ∈ primesI a c, z p‖ ≤ (k:ℝ)*H := by
  induction k generalizing c with
  | zero =>
    rw [pow_zero,one_mul] at hck
    have : primesI a c = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hl,hr,_⟩ := (grh_mem_primesI ha.le).mp hp
      exact hl.not_ge (hr.trans hck)
    simp [this]
  | succ k ih =>
    by_cases ht : c ≤ 2^k*a
    · exact (ih c hac hcb ht).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ k)) hH)
    have hw : a ≤ 2^k*a := le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
    have hw' := (not_le.mp ht).le
    rw [split_primesI ha.le hw hw' z]
    refine (norm_add_le _ _).trans ?_
    have ht₁ := ih (2^k*a) hw (hw'.trans hcb) le_rfl
    have ht₂ := h (2^k*a) c hw hw' hcb (by rwa [pow_succ', mul_assoc] at hck)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ht₁ ht₂

theorem grh_dyadic {X : ℕ} (hx : 1 ≤ X) (z : ℕ → ℂ) (H : ℝ)
    (hH : 0 ≤ H)
    (h : ∀ l u : ℝ, (X:ℝ)^(42/100:ℝ) ≤ l → l ≤ u →
       u ≤ (X:ℝ)^(43/100:ℝ) → u ≤ 2*l →
      ‖∑ p ∈ primesI l u, z p‖ ≤ H) :
    ‖∑ p ∈ band X, z p‖ ≤ 3*L X*H := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hxp : 0 < (X:ℝ) := zero_lt_one.trans_le hx'
  let k := ⌈2*Real.log X⌉₊
  have hl := Real.log_nonneg hx'
  have hlog : Real.log X ≤ Real.log (2*(X:ℝ)) :=
    Real.log_le_log hxp (by linarith)
  have hk : (k:ℝ) ≤ 3*L X := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*Real.log X by positivity)
    unfold L
    change (⌈2*Real.log X⌉₊:ℝ) ≤ _
    linarith
  have hk' : (X:ℝ) ≤ (2:ℝ)^k := by
    refine (Real.log_le_log_iff hxp (by positivity)).mp ?_
    rw [Real.log_pow]
    have hz : 2*Real.log X ≤ (k:ℝ) := Nat.le_ceil _
    nlinarith only [hz,hl,Real.log_two_gt_d9]
  have hb : (X:ℝ)^(43/100:ℝ) ≤ (X:ℝ) := (Real.rpow_le_rpow_of_exponent_le hx' (show (43/100:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have ha := Real.one_le_rpow hx' (show (0:ℝ) ≤ 42/100 by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk hH)
  exact grh_dyadic_aux z _ _ H (zero_lt_one.trans_le ha) hH h k _
    (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)) le_rfl
    ((hb.trans hk').trans (le_mul_of_one_le_right (by positivity) ha))

variable {q : ℕ}

def grh_pos (X : ℕ) (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ) (p : ℕ) : ℂ :=
  (∑ x ∈ primesI ((X:ℝ)/8) (2*X), χ (x : ZMod q) * (g x * (ratio p x : ℂ))) / (p:ℂ)

def grh_neg (X : ℕ) (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ) (p : ℕ) : ℂ :=
  ∑ x ∈ Icc 1 (2*X), if p ∣ x ∧ Nat.Prime (x/p) then χ (x : ZMod q) * g x else 0

def grh_part (X : ℕ) (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ) (p : ℕ) : ℂ :=
  grh_pos X χ g p - grh_neg X χ g p

private lemma grh_pos_all {X : ℕ} (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (hz : ∀ x : ℝ, x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x → g x = 0)
    (p : ℕ) :
    (∑ x ∈ Icc 1 (2*X), χ (x : ZMod q) * g x *
        ((if x.Prime then ratio p x / p else 0 : ℝ):ℂ)) = grh_pos X χ g p := by
  have hsub : primesI ((X:ℝ)/8) (2*X) ⊆ (Icc 1 (2*X)).filter Nat.Prime := by
    intro x hx
    obtain ⟨_,hu,hp⟩ := (grh_mem_primesI (by positivity)).mp hx
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,?_⟩,hp⟩
    exact_mod_cast hu
  unfold grh_pos
  rw [Finset.sum_div, sum_subset hsub]
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split
    · push_cast
      ring
    · simp
  · intro x hx hn
    obtain ⟨hy,hp⟩ := mem_filter.mp hx
    have hu : (x:ℝ) ≤ 2*X := by exact_mod_cast (mem_Icc.mp hy).2
    have he : (x:ℝ) ≤ (X:ℝ)/8 := le_of_not_gt fun he =>
      hn ((grh_mem_primesI (by positivity)).mpr ⟨he,hu,hp⟩)
    simp [hz x (Or.inl he)]

theorem grh_part_eq {X : ℕ} (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (hz : ∀ x : ℝ, x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x → g x = 0) :
    (∑ p ∈ band X, grh_part X χ g p) =
      ∑ x ∈ Icc 1 (2*X), χ (x : ZMod q) * g x *
        ((if x.Prime then amp X x else 0 : ℝ) - neg X x : ℝ) := by
  unfold grh_part
  simp_rw [← grh_pos_all χ g hz,grh_neg]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [amp,neg]
  by_cases hx : x.Prime
  · rw [ite_eq_left hx]
    simp_rw [ite_eq_left hx]
    push_cast
    rw [sum_sub_distrib, mul_sub, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    split <;> simp
  · rw [ite_eq_right hx]
    simp_rw [ite_eq_right hx]
    push_cast
    simp only [mul_zero, zero_sub, sum_neg_distrib, mul_neg, mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    split <;> simp


private lemma grh_char_product (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ) (p y : ℕ) :
    χ (p : ZMod q) * χ (y : ZMod q) * g ((p:ℝ)*y) =
      χ ((↑(p*y) : ZMod q)) * g (p*y : ℕ) := by
  rw [Nat.cast_mul, map_mul, Nat.cast_mul]

theorem grh_neg_all {X p : ℕ} {R : ℝ}
    (hr : 0 < R) (hp : R < (p:ℝ)) (h2p : (p:ℝ) ≤ 2*R)
    (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (hz : ∀ x : ℝ, x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x → g x = 0) :
    grh_neg X χ g p =
      ∑ y ∈ primesI ((X:ℝ)/(16*R)) (2*X/R),
        χ (p : ZMod q) * χ (y : ZMod q) * g ((p:ℝ)*y) := by
  have hpn := Nat.cast_pos.mp (hr.trans hp)
  have hpp (y : ℕ) : p*y/p = y := Nat.mul_div_cancel_left y hpn
  unfold grh_neg
  rw [← sum_filter]
  symm
  refine Finset.sum_bij_ne_zero (fun y _ _ => p*y) ?_ ?_ ?_ ?_
  · intro y hy hy'
    have hpri := (mem_filter.mp hy).2
    have hu : (p:ℝ)*y < 2*(X:ℝ) := by
      by_contra! hn
      exact hy' (by rw [hz _ (Or.inr hn), mul_zero])
    have hup : p*y < 2*X := by exact_mod_cast hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hpn hpri.pos,hup.le⟩,
      dvd_mul_right _ _,by rwa [hpp]⟩
  · intro y _ _ y' _ _ he
    exact Nat.eq_of_mul_eq_mul_left hpn he
  · intro x hx hx'
    obtain ⟨_,hdiv,hpri⟩ := mem_filter.mp hx
    let y := x/p
    have he : p*y = x := Nat.mul_div_cancel' hdiv
    have he' : (p:ℝ)*(y:ℝ) = (x:ℝ) := by exact_mod_cast he
    have hlow : (X:ℝ)/8 < (x:ℝ) := by
      by_contra! hn
      exact hx' (by rw [hz _ (Or.inl hn),mul_zero])
    have hhigh : (x:ℝ) < 2*(X:ℝ) := by
      by_contra! hn
      exact hx' (by rw [hz _ (Or.inr hn),mul_zero])
    have hly : (X:ℝ)/(16*R) < (y:ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [hlow,he',mul_le_mul_of_nonneg_right h2p (Nat.cast_nonneg y)]
    have huy : (y:ℝ) ≤ 2*(X:ℝ)/R := by
      rw [le_div_iff₀ hr]
      linarith only [hhigh,he',mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg y)]
    refine ⟨y,(grh_mem_primesI (by positivity)).mpr ⟨hly,huy,hpri⟩,?_,he⟩
    rw [grh_char_product,he]
    exact hx'
  · intro y _ _
    exact grh_char_product χ g p y

theorem grh_rect_sum {X : ℕ} {R u : ℝ}
    (hr : 0 < R) (hu : u ≤ 2*R)
    (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (hz : ∀ x : ℝ, x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x → g x = 0) :
    (∑ p ∈ primesI R u, grh_part X χ g p) =
    (∑ p ∈ primesI R u, grh_pos X χ g p) -
      (∑ p ∈ primesI R u, ∑ y ∈ primesI ((X:ℝ)/(16*R)) (2*X/R),
        χ (p : ZMod q) * χ (y : ZMod q) * g ((p:ℝ)*y)) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1,h2,_⟩ := (grh_mem_primesI hr.le).mp hp
  rw [grh_part,grh_neg_all hr h1 (h2.trans hu) χ g hz]

end FB08
end

noncomputable section
namespace FB08
open scoped Classical
open Filter Finset

namespace GrhCalc

private lemma root_shell {X R : ℝ} (hx : 1 ≤ X) (hr : R ≤ X^(43/100:ℝ)) :
    Real.sqrt (X*R) ≤ X^(715/1000:ℝ) := by
  have hxp := zero_lt_one.trans_le hx
  apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr hxp.le)).trans
  rw [Real.sqrt_eq_rpow, mul_comm X (X^(43/100:ℝ))]
  rw [← Real.rpow_add_one hxp.ne', ← Real.rpow_mul hxp.le,
    show (43/100+1:ℝ)*(1/2) = 715/1000 by norm_num]

private lemma inv_shell {X R : ℝ} (hx : 1 ≤ X) (hr : X^(42/100:ℝ) ≤ R) :
    8*X/R ≤ 8*X^(715/1000:ℝ) := by
  have hxp := zero_lt_one.trans_le hx
  have h₁ : X ≤ X^(715/1000:ℝ) * X^(42/100:ℝ) := by
    rw [← Real.rpow_add hxp]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hR : 0 < R := (by positivity : 0 < X^(42/100:ℝ)).trans_le hr
  rw [div_le_iff₀ hR, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left hr (by positivity))) (by norm_num)

private lemma shell_floor {X R : ℝ} (hx : 1024 ≤ X) (hr : 0 < R)
    (hu : R ≤ X^(43/100:ℝ)) : 2 ≤ X/(16*R) := by
  have hxp : 1 ≤ X := by linarith
  have h₁ : R ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact hu.trans (Real.rpow_le_rpow_of_exponent_le hxp (by norm_num))
  have h₂ : 32 ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h₃ := mul_le_mul h₂ h₁ hr.le (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (zero_le_one.trans hxp)] at h₃
  linarith

private lemma three_errors {a b c d : ℂ} {U V W : ℝ}
    (ha : ‖a - c‖ ≤ U) (hb : ‖b - d‖ ≤ V) (hc : ‖c - d‖ ≤ W) :
    ‖a - b‖ ≤ U + V + W := by
  rw [show a-b = (a-c) - (b-d) + (c-d) by ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ha hb)) hc)

variable {X q : ℕ}

private def posModel (X : ℕ) (g : ℝ → ℂ) (p : ℕ) : ℂ :=
    contP ((X:ℝ)/8) (2*X) (fun x => g x * (ratio p x : ℂ)) / (p:ℂ)

private def negModel (X : ℕ) (R : ℝ) (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (p : ℕ) : ℂ :=
    χ (p : ZMod q) * contP ((X:ℝ)/(16*R)) (2*X/R) (fun y => g ((p:ℝ)*y))

private def rectSum (X : ℕ) (R u : ℝ) (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ) : ℂ :=
      ∑ p ∈ primesI R u, ∑ y ∈ primesI ((X:ℝ)/(16*R)) (2*X/R),
        χ (p : ZMod q) * χ (y : ZMod q) * g ((p:ℝ)*y)

private def Single [NeZero q] (X : ℕ) (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ) (H : ℝ) : Prop :=
  ∀ p ∈ band X,
    ‖(∑ x ∈ primesI ((X:ℝ)/8) (2*X), χ (x : ZMod q) * (g x * (ratio p x : ℂ))) -
      (if χ = 1 then contP ((X:ℝ)/8) (2*X) (fun x => g x * (ratio p x : ℂ)) else 0)‖ ≤ H

private def Rect [NeZero q] (X : ℕ) (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (B M : ℝ) : Prop :=
  ∀ R u : ℝ, (X:ℝ)^(42/100:ℝ) ≤ R → R ≤ (X:ℝ)^(43/100:ℝ) →
    R ≤ u → u ≤ 2*R →
    ‖rectSum X R u χ g -
      (if χ = 1 then ∑ p ∈ primesI R u, negModel X R χ g p else 0)‖ ≤
      B * (Real.sqrt ((X:ℝ)*M) + if χ = 1 then Real.sqrt ((X:ℝ)*R) else 0)

private lemma positive_shell [NeZero q] {R u H : ℝ} (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (hR : 0 < R) (hu : u ≤ 2*R) (hH : 0 ≤ H) (hsub : primesI R u ⊆ band X)
    (h : Single X χ g H) :
    ‖(∑ p ∈ primesI R u, grh_pos X χ g p) -
      (if χ = 1 then ∑ p ∈ primesI R u, posModel X g p else 0)‖ ≤ 2*H := by
  rw [show (if χ = 1 then ∑ p ∈ primesI R u, posModel X g p else 0) =
      ∑ p ∈ primesI R u, (if χ = 1 then posModel X g p else 0)
      by by_cases ht : χ = 1 <;> simp [ht], ← sum_sub_distrib]
  calc
    _ ≤ ∑ _p ∈ primesI R u, H/R := by
      refine norm_sum_le_of_le _ fun p hp => ?_
      have hpr := ((grh_mem_primesI hR.le).mp hp).1
      have hne : 0 < (p:ℝ) := hR.trans hpr
      have hm := h p (hsub hp)
      unfold grh_pos posModel
      rw [show (if χ = 1 then contP ((X:ℝ)/8) (2*X)
        (fun x => g x * (ratio p x : ℂ)) / (p:ℂ) else 0) =
        (if χ = 1 then contP ((X:ℝ)/8) (2*X)
        (fun x => g x * (ratio p x : ℂ)) else 0) / (p:ℂ) by split <;> simp,
        ← sub_div, norm_div,Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right hm hne.le).trans
        (div_le_div_of_nonneg_left hH hR hpr.le)
    _ ≤ 2*R * (H/R) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (grh_primesI_card hR hu) (by positivity)
    _ = 2*H := by field_simp

private lemma model_shell [NeZero q] {R u : ℝ} (χ : DirichletCharacter ℂ q)
    (g : ℝ → ℂ) (hx : 1024 ≤ (X:ℝ)) (hR : (X:ℝ)^(42/100:ℝ) ≤ R)
    (hr : R ≤ (X:ℝ)^(43/100:ℝ)) (hu : u ≤ 2*R)
    (hc : ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X))) (hg : ∀ x : ℝ, ‖g x‖ ≤ 1)
    (hz : ∀ x : ℝ, x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x → g x = 0)
    (hbad : ((primesI R u).filter fun p => ¬ p.Coprime q).card ≤ 1) :
    ‖(if χ = 1 then ∑ p ∈ primesI R u, posModel X g p else 0) -
      (if χ = 1 then ∑ p ∈ primesI R u, negModel X R χ g p else 0)‖ ≤
      if χ = 1 then 8*(X:ℝ)^(715/1000:ℝ) else 0 := by
  have hx0 : 0 < (X:ℝ) := by linarith
  have hRp : 0 < R := (by positivity : 0 < (X:ℝ)^(42/100:ℝ)).trans_le hR
  by_cases ht : χ = 1
  · subst χ
    simp only [ite_true]
    exact (grh_integral_match (by linarith : (100:ℝ) ≤ X) hRp hu
      (shell_floor hx hRp hr) g hc hg hz hbad).trans (inv_shell (by linarith) hR)
  · simp [ht]

private lemma shell_error {u v b c : ℝ} {ok : Prop} [Decidable ok]
    (hv : 0 ≤ v) (hb : 8 ≤ b) (hc : c ≤ v) :
    2*(b*u) + b*(u + if ok then c else 0) + (if ok then 8*v else 0) ≤
      3*b*(u + if ok then v else 0) := by
  split <;> nlinarith only [hv,hb,hc]

private lemma shell_total [NeZero q] {M B : ℝ} (χ : DirichletCharacter ℂ q)
    (g : ℝ → ℂ) (hx : 1024 ≤ (X:ℝ)) (hb : 8 ≤ B)
    (hc : ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X))) (hg : ∀ x : ℝ, ‖g x‖ ≤ 1)
    (hz : ∀ x : ℝ, x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x → g x = 0)
    (hbad : ((band X).filter fun p => ¬ p.Coprime q).card ≤ 1)
    (hs : Single X χ g (B * Real.sqrt ((X:ℝ)*M))) (hr : Rect X χ g B M) :
    ‖∑ p ∈ band X, grh_part X χ g p‖ ≤
      9*L X*B*(Real.sqrt ((X:ℝ)*M) + if χ = 1 then (X:ℝ)^(715/1000:ℝ) else 0) := by
  have hX : (1:ℝ) ≤ X := by linarith
  have hx0 := zero_lt_one.trans_le hX
  have hb0 : 0 ≤ B := by linarith
  let V := Real.sqrt ((X:ℝ)*M) + if χ = 1 then (X:ℝ)^(715/1000:ℝ) else 0
  have hv : 0 ≤ V := by unfold V; split <;> positivity
  refine le_trans (grh_dyadic (by exact_mod_cast hX : 1 ≤ X) _ (3*B*V)
     (by positivity) ?_) (le_of_eq ?_)
  · intro R u hR hRu hu ht
    have hR0 : 0 < R := (by positivity : 0 < (X:ℝ)^(42/100:ℝ)).trans_le hR
    have hsub := grh_primesI_band hR hu
    have hbad' : ((primesI R u).filter fun p => ¬ p.Coprime q).card ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans hbad
    rw [grh_rect_sum hR0 ht χ g hz]
    have h1 := positive_shell χ g hR0 ht (show 0 ≤ B * Real.sqrt ((X:ℝ)*M) by positivity) hsub hs
    have h2 := hr R u hR (hRu.trans hu) hRu ht
    have h3 := model_shell χ g hx hR (hRu.trans hu) ht hc hg hz hbad'
    have h4 := three_errors h1 h2 h3
    have h5 := shell_error (ok := χ = 1) (u := Real.sqrt ((X:ℝ)*M))
      (by positivity) hb (root_shell hX (hRu.trans hu))
    exact h4.trans h5
  · unfold V
    ring

private lemma phase_pair (u β : ℝ) (x : ℕ) :
    e ((u+β)*x) = e (β*x)*e (u*x) := by
  rw [e,e,e,← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma freq_pair (X : ℕ) (u β : ℝ) :
    F X (u+β) = ∑ x ∈ Icc 1 (2*X), ((f X x : ℂ)*e (β*x))*e (u*x) := by
  unfold F freq
  refine sum_congr rfl fun x _ => ?_
  rw [phase_pair,mul_assoc]

private lemma gram_char (χ : DirichletCharacter ℂ q) (β : ℝ) (hX : 0 < X) :
    (∑ x ∈ Icc 1 (2*X), χ (x : ZMod q) * ((f X x : ℂ) * e (β*x))) =
      ∑ p ∈ band X, grh_part X χ (mwindow X β) p := by
  rw [grh_part_eq χ _ (mwindow_zero hX β)]
  refine sum_congr rfl fun x _ => ?_
  rw [f,mwindow,Complex.ofReal_mul]
  ring

private lemma transfer_bound [NeZero q] {β B : ℝ} (a : ℤ) (hX : (1024:ℝ) ≤ X)
    (hb : 8 ≤ B)
    (hc : ContinuousOn (mwindow X β) (Set.Icc ((X:ℝ)/16) (4*X)))
    (hbad : ((band X).filter fun p => ¬ p.Coprime q).card ≤ 1)
    (hunit : (∑ n ∈ (Finset.Icc 1 (2*X)).filter (fun n => ¬ n.Coprime q),
      ‖(f X n : ℂ) * e (β * n)‖) ≤ (X:ℝ)^(715/1000:ℝ))
    (hs : ∀ χ : DirichletCharacter ℂ q,
        Single X χ (mwindow X β) (B * Real.sqrt ((X:ℝ)*gram X β)))
    (hr : ∀ χ : DirichletCharacter ℂ q, Rect X χ (mwindow X β) B (gram X β)) :
    ‖F X ((a:ℝ)/q + β)‖ ≤
      (9*L X*B + 1) *
        (Real.sqrt (q * gram X β * X : ℝ) + (X:ℝ)^(715/1000:ℝ)) := by
  let M := gram X β
  let T := (X:ℝ)^(715/1000:ℝ)
  let C := 9*L X*B
  have hXp : 0 < X := Nat.cast_pos.mp (by linarith : (0:ℝ) < X)
  have hL : 0 < L X := by
    have hh := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*X)
    unfold L
    linarith
  have hbp : 0 < B := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  rw [freq_pair]
  apply (char_transfer a (Icc 1 (2*X)) (fun x => (f X x : ℂ)*e (β*x))
    (C*Real.sqrt ((X:ℝ)*M)) (C*T) T (by positivity) (by positivity) hT hunit ?_).trans
  · have hh : Real.sqrt (q * gram X β * X : ℝ) =
        Real.sqrt q * Real.sqrt ((X:ℝ)*M) := by
      rw [show (q * gram X β * X : ℝ) = q * ((X:ℝ)*M) by unfold M; ring,
        Real.sqrt_mul (Nat.cast_nonneg _)]
    rw [hh]
    change Real.sqrt q * (C*Real.sqrt ((X:ℝ)*M)) + C*T + T ≤
      (C+1) * (Real.sqrt q * Real.sqrt ((X:ℝ)*M) + T)
    linarith only [mul_nonneg (Real.sqrt_nonneg (q:ℝ)) (Real.sqrt_nonneg ((X:ℝ)*M))]
  · intro χ
    rw [gram_char χ β hXp]
    refine (shell_total χ _ hX hb hc (mwindow_norm X β) (mwindow_zero hXp β)
      hbad (hs χ) (hr χ)).trans_eq ?_
    change C * (Real.sqrt ((X:ℝ)*M) + if χ = 1 then T else 0) = _
    rw [mul_add, mul_ite, mul_zero]

end GrhCalc

open GrhCalc

theorem grh_F (h : Grh) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (a : ℤ) (q : ℕ) (β : ℝ),
    1 ≤ q → (q : ℝ) * (1 + X * |β|) ≤ 4 * Real.sqrt X →
    ‖F X ((a:ℝ)/q + β)‖ ≤ (X:ℝ)^(1/200:ℝ) *
      (Real.sqrt (q * (1+X*|β|) * X : ℝ) + (X:ℝ)^(715/1000:ℝ)) := by
  obtain ⟨K,hK,hwin⟩ := mellin_window
  obtain ⟨U,hU,hs⟩ := mellin_single h K hK
  obtain ⟨V,hV,hr⟩ := mellin_rect h K hK
  let C := 8 + U + V
  have hC : 8 ≤ C := by unfold C; linarith only [hU,hV]
  have hc₁ : U ≤ C := by unfold C; linarith only [hV]
  have hc₂ : V ≤ C := by unfold C; linarith only [hU]
  filter_upwards [hwin,hs,hr,band_bad_card,nonunit_cost,
    grh_absorb (9*C) (by linarith only [hC]),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1024:ℝ))]
    with X hw h₁ h₂ hbad hunit hsmall hX
  intro a q β hq ht
  have : NeZero q := ⟨by omega⟩
  let M := gram X β
  let B := C*L X^6
  have hL : 1 ≤ L X := by
    unfold L
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hX]))
  have hb : 8 ≤ B := hC.trans (le_mul_of_one_le_right (by linarith only [hC])
    (one_le_pow₀ hL))
  have hq₀ : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hM : 1 ≤ M := by unfold M gram; exact le_add_of_nonneg_right (by positivity)
  have hqX : (q:ℝ) ≤ 4 * Real.sqrt X :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg q) hM) ht
  have hMX : M ≤ 4 * Real.sqrt X :=
    le_trans (le_mul_of_one_le_left (zero_le_one.trans hM) hq₀) ht
  obtain ⟨hc,ha,hb'⟩ := hw β hMX
  have hpos (χ : DirichletCharacter ℂ q) :
      GrhCalc.Single X χ (mwindow X β) (B*Real.sqrt ((X:ℝ)*M)) := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := hb' p hp
    exact (h₁ q χ M _ hqX hM hMX hp₁ hp₂).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₁ (by positivity)) (Real.sqrt_nonneg _))
  have hneg (χ : DirichletCharacter ℂ q) :
      GrhCalc.Rect X χ (mwindow X β) B M := by
    intro R u hl hu hru hut
    refine (h₂ q χ M R u _ hqX hM hMX hl hu hru hut hc ha).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₂ (by positivity)) (by split <;> positivity)
  have hB : 9 * L X * B + 1 ≤ (X:ℝ)^(1/200:ℝ) := by
    unfold B
    convert hsmall using 1
    ring
  refine (transfer_bound a hX hb hc (hbad q hq hqX)
    (hunit q β hq hqX) hpos hneg).trans ?_
  exact mul_le_mul_of_nonneg_right hB (by positivity)

end FB08
end
