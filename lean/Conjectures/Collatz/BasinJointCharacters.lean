import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

open Finset
noncomputable section
namespace Phases

def mixed (p a : ℕ) := ∃ i j : ℕ, a = 2^(p*i) * 3^j
lemma mixed.positive {p a : ℕ} (ha : mixed p a) : 0 < a := by
  obtain ⟨i,j,rfl⟩ := ha
  positivity
def idx (k : ℕ) := Nat.log 3 (2^k)
def frac (k : ℕ) := (2^k : ℕ) / ((3^idx k : ℕ) : ℝ)

lemma powers (k : ℕ) : 3^idx k ≤ (2:ℕ)^k ∧ (2:ℕ)^k ≤ 3^idx k * 3 := by
  have e := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^k)
  rw [pow_succ] at e
  exact ⟨Nat.pow_log_le_self 3 (by positivity),e.le⟩
lemma interval (k : ℕ) : 1 ≤ frac k ∧ frac k ≤ 3 := by
  unfold frac
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),one_mul,mul_comm (3:ℝ)]
  exact_mod_cast powers k

lemma different {k j : ℕ} (h : k < j) : frac k ≠ frac j := by
  unfold frac
  rw [ne_eq,div_eq_div_iff (by positivity) (by positivity)]
  intro e
  have v : (2:ℕ)^k*3^idx j = 2^j*3^idx k := by exact_mod_cast e
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
  rw [show j=k+(a+1) by omega,pow_add,mul_assoc] at v
  have e₁ := Nat.mul_left_cancel (by positivity : 0 < (2:ℕ)^k) v
  apply (show Odd (3^idx (k+(a+1))) from (show Odd (3:ℕ) by decide).pow).not_two_dvd_nat
  rw [e₁,pow_succ',mul_assoc]
  exact dvd_mul_right _ _

lemma ratio_exists {p : ℕ} (hp : 0 < p) {δ : ℝ} (hd : 0 < δ) :
    ∃ a b, mixed p a ∧ mixed p b ∧ (1:ℝ) < a / (b:ℝ) ∧ a / (b:ℝ) ≤ 1+δ := by
  let f := fun i => frac (p*i)
  let box := fun i => ⌊f i / δ⌋₊
  obtain ⟨L,hL⟩ := exists_nat_gt (3/δ)
  have lo (i) : 1 ≤ f i := (interval _).1
  have nn (i) : 0 ≤ f i / δ := div_nonneg (zero_le_one.trans (lo i)) hd.le
  have bd : Set.MapsTo box (range (L+1)) (range L) := by
    intro i _
    change box i ∈ range L
    rw [mem_range]
    exact (Nat.floor_lt (nn i)).mpr ((div_le_div_of_nonneg_right (interval _).2 hd.le).trans_lt hL)
  obtain ⟨i,_,j,_,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range L).card < (range (L+1)).card) bd
  have neq : f i ≠ f j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact different (Nat.mul_lt_mul_of_pos_left h hp)
    · exact (different (Nat.mul_lt_mul_of_pos_left h hp)).symm
  have ord : ∃ i j, f j < f i ∧ box i = box j := by
    rcases lt_or_gt_of_ne neq with h|h
    · exact ⟨j,i,h,e.symm⟩
    · exact ⟨i,j,h,e⟩
  obtain ⟨u,v,lt,eq⟩ := ord
  have uf : f u / δ < (box u : ℝ)+1 := Nat.lt_floor_add_one _
  rw [eq] at uf
  have vf : (box v : ℝ) ≤ f v / δ := Nat.floor_le (nn v)
  have hdiff : f u - f v < δ := by
    rw [← div_lt_one hd,sub_div]
    linarith only [uf,vf]
  have hpos : 0 < f v := zero_lt_one.trans_le (lo v)
  have r₁ : 1 < f u / f v := (one_lt_div hpos).mpr lt
  have r₂ : f u / f v ≤ 1+δ := by
    rw [div_le_iff₀ hpos]
    nlinarith only [hdiff,hd,lo v]
  let a := 2^(p*u)*3^idx (p*v)
  let b := 2^(p*v)*3^idx (p*u)
  have q : f u / f v = (a:ℝ)/(b:ℝ) := by
    unfold a b f frac
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  exact ⟨a,b,⟨u,idx (p*v),rfl⟩,⟨v,idx (p*u),rfl⟩,q ▸ r₁,q ▸ r₂⟩

def angle (a : ℝ) := Complex.exp (a * Complex.I)

lemma mag (x : ℝ) : ‖angle x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma arg {z : ℂ} (h : ‖z‖ = 1) : angle (Complex.arg z) = z := by
  have v := Complex.norm_mul_exp_arg_mul_I z
  rw [h,Complex.ofReal_one,one_mul] at v
  exact v

lemma phase_pow (a : ℝ) (n : ℕ) : angle ((n:ℝ)*a) = (angle a)^n := by
  unfold angle
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

lemma chord (t : ℝ) : ‖angle t - 1‖ = 2 * |Real.sin (t/2)| := by
  unfold angle
  rw [mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma arc_len {z : ℂ} (h : ‖z‖ = 1) :
    |Complex.arg z| ≤ (Real.pi/2) * ‖z-1‖ := by
  have bd := Complex.abs_arg_le_pi z
  have e : |Complex.arg z / 2| = |Complex.arg z|/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have u := Real.mul_abs_le_abs_sin (by rw [e]; linarith)
  rw [e] at u
  have c := chord (Complex.arg z)
  rw [arg h] at c
  rw [c]
  have p := Real.pi_pos
  have k := mul_le_mul_of_nonneg_left u p.le
  rw [← mul_assoc,mul_div_cancel₀ _ p.ne'] at k
  linarith only [k]

lemma angle_shift (a b : ℝ) : ‖angle a - angle b‖ ≤ |a-b| := by
  have u : angle (a-b) = angle a / angle b := by
    unfold angle
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub]
  have z : angle b ≠ 0 := by unfold angle;apply Complex.exp_ne_zero
  have c := chord (a-b)
  rw [u,div_sub_one z,norm_div,mag, div_one] at c
  rw [c]
  have r := Real.abs_sin_le_abs (x:=(a-b)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at r
  linarith only [r]

lemma log_low {r : ℝ} (hr : 1 < r) (ht : r ≤ 2) : r-1 ≤ 2*Real.log r := by
  have h : 0 < r := zero_lt_one.trans hr
  have z := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at z
  have w := mul_le_mul_of_nonneg_left z h.le
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at w
  linarith only [w,mul_le_mul_of_nonneg_right ht (Real.log_pos hr).le]

end Phases
end

open Finset
noncomputable section
namespace Phases

abbrev Family := ℕ → ℕ → ℂ
def damped (J : Family) := ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
  ∀ t X : ℕ, 0 < t → K*t ≤ X → ‖J t X‖ ≤ ε*X
def regular (J : Family) :=
  (∀ t X : ℕ, ‖J t X‖ ≤ X) ∧
  (∀ t x y : ℕ, x ≤ y → ‖J t x - J t y‖ ≤ (y:ℝ)-x)
def active (J : Family) (η : ℝ) :=
  ∀ N : ℕ, ∃ t X : ℕ, 0 < t ∧ N*t ≤ X ∧ η*X < ‖J t X‖
def action (J : Family) (a : ℕ) (u : ℂ) :=
  0 < a ∧ ‖u‖ = 1 ∧ ∀ δ : ℝ, 0 < δ → ∃ K : ℕ,
  ∀ t X : ℕ, 0 < t → K*t ≤ X →
    ‖J t (a*X) - (a:ℂ)*u*J t X‖ ≤ δ*X

variable {J : Family} {a b : ℕ} {u v : ℂ}

lemma action.mul (ha : action J a u) (hb : action J b v) : action J (a*b) (u*v) := by
  obtain ⟨ap,hu,A⟩ := ha
  obtain ⟨bp,hv,B⟩ := hb
  refine ⟨by positivity,by rw [norm_mul,hu,hv,one_mul],fun δ hd => ?_⟩
  let τ := δ / ((a:ℝ)+b)
  have ht : 0 < τ := by unfold τ;positivity
  obtain ⟨n,hn⟩ := A τ ht
  obtain ⟨m,hm⟩ := B τ ht
  refine ⟨n+m,fun t X h hX => ?_⟩
  rw [Nat.add_mul] at hX
  have p := hn t (b*X) h (le_trans (by omega : n*t ≤ X) (Nat.le_mul_of_pos_left X bp))
  have q := hm t X h (by omega)
  rw [Nat.cast_mul] at p
  have z := norm_sub_le_norm_sub_add_norm_sub (J t (a*(b*X))) (a*u*J t (b*X))
    (a*u*(b*v*J t X))
  rw [← mul_sub,norm_mul,norm_mul,Complex.norm_natCast,hu,mul_one] at z
  rw [Nat.mul_assoc,Nat.cast_mul,show (a:ℂ)*b*(u*v)*J t X=a*u*(b*v*J t X) by ring]
  have e : τ*((a:ℝ)+b)*X = δ*X := by unfold τ;rw [div_mul_cancel₀ _ (by positivity)]
  linarith only [z,p,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg a),e]

lemma action.pow (ha : action J a u) (n : ℕ) : action J (a^n) (u^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    refine ⟨by decide,norm_one,fun δ hd => ⟨0,fun t X _ _ => ?_⟩⟩
    rw [one_mul,Nat.cast_one,one_mul,one_mul,sub_self,norm_zero]
    positivity
  | succ k ih => rw [pow_succ,pow_succ];exact ih.mul ha

lemma actor (h : mixed 1 a) (h₂ : action J 2 u) (h₃ : action J 3 v) :
    ∃ z, action J a z := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨_,(h₂.pow (1*i)).mul (h₃.pow j)⟩

lemma separation {η δ : ℝ} (he : 0 < η) (hd : 0 < δ) (h : regular J) (w : active J η)
    (ha : action J a u) (hb : action J b v)
    (ab : a ≤ b) (ba : (b:ℝ) ≤ (1+δ)*a) : ‖u-v‖ ≤ 4/η*δ := by
  obtain ⟨ap,hu,A⟩ := ha
  obtain ⟨bp,hv,B⟩ := hb
  obtain ⟨n,hn⟩ := A δ hd
  obtain ⟨m,hm⟩ := B δ hd
  obtain ⟨t,X,ht,hX,large⟩ := w (n+m+1)
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hX
  have xp : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have j₁ := hn t X ht (by omega)
  have j₂ := hm t X ht (by omega)
  have d := h.2 t (a*X) (b*X) (Nat.mul_le_mul_right X ab)
  rw [Nat.cast_mul,Nat.cast_mul] at d
  have l : ‖a*u*J t X - b*v*J t X‖ ≤ (b-a:ℝ)*X + 2*δ*X := by
    rw [norm_sub_rev] at j₁
    linarith only [norm_sub_le_norm_sub_add_norm_sub (a*u*J t X) (J t (a*X)) (b*v*J t X),
      norm_sub_le_norm_sub_add_norm_sub (J t (a*X)) (J t (b*X)) (b*v*J t X),d,j₁,j₂]
  have k := norm_sub_le_norm_sub_add_norm_sub (a*u*J t X) (b*v*J t X) (a*v*J t X)
  have f : (a:ℝ) ≤ b := by exact_mod_cast ab
  have g : ‖(b:ℂ)-a‖ = (b:ℝ)-a := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr f)]
  rw [← sub_mul, ← mul_sub, norm_mul,norm_mul,Complex.norm_natCast] at k
  have v₁ : ‖b*v*J t X-a*v*J t X‖ ≤ (b-a:ℝ)*X := by
    rw [← sub_mul,← sub_mul,norm_mul,norm_mul,g,hv,mul_one]
    exact mul_le_mul_of_nonneg_left (h.1 _ _) (sub_nonneg.mpr f)
  have a₁ : (1:ℝ) ≤ a := by exact_mod_cast ap
  have kk := mul_le_mul_of_nonneg_left large.le (by positivity : 0 ≤ (a:ℝ)*‖u-v‖)
  have z := mul_le_mul_of_nonneg_right ba xp.le
  have z' := mul_le_mul_of_nonneg_right a₁ (by positivity : 0 ≤ δ*(X:ℝ))
  rw [div_mul_eq_mul_div,le_div_iff₀ he]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (a:ℝ)*X)
  linarith only [l,k,v₁,kk,z,z']

end Phases
end

open Finset
noncomputable section
namespace Phases

variable {J : Family} {a b c : ℕ} {u v z : ℂ} {η δ : ℝ}

def bound (η : ℝ) := Real.pi * (4/η)
lemma bound_pos (he : 0 < η) : 0 < bound η :=
  mul_pos Real.pi_pos (by positivity)

lemma slope (he : 0 < η) (h : regular J) (w : active J η)
    (ha : action J a u) (hb : action J b v)
    (hr : 1 < (a:ℝ)/b) (hr' : (a:ℝ)/b ≤ 2) :
    ∃ L : ℝ, |L| ≤ bound η ∧ angle (L*Real.log ((a:ℝ)/b)) = u/v := by
  have bp := hb.1
  have bp' : (0:ℝ) < b := Nat.cast_pos.mpr bp
  have d := Real.log_pos hr
  have e : b ≤ a := Nat.cast_le.mp ((one_lt_div bp').mp hr).le
  have e' : (a:ℝ) ≤ (1+2*Real.log ((a:ℝ)/b))*b := by
    rw [← div_le_iff₀ bp']
    linarith only [log_low hr hr']
  have s := separation he (by positivity) h w hb ha e e'
  rw [norm_sub_rev] at s
  have n : ‖u/v‖ = 1 := by rw [norm_div,ha.2.1,hb.2.1,div_one]
  have vn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hb.2.1];norm_num)
  have k := arc_len n
  rw [div_sub_one vn,norm_div,hb.2.1,div_one] at k
  refine ⟨Complex.arg (u/v)/Real.log ((a:ℝ)/b),?_,?_⟩
  · rw [abs_div,abs_of_pos d,div_le_iff₀ d,bound]
    linarith only [k,mul_le_mul_of_nonneg_left s Real.pi_pos.le]
  · rw [div_mul_cancel₀ _ d.ne']
    exact arg n

lemma norm_ratio {r s q : ℂ} (hs : ‖s‖ = 1) :
    ‖r/s-q‖ = ‖r-q*s‖ := by
  have n : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs];norm_num)
  have eq : r/s-q = (r-q*s)/s := by rw [sub_div,mul_div_cancel_right₀ _ n]
  rw [eq,norm_div,hs,div_one]

lemma project (he : 0 < η) (hd : 0 < δ) (h : regular J) (w : active J η)
    (ha : action J a u) (hb : action J b v) (hc : action J c z)
    (hr : 1 < (a:ℝ)/b) (hr' : (a:ℝ)/b ≤ 1+δ)
    (L : ℝ) (hL : |L| ≤ bound η) (hl : angle (L*Real.log ((a:ℝ)/b)) = u/v) :
    ‖angle (L * Real.log c) - z‖ ≤ (bound η + 4/η)*δ := by
  have ap := ha.1
  have bp := hb.1
  have cp := hc.1
  let r := (a:ℝ)/b
  have rpos : 0 < r := zero_lt_one.trans hr
  obtain ⟨n,hn,hN⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ c by exact_mod_cast cp) hr
  have v₁ : a^n ≤ c*b^n := by
    rw [div_pow,div_le_iff₀ (by positivity)] at hn
    exact_mod_cast hn
  have v₂ : ((c*b^n:ℕ):ℝ) ≤ (1+δ)*(a^n:ℕ) := by
    rw [pow_succ] at hN
    have h' := hN.le.trans (mul_le_mul_of_nonneg_left hr' (pow_nonneg rpos.le n))
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h'
    push_cast
    rwa [mul_comm (1+δ)]
  have s := separation he hd h w (ha.pow n) (hc.mul (hb.pow n)) v₁ v₂
  have ratio : ‖(u/v)^n-z‖ ≤ 4/η*δ := by
    rw [div_pow,norm_ratio (hb.pow n).2.1]
    exact s
  have h1 := Real.log_le_log (pow_pos rpos n) hn
  have h2 := Real.log_le_log (Nat.cast_pos.mpr cp) hN.le
  rw [Real.log_pow] at h1 h2
  rw [Nat.cast_add,Nat.cast_one] at h2
  have diff : |Real.log c - (n:ℝ)*Real.log r| ≤ δ := by
    have e : Real.log r ≤ δ := (Real.log_le_sub_one_of_pos rpos).trans (by unfold r;linarith only [hr'])
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith only [h2,e]
  have dis := angle_shift (L * Real.log c) ((n:ℝ)*(L*Real.log r))
  rw [phase_pow,show angle (L*Real.log r) = u/v from hl,
    show L*Real.log c - n*(L*Real.log r) = L*(Real.log c-n*Real.log r) by ring,abs_mul] at dis
  have t := dis.trans (mul_le_mul hL diff (abs_nonneg _) (bound_pos he).le)
  linarith only [norm_sub_le_norm_sub_add_norm_sub (angle (L * Real.log c)) ((u/v)^n) z,t,ratio]

end Phases
end

open Finset
noncomputable section
namespace Phases

theorem rigidity {J : Family} {z v : ℂ} (h : regular J) (h₂ : action J 2 z)
    (h₃ : action J 3 v) (contr : ¬ damped J) :
    ∃ L : ℝ, z = angle (L * Real.log 2) ∧ v = angle (L * Real.log 3) := by
  unfold damped at contr
  push Not at contr
  obtain ⟨η,he,w⟩ := contr
  let B := bound η
  have bp : 0 < B := bound_pos he
  let f := fun L : ℝ => ‖angle (L * Real.log 2) - z‖ + ‖angle (L * Real.log 3) - v‖
  have cf : Continuous f := by unfold f angle;fun_prop
  have nt : (Set.Icc (-B) B).Nonempty := ⟨0,neg_nonpos.mpr bp.le,bp.le⟩
  obtain ⟨x,_,minx⟩ := isCompact_Icc.exists_isMinOn nt cf.continuousOn
  have small : f x ≤ 0 := by
    by_contra! ne
    let C := B + 4/η
    have cp : 0 < C := by unfold C;positivity
    let δ := min 1 (f x / (4*C))
    have hd : 0 < δ := by unfold δ;positivity
    have d1 : δ ≤ 1 := min_le_left _ _
    have d2 : δ * (4*C) ≤ f x := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right _ _)
    obtain ⟨a,b,ha,hb,r1,rδ⟩ := ratio_exists (by decide : 0 < 1) hd
    obtain ⟨u,hu⟩ := actor ha h₂ h₃
    obtain ⟨q,hq⟩ := actor hb h₂ h₃
    obtain ⟨L,hL,eq⟩ := slope he h w hu hq r1 (by linarith only [rδ,d1])
    have l := project he hd h w hu hq h₂ r1 rδ L hL eq
    have r := project he hd h w hu hq h₃ r1 rδ L hL eq
    rw [Nat.cast_ofNat] at l r
    have m : f x ≤ f L := minx (show L ∈ Set.Icc (-B) B from abs_le.mp hL)
    have s : f L ≤ 2*C*δ := by unfold f C B;linarith only [l,r]
    linarith only [m,s,d2,ne]
  unfold f at small
  have a : ‖angle (x * Real.log 2) - z‖ = 0 := by
    linarith only [small,norm_nonneg (angle (x*Real.log 2)-z),norm_nonneg (angle (x*Real.log 3)-v)]
  have b : ‖angle (x * Real.log 3) - v‖ = 0 := by
    linarith only [small,a,norm_nonneg (angle (x*Real.log 3)-v)]
  exact ⟨x,(sub_eq_zero.mp (norm_eq_zero.mp a)).symm,(sub_eq_zero.mp (norm_eq_zero.mp b)).symm⟩

theorem nonresonance {J : Family} {z w : ℂ} (h : regular J) (h₂ : action J 2 z)
    (h₃ : action J 3 w⁻¹)
    (nr : ¬ ∃ L : ℝ, z = angle (L * Real.log 2) ∧ w = angle (-(L*Real.log 3))) :
    damped J := by
  by_contra hn
  obtain ⟨L,a,b⟩ := rigidity h h₂ h₃ hn
  apply nr
  refine ⟨L,a,?_⟩
  rw [← inv_inj, b]
  unfold angle
  rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,inv_inv]

end Phases
end

open Finset
noncomputable section
namespace Phases

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def atT (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
def q (h x : ℕ) := ∑ i ∈ range h, atT i x % 2
def first (x t k : ℕ) := atT k x = t ∧ ∀ j : ℕ, j < k → atT j x ≠ t
def tag (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0
def bad (h x : ℕ) := tag (atT h x ≠ atT h (x+1) ∨ q h x ≠ q h (x+1))
def init (t h x : ℕ) := tag (x ≤ t*2^h)
def cnt (n : ℕ) (p : ℕ → Prop) :=
  (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (range n)).card

lemma tag_bounds (P : Prop) : 0 ≤ tag P ∧ tag P ≤ 1 := by
  unfold tag;split <;> norm_num
lemma sum_tag (n : ℕ) (p : ℕ → Prop) :
    (cnt n p : ℝ) = ∑ i ∈ range n, tag (p i) := by
  classical
  rw [cnt,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold tag
  split_ifs <;> simp

lemma after (j h x : ℕ) : atT (h+j) x = atT j (atT h x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

lemma first_split (t x h j : ℕ) (clean : ∀ k < h, atT k x ≠ t) :
    first x t (h+j) ↔ first (atT h x) t j := by
  unfold first
  rw [after]
  constructor
  · exact fun u => ⟨u.1,fun i hi => by rw [← after];exact u.2 _ (by omega)⟩
  · intro u
    refine ⟨u.1,fun i hi => ?_⟩
    rcases lt_or_ge i h with e|e
    · exact clean _ e
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le e
      rw [after]
      exact u.2 _ (by omega)

lemma q_add (h j x : ℕ) : q (h+j) x = q h x + q j (atT h x) := by
  unfold q
  rw [sum_range_add]
  simp only [after]

lemma floor_bound (k x : ℕ) : x ≤ atT k x * 2^k := by
  induction k with
  | zero => simp [atT]
  | succ k ih =>
    have h : atT k x ≤ atT (k+1) x * 2 := by
      change atT k x ≤ T (atT k x) * 2
      unfold T
      split <;> omega
    rw [pow_succ',← mul_assoc]
    exact ih.trans (Nat.mul_le_mul_right _ h)

lemma clean_above (t h x : ℕ) (hx : t*2^h < x) : ∀ k < h, atT k x ≠ t := by
  intro k hk he
  have e := floor_bound k x
  rw [he] at e
  exact hx.not_ge (e.trans (Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide) hk.le)))

def reaches (x t : ℕ) := ∃ k, atT k x = t
def time (x t : ℕ) : ℕ := by
  classical
  exact if h : reaches x t then Nat.find (show ∃ k, atT k x = t from h) else 0
def score (z w : ℂ) (t x : ℕ) : ℂ := by
  classical
  exact if reaches x t then z^(time x t) * w^(q (time x t) x) else 0
def Jsum (z w : ℂ) (t X : ℕ) := ∑ i ∈ range X, score z w t (i+1)
def V (h X : ℕ) := cnt X (fun i =>
  atT h (i+1) ≠ atT h (i+2) ∨ q h (i+1) ≠ q h (i+2))
def sparse := ∀ δ : ℝ, 0 < δ → ∃ h N : ℕ, ∀ X : ℕ, N ≤ X → (V h X : ℝ) ≤ δ * X

lemma first_time {x t : ℕ} (h : reaches x t) : first x t (time x t) := by
  classical
  unfold time
  rw [dite_eq_left h]
  exact ⟨Nat.find_spec (show ∃ k, atT k x = t from h),
    fun _ u => Nat.find_min (show ∃ k, atT k x = t from h) u⟩

lemma right_time {x t k : ℕ} (h : first x t k) : time x t = k := by
  have e := first_time (show reaches x t from ⟨k,h.1⟩)
  exact le_antisymm (le_of_not_gt fun w => e.2 _ w h.1) (le_of_not_gt fun w => h.2 _ w e.1)

lemma split_score (z w : ℂ) {x t h : ℕ} (cl : ∀ i < h, atT i x ≠ t) :
    score z w t x = z^h*w^(q h x)*score z w t (atT h x) := by
  by_cases e : reaches (atT h x) t
  · have f := (first_split t x h _ cl).mpr (first_time e)
    have rx : reaches x t := ⟨_,f.1⟩
    rw [score,ite_eq_left rx,score,ite_eq_left e,right_time f,q_add,pow_add,pow_add]
    ring
  · have nf : ¬ reaches x t := by
      rintro ⟨k,hk⟩
      have le : h ≤ k := le_of_not_gt fun p => cl k p hk
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
      exact e ⟨j,by rwa [← after]⟩
    rw [score,ite_eq_right nf,score,ite_eq_right e,mul_zero]

lemma single (z w : ℂ) {x t : ℕ} (e : t < x) :
    score z w t x = z*w^(x % 2)*score z w t (T x) := by
  have h : ∀ i < 1, atT i x ≠ t := by
    intro i hi
    have : i = 0 := by omega
    subst i;exact e.ne'
  rw [split_score z w h,pow_one,show q 1 x = x % 2 by simp [q,atT]]
  rfl

variable {z w : ℂ}

lemma bound_one (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (t x : ℕ) : ‖score z w t x‖ ≤ 1 := by
  unfold score
  split
  · simp only [norm_mul,norm_pow,hz,hw,one_pow,mul_one,le_refl]
  · simp

lemma prefixes (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : regular (Jsum z w) := by
  constructor
  · intro t X
    exact (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => bound_one hz hw _ _).trans (by simp))
  · intro t x y le
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    unfold Jsum
    rw [sum_range_add,sub_add_cancel_left,norm_neg,Nat.cast_add]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => bound_one hz hw _ _).trans (by simp))

end Phases
end

open Finset
noncomputable section
namespace Phases

def penalty (t h x : ℕ) := init t h x + bad h x

lemma pnn (t h x : ℕ) : 0 ≤ penalty t h x := by
  unfold penalty init bad
  linarith only [(tag_bounds (x ≤ t*2^h)).1,
    (tag_bounds (atT h x ≠ atT h (x+1) ∨ q h x ≠ q h (x+1))).1]

lemma ordinary {t h x : ℕ} (e : penalty t h x < 1) :
    t*2^h < x ∧ atT h x = atT h (x+1) ∧ q h x = q h (x+1) := by
  unfold penalty init bad tag at e
  split_ifs at e <;> norm_num at e
  grind

lemma aligned {t h x : ℕ} (e : penalty t h x < 1) (z w : ℂ) :
    score z w t x = score z w t (x+1) := by
  obtain ⟨a,b,c⟩ := ordinary e
  rw [split_score z w (clean_above t h x a),split_score z w
    (clean_above t h (x+1) (by omega)),b,c]

lemma big {x t h : ℕ} (a : penalty t h x < 1) : t < x := by
  have e := (ordinary a).1
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right t (by positivity)) e

lemma even_at {t i : ℕ} (a : t < 2*i+2) (z w : ℂ) :
    score z w t (2*i+2) = z*score z w t (i+1) := by
  rw [single z w a,show (2*i+2) % 2 = 0 by omega,pow_zero,mul_one,
    show T (2*i+2)=i+1 by unfold T;split <;> omega]

variable {z w : ℂ}

lemma center (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {t h i : ℕ}
    (e : penalty t h (2*i+1) < 1) :
    score z w t (3*i+2) = w⁻¹*score z w t (i+1) := by
  have u := big e
  have eq := aligned e z w
  rw [single z w u,show (2*i+1) % 2 = 1 by omega,pow_one,
    show T (2*i+1) = 3*i+2 by unfold T;split <;> omega,
    even_at (by omega : t < 2*i+2),mul_assoc] at eq
  have zn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have wn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw];norm_num)
  have v := mul_left_cancel₀ zn eq
  rw [← v, inv_mul_cancel_left₀ wn]

lemma cheap {a b : ℂ} {P : ℝ} (pa : ‖a‖ ≤ 1) (pb : ‖b‖ ≤ 1)
    (nn : 0 ≤ P) (eq : P < 1 → a=b) : ‖a-b‖ ≤ 2*P := by
  rcases lt_or_ge P 1 with e|e
  · rw [eq e,sub_self,norm_zero];positivity
  · linarith only [pa,pb,e,norm_sub_le a b]

lemma cost_edge (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (t h x : ℕ) :
    ‖score z w t x - score z w t (x+1)‖ ≤ 2*penalty t h x :=
  cheap (bound_one hz hw _ _) (bound_one hz hw _ _) (pnn _ _ _) (fun e => aligned e z w)

lemma cost2 (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (t h i : ℕ) :
    ‖score z w t (2*i+1)+score z w t (2*i+2)-2*z*score z w t (i+1)‖ ≤
      2*(penalty t h (2*i+1)+penalty t h (2*i+2)) := by
  have a : ‖z*score z w t (i+1)‖ ≤ 1 := by
    rw [norm_mul,hz,one_mul];exact bound_one hz hw _ _
  have b := cheap (bound_one hz hw t (2*i+2)) a (pnn t h (2*i+2))
    (fun e => even_at (big e) z w)
  have c := cheap (bound_one hz hw t (2*i+1)) a (pnn t h (2*i+1))
    (fun e => (aligned e z w).trans (even_at (by have := big e;omega) z w))
  rw [show ∀ a b d : ℂ, a+b-2*z*d = (a-z*d)+(b-z*d) from fun _ _ _ => by ring]
  exact (norm_add_le _ _).trans (by linarith only [b,c])

lemma cost3 (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (t h i : ℕ) :
    ‖score z w t (3*i+1)+score z w t (3*i+2)+score z w t (3*i+3)-
      3*w⁻¹*score z w t (i+1)‖ ≤
    6*(penalty t h (2*i+1)+penalty t h (2*i+2))+
    2*(penalty t h (3*i+1)+penalty t h (3*i+2)+penalty t h (3*i+3)) := by
  have a : ‖w⁻¹*score z w t (i+1)‖ ≤ 1 := by
    rw [norm_mul,norm_inv,hw,inv_one,one_mul];exact bound_one hz hw _ _
  have b := cheap (bound_one hz hw t (3*i+2)) a (pnn t h (2*i+1)) (center hz hw)
  have c := cost_edge hz hw t h (3*i+1)
  have d := cost_edge hz hw t h (3*i+2)
  rw [norm_sub_rev] at d
  rw [show ∀ a b c y : ℂ, a+b+c-3*w⁻¹*y =
      (a-b)+(c-b)+3*(b-w⁻¹*y) from fun _ _ _ _ => by ring]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [b,c,d,pnn t h (2*i+2),pnn t h (3*i+3),
    norm_add_le (score z w t (3*i+1)-score z w t (3*i+2))
      (score z w t (3*i+3)-score z w t (3*i+2))]

end Phases
end

open Finset
noncomputable section
namespace Phases

def tally (f : ℕ → ℝ) (N : ℕ) := ∑ i ∈ range N, f (i+1)

lemma add_two (f : ℕ → ℝ) (X : ℕ) :
    tally f (2*(X+1)) = tally f (2*X) + f (2*X+1) + f (2*X+2) := by
  unfold tally
  rw [Nat.mul_succ, sum_range_succ,sum_range_succ]

lemma add_three (f : ℕ → ℝ) (X : ℕ) :
    tally f (3*(X+1)) = tally f (3*X) + f (3*X+1) + f (3*X+2) + f (3*X+3) := by
  unfold tally
  rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ]

lemma add_one (f : ℕ → ℝ) (X : ℕ) :
    tally f (X+1) = tally f X + f (X+1) := sum_range_succ _ _

lemma init_cap (t h X : ℕ) : tally (init t h) X ≤ (t:ℝ) * 2^h := by
  have e : tally (init t h) X = (cnt X (fun i => i+1 ≤ t*2^h):ℝ) := (sum_tag _ _).symm
  rw [e]
  have w : cnt X (fun i => i+1 ≤ t*2^h) ≤ t*2^h := by
    refine (card_le_card (t:=range (t*2^h)) ?_).trans (card_range _).le
    intro i hi
    change i ∈ @Finset.filter ℕ (fun j => j + 1 ≤ t * 2 ^ h)
      (fun j => Classical.propDecidable (j+1 ≤ t*2^h)) (range X) at hi
    have h₀ := (@Finset.mem_filter ℕ (fun j => j + 1 ≤ t * 2 ^ h)
      (fun j => Classical.propDecidable (j+1 ≤ t*2^h)) (range X) i).mp hi
    exact mem_range.mpr h₀.2
  exact_mod_cast w

lemma cap (t h X : ℕ) :
    tally (penalty t h) X ≤ (t:ℝ)*2^h+(V h X:ℝ) := by
  have v : (V h X:ℝ) = tally (bad h) X := sum_tag _ _
  rw [v]
  have e : tally (penalty t h) X = tally (init t h) X + tally (bad h) X := by
    simp only [tally,penalty,sum_add_distrib]
  rw [e]
  exact add_le_add_left (init_cap _ _ _) _

variable {z w : ℂ}

lemma sum_two (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (t h X : ℕ) :
    ‖Jsum z w t (2*X)-2*z*Jsum z w t X‖ ≤ 2*tally (penalty t h) (2*X) := by
  induction X with
  | zero => simp [Jsum,tally]
  | succ X ih =>
    have e := cost2 hz hw t h X
    have u : Jsum z w t (2*(X+1)) =
        Jsum z w t (2*X)+score z w t (2*X+1)+score z w t (2*X+2) := by
      rw [Nat.mul_succ];simp only [Jsum,sum_range_succ]
    have v : Jsum z w t (X+1) = Jsum z w t X+score z w t (X+1) := sum_range_succ _ _
    rw [u,v,add_two,show ∀ x y a b d : ℂ, x+a+b-2*z*(y+d) =
      (x-2*z*y)+(a+b-2*z*d) from fun _ _ _ _ _ => by ring]
    exact (norm_add_le _ _).trans (by linarith only [e,ih])

lemma sum_three (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (t h X : ℕ) :
    ‖Jsum z w t (3*X)-3*w⁻¹*Jsum z w t X‖ ≤
      6*tally (penalty t h) (2*X)+2*tally (penalty t h) (3*X) := by
  induction X with
  | zero => simp [Jsum,tally]
  | succ X ih =>
    have e := cost3 hz hw t h X
    have u : Jsum z w t (3*(X+1)) = Jsum z w t (3*X)+score z w t (3*X+1)+
        score z w t (3*X+2)+score z w t (3*X+3) := by
      rw [Nat.mul_succ];simp only [Jsum,sum_range_succ]
    have v : Jsum z w t (X+1) = Jsum z w t X+score z w t (X+1) := sum_range_succ _ _
    rw [u,v,add_two,add_three,show ∀ x y a b c d : ℂ, x+a+b+c-3*w⁻¹*(y+d) =
      (x-3*w⁻¹*y)+(a+b+c-3*w⁻¹*d) from fun _ _ _ _ _ _ => by ring]
    exact (norm_add_le _ _).trans (by linarith only [e,ih])

lemma joint (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (s : sparse) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ t X : ℕ, 0 < t → K*t ≤ X →
    ‖Jsum z w t (2*X)-2*z*Jsum z w t X‖ ≤ δ*X ∧
    ‖Jsum z w t (3*X)-3*w⁻¹*Jsum z w t X‖ ≤ δ*X := by
  obtain ⟨h,N,hN⟩ := s (δ/36) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (36*(2:ℝ)^h/δ)
  refine ⟨N+n,fun t X ht hX => ?_⟩
  rw [Nat.add_mul] at hX
  have lt : N ≤ X := (Nat.le_mul_of_pos_right N ht).trans (by omega)
  have a := hN (2*X) (by omega)
  have b := hN (3*X) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at a b
  have z₁ := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp hn).le (Nat.cast_nonneg t)
  have z₂ : (n:ℝ)*t ≤ X := by exact_mod_cast (by omega : n*t ≤ X)
  have z₃ := mul_le_mul_of_nonneg_left z₂ hd.le
  have x : 0 ≤ δ*(X:ℝ) := by positivity
  constructor
  · linarith only [sum_two hz hw t h X,cap t h (2*X),a,z₁,z₃,x]
  · linarith only [sum_three hz hw t h X,cap t h (2*X),cap t h (3*X),a,b,z₁,z₃,x]

theorem main (s : sparse) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (nr : ¬ ∃ a : ℝ, z = angle (a*Real.log 2) ∧ w = angle (-(a*Real.log 3))) :
    damped (Jsum z w) := by
  apply nonresonance (prefixes hz hw) _ _ nr
  · refine ⟨by decide,hz,fun δ hd => ?_⟩
    obtain ⟨K,hK⟩ := joint hz hw s δ hd
    refine ⟨K,fun t X ht hX => ?_⟩
    rw [Nat.cast_ofNat]
    exact (hK t X ht hX).1
  · refine ⟨by decide,by rw [norm_inv,hw,inv_one],fun δ hd => ?_⟩
    obtain ⟨K,hK⟩ := joint hz hw s δ hd
    refine ⟨K,fun t X ht hX => ?_⟩
    rw [Nat.cast_ofNat]
    exact (hK t X ht hX).2

end Phases
end

theorem Conjectures.Collatz.BasinJointCharacters : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let q : ℕ → ℕ → ℕ := fun h x => ∑ i ∈ Finset.range h, (Tn i x % 2); let V : ℕ → ℕ → ℕ := fun h X => cnt X (fun i => Tn h (i + 1) ≠ Tn h (i + 2) ∨ q h (i + 1) ≠ q h (i + 2)); let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let angle : ℝ → ℂ := fun a => Complex.exp ((a : ℂ) * Complex.I); let u : ℕ → ℕ → ℕ := fun x t => if h : R x t then Nat.find (show ∃ k : ℕ, Tn k x = t from h) else 0; let J : ℂ → ℂ → ℕ → ℕ → ℂ := fun z w t X => ∑ i ∈ Finset.range X, if R (i + 1) t then z ^ (u (i + 1) t) * w ^ (q (u (i + 1) t) (i + 1)) else 0; (∀ ε : ℝ, 0 < ε → ∃ h N : ℕ, ∀ X : ℕ, N ≤ X → (V h X : ℝ) ≤ ε * X) → ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → (¬ ∃ a : ℝ, z = angle (a * Real.log 2) ∧ w = angle (-(a * Real.log 3))) → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ t X : ℕ, 0 < t → K * t ≤ X → ‖J z w t X‖ ≤ ε * X)) := by
  classical
  intro T Tn cnt q V R F angle u J
  exact Phases.main
