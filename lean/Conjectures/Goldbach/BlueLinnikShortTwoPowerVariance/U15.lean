import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U14
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger015 for the common LinnikFiveUnconditional environment.

/- StreamCauchy -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}

lemma ridge_sizes (d h : ℕ) (f : Dom n N → ℝ) :
    wsize (omegaW n.factorial) (shift (ray _ d h) f) ≤ wsize (ridge n _ d h) f ∧
    Model.size f ≤ wsize (ridge n _ d h) f := by
  have he : wheelRaw n (wheel n.factorial*N) = omegaW n.factorial := funext wheelRaw_eq
  rw [←he]
  refine ⟨(shift_energy _ (raw_nn _ _) _).trans ?_,?_⟩
  · exact expect_le_expect fun _ _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (sq_nonneg _)
  exact expect_le_expect fun x _ => le_mul_of_one_le_left (sq_nonneg _) (ridge_pos n _ d h x)

lemma color_shift [NeZero X] (l : (ZMod w)ˣ) (d h : ℕ) (x : ZMod X) :
    shift (-(ray X d h)) (P X*color l) x ^ 2 ≤
      (w.totient:ℝ)^2 * shift (-(ray X d h)) (P X) x ^ 2 := by
  rw [←mul_pow]
  apply pow_le_pow_left₀ (shift_positive _ (fun y => mul_nonneg (P_range y).1 (color_nn l y)) _)
  exact (le_abs_self _).trans ((shift_scaled _ (fun y => (P_range y).1) (color_cube l) x).trans_eq
    (mul_comm ..))

lemma moved_price [NeZero X] (l : (ZMod w)ˣ) (d h : ℕ)
    (hu : Model.size (shift (-(ray X d h)) (P X)) ≤ D) (f : ZMod X → ℝ) :
    pair (P X*color l) (shift (ray X d h) f) ^ 2 ≤
      ((w.totient:ℝ)^2 * D) * Model.size f := by
  rw [pair_adj,pair_symm]
  refine (expect_mul_sq_le_sq_mul_sq univ _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (size_nn f))
  refine (expect_le_expect fun x _ => color_shift l d h x).trans ?_
  rw [←mul_expect]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)


end
end Linnik2.Cubes.Full.Half

end

/- StreamTemper -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}

theorem tempered (w : ℕ) (hd : 0 < d) (hh : 0 < h) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ l : (ZMod w)ˣ, ∀ F : Dom n N → ℝ, wsize (localWheel n N l) F ≤ 5 →
      Tempered n N d h (localPrime n N l-localWheel n N l*F) R := by
  obtain ⟨D,hD,hp₀⟩ := prime_marginal hd hh (by decide : 2 ≤ 8)
  let c := ((w.totient:ℝ)^2 * (2+D))+1
  have hc : 0 < c := by unfold c;positivity
  refine ⟨3*(c+(w.totient:ℝ)^2+5*w.totient),by positivity,?_⟩
  intro n
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hp₀ n,ht.eventually (PNT zero_lt_one)] with N hN hp
  intro _ l F hF
  have h₀ : ∀ x, 0 ≤ P (wheel n.factorial*N) x := fun x => (P_range x).1
  have hw : ∀ x : Dom n N, 0 ≤ omegaW n.factorial x := fun x => scale_nn _ _
  constructor
  · intro f
    refine local_abs l hF f ?_ (le_add_of_nonneg_right (wsize_nn h₀ _))
    refine (wcs h₀ _ _).trans (mul_le_mul ?_ (le_add_of_nonneg_left (wsize_nn hw _))
      (wsize_nn h₀ f) hc.le)
    refine (wsize_bounded h₀ (color_cube l)).trans ?_
    have hu := (abs_le.mp hp).2
    unfold c
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (w.totient:ℝ)),
      mul_nonneg (sq_nonneg (w.totient:ℝ)) hD.le]
  intro f
  obtain ⟨h₁,h₂⟩ := ridge_sizes d h f
  refine local_abs l hF _ ?_ h₁
  refine (moved_price l d h (D:=D) hN f).trans (mul_le_mul ?_ h₂ (size_nn f) hc.le)
  unfold c
  linarith only [sq_nonneg (w.totient:ℝ)]


end
end Linnik2.Cubes.Full.Half

end

/- StreamPass -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}

theorem Tempered.pass (hr : 0 < R) (hz : Tempered n N d h Z R)
    {u f g v : Dom n N → ℝ} (hv : v ∈ Cube (Dom n N) 1)
    (h₁ : Twin n N (shift (ray _ d h) (u-v*f)) (ε^2/(8*R)))
    (h₂ : wsize (ridge n _ d h) (f-g) ≤ ε^2/(8*R)) (he : 0 < ε) :
    |pair Z (shift (ray _ d h) (u-v*g))| ≤ ε := by
  have hj : (u-v*g) = (u-v*f) + v*(f-g) := by rw [mul_sub];abel
  have hq : wsize (ridge n _ d h) (v*(f-g)) ≤ ε^2/(8*R) :=
    (wsize_damp (fun x => zero_le_one.trans (ridge_pos n _ d h x)) hv _).trans h₂
  have h₃ := (hz.base _).trans (mul_le_mul_of_nonneg_left (add_le_add h₁.1 h₁.2) hr.le)
  have h₄ := (hz.moved _).trans (mul_le_mul_of_nonneg_left hq hr.le)
  have sm {t : ℝ} (ht : t^2 ≤ R*(ε^2/(8*R)+ε^2/(8*R))) : |t| ≤ ε/2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ ε/2)).mp
    rw [sq_abs]
    exact ht.trans_eq (by field_simp;ring)
  have e := sm (h₄.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity : 0 ≤ ε^2/(8*R))) hr.le))
  have eq (a b : Dom n N → ℝ) : pair Z (a+b) = pair Z a + pair Z b := by
    simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib]
  rw [hj,map_add,eq]
  exact (abs_add_le _ _).trans ((add_le_add (sm h₃) e).trans_eq (add_halves ε))


end
end Linnik2.Cubes.Full.Half

end

/- StreamMove -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}

theorem substitute [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) (m : ℕ) (hr : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∃ g ∈ Cube (Dom n N) D, ∃ v ∈ Cube (Dom n N) 1, Invariant (wheel r.factorial) v ∧
    ∀ Z : Dom n N → ℝ, Tempered n N d h Z R →
      |pair Z (shift (ray _ d h) (weave b a u-v*strideTest _ d m h g))| ≤ ε := by
  have hδ : 0 < ε^2/(8*R) := by positivity
  obtain ⟨q,A,hA,hq⟩ := reduced_weave hb hk hd hh hδ
  obtain ⟨D,hD,h₀⟩ := ray_image m hd hh hA hδ
  refine ⟨D,hD,?_⟩
  filter_upwards [h₀,eventually_ge_atTop q] with r h₁ hqr
  filter_upwards [hq,eventually_ge_atTop r] with n hn hrn
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,ht.eventually (h₁ n hrn)] with N hN hX
  intro _ a ha hₐ u hu
  obtain ⟨f,hf,hf'⟩ := hN a ha hₐ u hu
  have hx : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  obtain ⟨g,hg,v,hv,hv',hv''⟩ := hX hx f hf
  let chi := (ridge q (wheel n.factorial*N) d h)⁻¹
  have hc : chi ∈ Cube (Dom n N) 1 := ridge_contraction _ _ _ _
  have hi := inv_widen (wheel_chain hqr)
    (ridge_inverse_period ((wheel_chain (hqr.trans hrn)).trans hx) d h)
  refine ⟨g,hg,chi*v,by simpa only [one_mul] using cube_mult hc hv,inv_times hi hv',?_⟩
  intro Z hz
  rw [mul_assoc chi]
  exact hz.pass hr hc hf' hv'' he


end
end Linnik2.Cubes.Full.Half

end

/- WeirLabels -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

def tags (d h : ℕ) (z : WordSpace b m) (i : Fin m) := h*2^(d*(z i).val)

lemma tags_ok (hd : 0 < d) (hh : 0 < h) (z : WordSpace b m) (i : Fin m) :
    0 < tags d h z i ∧ tags d h z i ≤ h*2^(d*b) :=
  ⟨Nat.mul_pos hh (by positivity),Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left (z i).isLt hd).le)⟩

def chopped (X d b m h : ℕ) (f : ZMod X → ℝ) :=
  strides (span (d*b) X*b) d m h f

lemma chop_eq (d b m h : ℕ) (f : ZMod X → ℝ) (x : ZMod X) :
    chopped X d b m h f x = 𝔼 z : WordSpace b m, fullTest X (d*b) (tags d h z) f x := by
  rw [chopped,split_stride,batch]
  refine expect_congr rfl fun z _ => expect_congr rfl fun v _ => ?_
  refine congrArg f (congrArg (x+·) (congrArg Nat.cast ?_))
  apply sum_congr rfl
  intro i _
  rw [Mixed.fee,strideLabels,tags,pow_succ,pow_succ]
  ring

lemma chop_mask (hw : w ∣ wheel (d*b)) (hv : Invariant w v) (m h : ℕ)
    (f : ZMod X → ℝ) (x : ZMod X) :
    (v * chopped X d b m h f) x =
      𝔼 z : WordSpace b m, fullTest X (d*b) (tags d h z) (colorInput v (tags d h z) f) x := by
  simp only [Pi.mul_apply,chop_eq,multicolor hw hv,mul_expect]


end
end Linnik2.Cubes.Full.Half

end

/- WeirMask -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

def Reads [NeZero X] (r m C : ℕ) (D ε : ℝ) (V : ZMod X → ℝ) :=
  ∀ a : Fin m → ℕ, (∀ i, 0 < a i ∧ a i ≤ C) →
    ∀ u ∈ Cube (ZMod X) D, |pair V (fullTest X r.factorial a u)| ≤ ε

lemma dye_limit (hv : v ∈ Cube (ZMod X) 1) (hf : f ∈ Cube (ZMod X) D) (a : Fin m → ℕ) :
    colorInput v a f ∈ Cube (ZMod X) D := by
  refine cube.mpr fun x => ?_
  rw [colorInput,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hv _)).trans (cube.mp hf _)

lemma Reads.chop [NeZero X] [NeZero (span d X)] [NeZero b]
    (H : Reads r m C D ε V) (hd : 0 < d) (hh : 0 < h) (hb : d*b=r.factorial)
    (hc : h*2^r.factorial ≤ C)
    (hv : v ∈ Cube (ZMod X) 1) (hi : Invariant (wheel r.factorial) v) (hf : f ∈ Cube (ZMod X) D) :
    |pair V (shift (ray X d h) (v*chopped X d b m h f))| ≤ ε := by
  have hw : wheel r.factorial ∣ wheel (d*b) := by rw [hb]
  rw [pair_adj]
  simp only [Model.pair,chop_mask hw hi,expect_mul]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun z _ => ?_)
  change |pair (shift (multiSteps X (d*b) (tags d h z)) (colorInput v (tags d h z) f))
    (shift (-(ray X d h)) V)| ≤ ε
  rw [←pair_adj,shift_cross,hb]
  refine H (tags d h z) (fun i => ?_) _ (cube_shift _ (dye_limit hv hf _))
  rw [←hb] at hc
  exact ⟨(tags_ok hd hh z i).1,(tags_ok hd hh z i).2.trans hc⟩


end
end Linnik2.Cubes.Full.Half

end

/- WeirRound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

lemma chop_round (k : ℕ) (hd : 0 < d) (hb : 0 < b) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 0 < span (d*b) X ∧ 0 < span d X ∧
      ∀ (h : ℕ) (f : ZMod X → ℝ), (∀ x, |f x| ≤ D) → ∀ x,
      |strideTest X d k h f x - chopped X d b k h f x| ≤ ε := by
  let δ := ε/((k:ℝ)+1)
  have hδ : 0 < δ := by unfold δ;positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows hd)
  filter_upwards [(span_grows (Nat.mul_pos hd hb)).eventually_ge_atTop 1,
    (span_grows hd).eventually_ge_atTop 1,ht.eventually_ge_atTop (2*b*D/δ)]
    with X ha hm hc
  refine ⟨ha,hm,?_⟩
  intro h f hf x
  let : NeZero (span (d*b) X*b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨hu,hl⟩ := stride_compare hd hb X
  have hv : 2 * (↑(span d X-span (d*b) X*b:ℕ):ℝ)*D ≤ δ*(span d X:ℝ) := by
    have e : 2*(b:ℝ)*D ≤ (span d X:ℝ)*δ := (div_le_iff₀ hδ).mp hc
    rw [mul_comm δ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) zero_le_two) hD.le).trans e
  refine (strides_delta h k hf hu hv x).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- WeirError -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

lemma Tempered.bounded (hz : Tempered n N d h Z R) (hr : 0 < R)
    (hp : (𝔼 x : Dom n N, P _ x) ≤ 2)
    {f : Dom n N → ℝ} (hf : f ∈ Cube (Dom n N) δ) :
    |pair Z f| ≤ (R+1)*|δ| := by
  have hw := wsize_bounded (w:=omegaW n.factorial) (fun _ => scale_nn _ _) hf
  rw [wheel_mean (Nat.factorial_pos n)] at hw
  have hu := (wsize_bounded (fun x => (P_range x).1) hf).trans
    (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
  apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ (R+1)*|δ| by positivity)).mp
  rw [sq_abs,mul_pow,sq_abs]
  refine (hz.base f).trans ((mul_le_mul_of_nonneg_left (add_le_add hw hu) hr.le).trans ?_)
  have he := mul_nonneg (sq_nonneg (R-1)) (sq_nonneg δ)
  linarith only [he,mul_nonneg hr.le (sq_nonneg δ)]

lemma pair_undo [NeZero X] (f g v : ZMod X → ℝ) (d h : ℕ) :
    pair v (shift (ray _ d h) f) - pair v (shift (ray _ d h) g) =
      pair v (shift (ray _ d h) (f-g)) := by
  rw [map_sub]
  simp only [Model.pair,Pi.sub_apply,mul_sub,expect_sub_distrib]


end
end Linnik2.Cubes.Full.Half

end

/- WeirFlat -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

theorem finish_chop (hd : 0 < d) (hh : 0 < h) (h₀ : d*b=r.factorial)
    (hr : 0 < R) (hD : 0 < D) (he : 0 < ε) (m n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ Z : Dom n N → ℝ, Tempered n N d h Z R → Reads r m (h*2^r.factorial) D ε Z →
    ∀ g ∈ Cube (Dom n N) D, ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel r.factorial) v →
    |pair Z (shift (ray _ d h) (v*strideTest _ d m h g))| ≤ ε+ε := by
  have hb : 0 < b := Nat.pos_of_mul_pos_left (h₀.symm ▸ Nat.factorial_pos r : 0 < d*b)
  let δ := ε/(R+1)
  have hδ : 0 < δ := by unfold δ;positivity
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [ht.eventually (chop_round m hd hb hD hδ),ht.eventually (PNT zero_lt_one)]
    with N hN hp
  intro _ Z hz hT g hg v hv hi
  let : NeZero b := ⟨hb.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hN.2.1.ne'⟩
  have hf : strideTest _ d m h g-chopped _ d b m h g ∈ Cube (Dom n N) δ :=
    cube.mpr (hN.2.2 h g (cube.mp hg))
  have hv' := cube_mult hv hf
  rw [one_mul,mul_sub] at hv'
  have hp' : (𝔼 x : Dom n N, P _ x) ≤ 2 := by linarith only [(abs_le.mp hp).2]
  have he' := hz.bounded hr hp' (cube_shift (ray _ d h) hv')
  rw [abs_of_pos hδ,show (R+1)*δ=ε from mul_div_cancel₀ _ (by positivity),←pair_undo] at he'
  have hh' := hT.chop hd hh h₀ le_rfl hv hi hg
  exact (abs_sub_abs_le_abs_sub _ _).trans he' |> sub_le_iff_le_add.mp |>.trans
    (add_le_add le_rfl hh')


end
end Linnik2.Cubes.Full.Half

end

/- WeirShort -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

theorem reads_short [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) (m : ℕ) (hr : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ Z : Dom n N → ℝ, Tempered n N d h Z R → Reads r m (h*2^r.factorial) D (ε/3) Z →
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    |pair Z (shift (ray _ d h) (weave b a u))| ≤ ε := by
  have hη : 0 < ε/3 := by positivity
  obtain ⟨D,hD,H⟩ := substitute hb hk hd hh hη m hr
  refine ⟨D,hD,?_⟩
  filter_upwards [H,eventually_ge_atTop d] with r h₀ hdr
  obtain ⟨c,hc⟩ := Nat.dvd_factorial hd hdr
  filter_upwards [h₀] with n hn
  filter_upwards [hn,finish_chop hd hh hc.symm hr hD hη m n] with N hN hp
  intro _ Z hz hT a ha h₁ u hu
  obtain ⟨g,hg,v,hv,hi,hv'⟩ := hN a ha h₁ u hu
  have hm := hv' Z hz
  rw [←pair_undo] at hm
  have h := hp Z hz hT g hg v hv hi
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hm)).trans
    ((add_le_add le_rfl h).trans_eq (by ring))


end
end Linnik2.Cubes.Full.Half

end

/- WeirRead -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

abbrev Table (m C : ℕ) := Fin m → Fin C
def label (i : Table m C) (j : Fin m) := (i j).val + 1

lemma label_positive (i : Table m C) (j : Fin m) : 0 < label i j := by unfold label;omega

lemma label_of (a : Fin m → ℕ) (ha : ∀ j, 0 < a j ∧ a j ≤ C) :
    ∃ i : Table m C, label i = a := by
  refine ⟨fun j => ⟨a j - 1, by have := ha j;omega⟩,?_⟩
  exact funext fun j => Nat.sub_add_cancel (ha j).1

theorem read_of_cost [NeZero X] (hD : 0 < D) (he : 0 < ε)
    (ht : 2 * (5*D/ε) * (∑ i : Table m C, Model.mass
        (shift (-(multiSteps X r.factorial (label i))) V)) ≤ 5) :
    Reads r m C D ε V := by
  intro a ha u hu
  obtain ⟨i,rfl⟩ := label_of a ha
  change |pair V (shift (multiSteps X r.factorial (label i)) u)| ≤ ε
  rw [pair_adj]
  let c (i : Table m C) := Model.mass (shift (-(multiSteps X r.factorial (label i))) V)
  have h₁ (j) : 0 ≤ c j := expect_nonneg fun _ _ => abs_nonneg _
  have h₂ := (physical (g:=shift (-(multiSteps X r.factorial (label i))) V) hu).trans
    (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => h₁ j) (mem_univ i)) hD.le)
  apply h₂.trans
  change 2 * (5*D/ε) * (∑ j, c j) ≤ 5 at ht
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ he] at ht
  linarith only [ht,he]


end
end Linnik2.Cubes.Full.Half

end

/- WeirSolve -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

def errorSignal (n N : ℕ) (l : (ZMod w)ˣ) (F : Dom n N → ℝ) :=
  localPrime n N l - localWheel n N l * F

theorem solve_read [NeZero w] (l : (ZMod w)ˣ) (hw : w ∣ wheel r.factorial)
    (hm : 16384 < m) (C : ℕ) (hD : 0 < D) (he : 0 < ε) (hη : 0 < η) (hu : η ≤ 0.7) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    ∃ u : Table m C → Dom n N → ℝ, (∀ i x, |u i x| ≤ 5*D/ε) ∧
      wsize (localWheel n N l) (rowSum r.factorial label u) ≤ 4.287 + η ∧
      Reads r m C D ε (errorSignal n N l (rowSum r.factorial label u)) := by
  have h : 0 < 5*D/ε := by positivity
  filter_upwards [signal_list l (Nat.factorial_pos r) hw hm
    (label_positive (C:=C)) h.le hη] with n hn
  filter_upwards [hn] with N hN
  intro _ ht
  obtain ⟨u,h₁,h₂⟩ := hN ht
  refine ⟨u,h₁,(le_add_of_nonneg_left ?_).trans h₂,read_of_cost hD he ?_⟩
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _)
  have h₃ : ∀ x : Dom n N, 0 ≤ localWheel n N l x :=
    fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
  exact le_trans ((le_add_of_nonneg_right (wsize_nn h₃ _)).trans h₂) (by linarith only [hu])


end
end Linnik2.Cubes.Full.Half

end

/- WeirDemand -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

lemma Reads.mono [NeZero X] (hv : Reads r m C D ε V) (hc : H ≤ C) (hR : R ≤ D) (he : ε ≤ η) :
    Reads r m H R η V :=
  fun a ha u hu => (hv a (fun i => ⟨(ha i).1,(ha i).2.trans hc⟩) u (cube_bigger hu hR)).trans he

abbrev Demand := ∀ n N : ℕ, (Dom n N → ℝ) → Prop

def Accessible (w m : ℕ) (p : Demand) :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ [NeZero N], ∀ l : (ZMod w)ˣ, ∀ F : Dom n N → ℝ, wsize (localWheel n N l) F ≤ 5 →
    Reads r m (L*2^r.factorial) L (1/L) (errorSignal n N l F) →
    p n N (errorSignal n N l F)

theorem Accessible.all {p : J → Demand} (ht : ∀ j, Accessible w m (p j)) :
    Accessible w m (fun n N Z => ∀ j, p j n N Z) := by
  unfold Accessible at *
  choose L hL h using ht
  let M := (∑ j, L j)+1
  have hp : 0 < M := Nat.succ_pos _
  refine ⟨M,hp,?_⟩
  filter_upwards [eventually_all.mpr h] with r hr
  filter_upwards [eventually_all.mpr hr] with n hn
  filter_upwards [eventually_all.mpr hn] with N hN
  intro _ l F hF hZ j
  have hj : L j ≤ M := (line_sum L j).trans (Nat.le_succ _)
  have hj' : (L j:ℝ) ≤ M := Nat.cast_le.mpr hj
  exact hN j l F hF (hZ.mono (Nat.mul_le_mul_right _ hj) hj'
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr (hL j)) hj'))


end
end Linnik2.Cubes.Full.Half

end

/- WeirAccessible -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

def Tested (I : Type*) [Fintype I] (b k d h : ℕ) (ε : ℝ) : Demand :=
  fun n N Z => ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    |pair Z (shift (ray _ d h) (weave b a u))| ≤ ε

theorem tested (w m : ℕ) [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    Accessible w m (Tested I b k d h ε) := by
  obtain ⟨R,hR,h₀⟩ := tempered w hd hh
  obtain ⟨D,hD,h₁⟩ := reads_short hb hk hd hh he m hR
  obtain ⟨L,hL⟩ := exists_nat_gt (D+3/ε)
  have hu : D < L := (lt_add_of_pos_right _ (by positivity : (0:ℝ)<3/ε)).trans hL
  let A := L+h
  have hl : 0 < L := Nat.cast_pos.mp (hD.trans hu)
  have hl' : (L:ℝ) ≤ A := Nat.cast_le.mpr (Nat.le_add_right ..)
  have he' : 1/(A:ℝ) ≤ ε/3 := by
    have h' : 3/ε < (A:ℝ) := lt_of_lt_of_le (by linarith only [hD,hL]) hl'
    have ha : 0 < (A:ℝ) := (hD.trans hu).trans_le hl'
    exact (div_le_div_iff₀ ha (by norm_num : (0:ℝ)<3)).mpr (by
      linarith only [(div_lt_iff₀ he).mp h'])
  refine ⟨A,hl.trans_le (Nat.le_add_right ..),?_⟩
  filter_upwards [h₁] with r hr
  filter_upwards [hr] with n hn
  filter_upwards [hn,h₀ n] with N hN hp
  intro _ l F hF hZ _
  exact hN _ (hp l F hF) (hZ.mono (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) (hu.le.trans hl') he')


end
end Linnik2.Cubes.Full.Half

end

/- WeirActual -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

theorem Accessible.model {p : Demand} [NeZero w] (l : (ZMod w)ˣ)
    (hw : w ∣ wheel s.factorial) (hm : 16384 < m) (hp : Accessible w m p) (he : 0 < ε) :
    ∃ r C : ℕ, ∃ R : ℝ, s ≤ r ∧ 0 < R ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    ∃ u : Table m C → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) ∧
      wsize (localWheel n N l) (rowSum r.factorial label u) ≤ 4.287 + ε ∧
      p n N (errorSignal n N l (rowSum r.factorial label u)) := by
  obtain ⟨L,hL,h₀⟩ := hp
  obtain ⟨r,hr,hs⟩ := (h₀.and (eventually_ge_atTop s)).exists
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr hL
  have hq : 0 < 1/(L:ℝ) := by positivity
  let η := min ε 0.7
  have hη : 0 < η := lt_min he (by norm_num)
  refine ⟨r,L*2^r.factorial,5*(L:ℝ)/(1/L),hs,by positivity,?_⟩
  filter_upwards [hr,solve_read l (hw.trans (wheel_chain hs)) hm (L*2^r.factorial)
    ht hq hη (min_le_right ..)] with n hn h₁
  filter_upwards [hn,h₁] with N hN h₂
  intro _ h
  obtain ⟨u,hu,hv,hv'⟩ := h₂ h
  have he' : η ≤ ε := min_le_left ..
  have h₃ : η ≤ 0.7 := min_le_right ..
  exact ⟨u,hu,hv.trans (add_le_add le_rfl he'),
    hN l _ (hv.trans (by linarith only [h₃])) hv'⟩


end
end Linnik2.Cubes.Full.Half

end

/- WeirLocal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

theorem local_short [Nonempty I] [NeZero w] (l : (ZMod w)ˣ) (hw : w ∣ wheel s.factorial)
    (hm : 16384 < m) (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (d H : J → ℕ) (hd : ∀ j, 0 < d j) (hH : ∀ j, 0 < H j) (he : 0 < ε) :
    ∃ r C : ℕ, ∃ R : ℝ, s ≤ r ∧ 0 < R ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    ∃ z : Table m C → Dom n N → ℝ, (∀ i x, |z i x| ≤ R) ∧
      wsize (localWheel n N l) (rowSum r.factorial label z) ≤ 4.287 + ε ∧
      ∀ j : J,
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
      |pair (errorSignal n N l (rowSum r.factorial label z))
        (shift (ray _ (d j) (H j)) (weave b a u))| ≤ ε := by
  have hp := Accessible.all (fun j => tested w m hb hk (hd j) (hH j) he)
  obtain ⟨r,C,R,hr,hR,hp'⟩ := hp.model l hw hm he
  refine ⟨r,C,R,hr,hR,?_⟩
  filter_upwards [hp'] with n hn
  filter_upwards [hn] with N hN
  intro _ ht
  obtain ⟨z,hz,h₁,h₂⟩ := hN ht
  exact ⟨z,hz,h₁,fun j => h₂ j⟩


end
end Linnik2.Cubes.Full.Half

end

/- ModelAscent -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {J : Type*} [Fintype J] [Fintype ι] [AddCommGroup G]
variable {a : J → ι → G}

theorem ascent (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ R)
    (hp : ∀ h ∈ Cube (J × G) R, profit p w (bundleShift a h) ≤ U) :
    ∃ h ∈ Cube (J × G) R, 0 ≤ pair (p-w*bundleShift a h) (bundleShift a h) ∧
      2 * R * (∑ i, mass (shift (-(a i)) (p-w*bundleShift a h))) +
      wsize w (bundleShift a h) ≤ U := by
  obtain ⟨h,hh,hh'⟩ := optimal (bundleShift a) p hw hr
  obtain ⟨b,hb,he⟩ := simultaneous_sign hr a (p-w*bundleShift a h)
  refine ⟨h,hh,?_,?_⟩
  · simpa [pair] using hh' 0 (cube_zero hr)
  rw [mul_assoc,←he]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (hh' b hb) zero_le_two) _).trans
    ((balance _ _ _).le.trans (hp h hh))

omit [AddCommGroup G] in
lemma ascent_eq (p w f g : G → ℝ) :
    wsize w (g-f) = wsize w g - wsize w f +
      2*pair (p-w*g) f - 2*pair (p-w*f) f := by
  simp only [wsize,pair,Pi.sub_apply,Pi.mul_apply,mul_expect,←expect_sub_distrib,
    ←expect_add_distrib]
  refine expect_congr rfl fun _ _ => ?_
  ring

omit [AddCommGroup G] in
lemma ascent_le (h : 0 ≤ pair (p-w*f) f) (ht : |pair (p-w*g) f| ≤ ε) :
    wsize w (g-f) ≤ wsize w g - wsize w f + 2*ε := by
  rw [ascent_eq p]
  linarith only [h,(abs_le.mp ht).2]


end
end Linnik2.Model

end

/- SteadyUp -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

theorem signal_ascent [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hr : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∃ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) ∧
      0 ≤ pair (errorSignal n N l (rowSum d a u)) (rowSum d a u) ∧
      2 * R * (∑ i, Model.mass (shift (-(multiSteps (wheel n.factorial*N) d (a i)))
        (localPrime n N l - localWheel n N l * rowSum d a u))) +
        wsize (localWheel n N l) (rowSum d a u) ≤ 4.287 + ε := by
  filter_upwards [wide_list l hd hw hk ha R he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht
  let D := fun i => multiSteps (wheel n.factorial*N) d (a i)
  have hp : ∀ v ∈ Cube (J × Dom n N) R, profit (localPrime n N l) (localWheel n N l)
      (bundleShift D v) ≤ 4.287 + ε := by
    intro v hv
    have h := hN ht (fun i x => v (i,x)) (fun i x => cube.mp hv (i,x))
    rw [profit,sub_le_iff_le_add,add_right_comm]
    exact h
  have h₀ : ∀ x, 0 ≤ localWheel n N l x := fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
  obtain ⟨v,hv,hv'⟩ := ascent h₀ hr hp
  exact ⟨fun i x => v (i,x),fun i x => cube.mp hv (i,x),hv'⟩


theorem solve_ascent [NeZero w] (l : (ZMod w)ˣ) (hw : w ∣ wheel r.factorial)
    (hm : 16384 < m) (C : ℕ) (hD : 0 < D) (he : 0 < ε) (hη : 0 < η) (hu : η ≤ 0.7) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    ∃ u : Table m C → Dom n N → ℝ, (∀ i x, |u i x| ≤ 5*D/ε) ∧
      0 ≤ pair (errorSignal n N l (rowSum r.factorial label u)) (rowSum r.factorial label u) ∧
      wsize (localWheel n N l) (rowSum r.factorial label u) ≤ 4.287 + η ∧
      Reads r m C D ε (errorSignal n N l (rowSum r.factorial label u)) := by
  have h : 0 < 5*D/ε := by positivity
  filter_upwards [signal_ascent l (Nat.factorial_pos r) hw hm
    (label_positive (C:=C)) h.le hη] with n hn
  filter_upwards [hn] with N hN
  intro _ ht
  obtain ⟨u,h₁,h₀,h₂⟩ := hN ht
  refine ⟨u,h₁,h₀,(le_add_of_nonneg_left ?_).trans h₂,read_of_cost hD he ?_⟩
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _)
  have h₃ : ∀ x : Dom n N, 0 ≤ localWheel n N l x :=
    fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
  exact le_trans ((le_add_of_nonneg_right (wsize_nn h₃ _)).trans h₂) (by linarith only [hu])


theorem Accessible.ascent {p : Demand} [NeZero w] (l : (ZMod w)ˣ)
    (hw : w ∣ wheel s.factorial) (hm : 16384 < m) (hp : Accessible w m p) (he : 0 < ε) :
    ∃ r C : ℕ, ∃ R : ℝ, s ≤ r ∧ 0 < R ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    ∃ u : Table m C → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) ∧
      0 ≤ pair (errorSignal n N l (rowSum r.factorial label u)) (rowSum r.factorial label u) ∧
      wsize (localWheel n N l) (rowSum r.factorial label u) ≤ 4.287 + ε ∧
      p n N (errorSignal n N l (rowSum r.factorial label u)) := by
  obtain ⟨L,hL,h₀⟩ := hp
  obtain ⟨r,hr,hs⟩ := (h₀.and (eventually_ge_atTop s)).exists
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr hL
  have hq : 0 < 1/(L:ℝ) := by positivity
  let η := min ε 0.7
  have hη : 0 < η := lt_min he (by norm_num)
  refine ⟨r,L*2^r.factorial,5*(L:ℝ)/(1/L),hs,by positivity,?_⟩
  filter_upwards [hr,solve_ascent l (hw.trans (wheel_chain hs)) hm (L*2^r.factorial)
    ht hq hη (min_le_right ..)] with n hn h₁
  filter_upwards [hn,h₁] with N hN h₂
  intro _ h
  obtain ⟨u,hu,hc,hv,hv'⟩ := h₂ h
  have he' : η ≤ ε := min_le_left ..
  have h₃ : η ≤ 0.7 := min_le_right ..
  exact ⟨u,hu,hc,hv.trans (add_le_add le_rfl he'),
    hN l _ (hv.trans (by linarith only [h₃])) hv'⟩


end
end Linnik2.Cubes.Full.Half

end

/- SteadyChop -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

lemma round_multi (k : ℕ) (hd : 0 < d) (hb : 0 < b) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 0 < span (d*b) X ∧ 0 < span d X ∧
      ∀ (h : Fin k → ℕ) (f : ZMod X → ℝ), (∀ x, |f x| ≤ D) → ∀ x,
      |fullTest X d h f x - probeList (span (d*b) X*b) d h f x| ≤ ε := by
  let δ := ε/((k:ℝ)+1)
  have hδ : 0 < δ := by unfold δ;positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows hd)
  filter_upwards [(span_grows (Nat.mul_pos hd hb)).eventually_ge_atTop 1,
    (span_grows hd).eventually_ge_atTop 1,ht.eventually_ge_atTop (2*b*D/δ)]
    with X ha hm hc
  refine ⟨ha,hm,?_⟩
  intro h f hf x
  let : NeZero (span (d*b) X*b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨hu,hl⟩ := stride_compare hd hb X
  have hv : 2 * (↑(span d X-span (d*b) X*b:ℕ):ℝ)*D ≤ δ*(span d X:ℝ) := by
    have e : 2*(b:ℝ)*D ≤ (span d X:ℝ)*δ := (div_le_iff₀ hδ).mp hc
    rw [mul_comm δ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) zero_le_two) hD.le).trans e
  refine (probe_delta h hf hu hv x).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)


lemma refined_probe (b d : ℕ) (a : Fin m → ℕ) (f : ZMod X → ℝ) (x : ZMod X) :
    probeList (span (d*b) X*b) d a f x =
    𝔼 z : WordSpace b m, fullTest X (d*b) (fun i => a i*2^(d*(z i).val)) f x := by
  rw [split_multi,batch]
  apply expect_congr rfl
  intro z _
  refine expect_congr rfl fun v _ => congrArg f (congrArg (x+·) (congrArg Nat.cast ?_))
  apply sum_congr rfl
  intro i _
  rw [Mixed.fee,multiLabels,pow_succ,pow_succ]
  ring

lemma Reads.refine_probe [NeZero X] [NeZero b]
    (H : Reads r m (C*2^r.factorial) D ε V) (hd : 0 < d) (hb : d*b=r.factorial)
    {a : Fin m → ℕ} (ha : ∀ i, 0 < a i ∧ a i ≤ C) (hf : f ∈ Cube (ZMod X) D) :
    |pair V (probeList (span (d*b) X*b) d a f)| ≤ ε := by
  simp only [Model.pair,refined_probe,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun z _ => ?_)
  rw [hb]
  refine H _ (fun i => ?_) _ hf
  rw [←hb]
  exact ⟨(tags_ok hd (ha i).1 z i).1,(tags_ok hd (ha i).1 z i).2.trans
    (Nat.mul_le_mul_right _ (ha i).2)⟩


end
end Linnik2.Cubes.Full.Half

end

/- SteadyBlock -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

def BlockReads (s m C : ℕ) (D ε : ℝ) : Demand :=
  fun _ N Z => ∀ [NeZero N], Reads s m C D ε Z

lemma block_reads (w s m C : ℕ) (hD : 0 < D) (he : 0 < ε) :
    Accessible w m (BlockReads s m C D ε) := by
  obtain ⟨R,hR,h₀⟩ := tempered w zero_lt_one zero_lt_one
  obtain ⟨L,hL⟩ := exists_nat_gt (D+2/ε)
  have hu : D < L := (lt_add_of_pos_right _ (by positivity : (0:ℝ)<2/ε)).trans hL
  let A := L+C
  have hl : 0 < L := Nat.cast_pos.mp (hD.trans hu)
  have hl' : (L:ℝ) ≤ A := Nat.cast_le.mpr (Nat.le_add_right ..)
  have he' : 1/(A:ℝ) ≤ ε/2 := by
    have h' : 2/ε < (A:ℝ) := lt_of_lt_of_le (by linarith only [hD,hL]) hl'
    have ha : 0 < (A:ℝ) := (hD.trans hu).trans_le hl'
    exact (div_le_div_iff₀ ha (by norm_num : (0:ℝ)<2)).mpr (by
      linarith only [(div_lt_iff₀ he).mp h'])
  refine ⟨A,hl.trans_le (Nat.le_add_right ..),?_⟩
  filter_upwards [eventually_ge_atTop s] with r hr
  obtain ⟨b,hb⟩ := Nat.factorial_dvd_factorial hr
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos r : 0 < s.factorial*b)
  let δ := (ε/2)/(R+1)
  have hδ : 0 < δ := by unfold δ;positivity
  refine Eventually.of_forall fun n => ?_
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [ht.eventually (round_multi m (Nat.factorial_pos _) hb' hD hδ),
    ht.eventually (PNT zero_lt_one),h₀ n] with N hN hp hm
  intro _ l F hF hZ _ a ha u hu'
  let : NeZero b := ⟨hb'.ne'⟩
  have hf : fullTest _ s.factorial a u-probeList (span (s.factorial*b) (wheel n.factorial*N)*b)
      s.factorial a u ∈ Cube (Dom n N) δ := cube.mpr (hN.2.2 a u (cube.mp hu'))
  have hp' : (𝔼 x : Dom n N, P _ x) ≤ 2 := by linarith only [(abs_le.mp hp).2]
  have hd := (hm l F hF).bounded hR hp' hf
  rw [abs_of_pos hδ,show (R+1)*δ=ε/2 from mul_div_cancel₀ _ (by positivity)] at hd
  have hv := (hZ.mono (Nat.mul_le_mul_right _ (show C ≤ A from Nat.le_add_left ..))
    (hu.le.trans hl') he').refine_probe (Nat.factorial_pos _) hb.symm ha hu'
  rw [show ε = ε/2+ε/2 by ring]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_ |> sub_le_iff_le_add.mp |>.trans
    (add_le_add le_rfl hv)
  simp only [errorSignal,Model.pair,Pi.sub_apply,mul_sub,expect_sub_distrib] at hd ⊢
  exact hd


end
end Linnik2.Cubes.Full.Half

end

/- SteadyRecall -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

lemma Accessible.both {p q : Demand} (hp : Accessible w m p) (hq : Accessible w m q) :
    Accessible w m (fun n N Z => p n N Z ∧ q n N Z) := by
  simp only [Accessible] at *
  obtain ⟨A,hA,ha⟩ := hp
  obtain ⟨B,hB,hb⟩ := hq
  refine ⟨A+B,by omega,?_⟩
  filter_upwards [ha,hb] with r hr hr'
  filter_upwards [hr,hr'] with n hn hn'
  filter_upwards [hn,hn'] with N hN hN'
  intro _ l g hg ht
  have aux (k : ℕ) (hk : 0 < k) (hs : k ≤ A+B) :=
    ht.mono (Nat.mul_le_mul_right _ hs) (Nat.cast_le.mpr hs)
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hs))
  exact ⟨hN l g hg (aux A hA (by omega)),hN' l g hg (aux B hB (by omega))⟩

def Recall (s m C : ℕ) (D ε : ℝ) : Demand :=
  fun n N Z => ∀ [NeZero N], ∀ u : Table m C → Dom n N → ℝ, (∀ i x, |u i x| ≤ D) →
    |pair Z (rowSum s.factorial label u)| ≤ ε

theorem recall_table (w s m C : ℕ) (hD : 0 < D) (he : 0 < ε) :
    Accessible w m (Recall s m C D ε) := by
  let k := Fintype.card (Table m C)
  let δ := ε/((k:ℝ)+1)
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨A,hA,ha⟩ := block_reads w s m C hD hδ
  refine ⟨A,hA,?_⟩
  filter_upwards [ha] with r hr
  filter_upwards [hr] with n hn
  filter_upwards [hn] with N hN
  intro _ l g hg ht _ u hu
  have H := hN l g hg ht
  have hs (i : Table m C) :
      |pair (errorSignal n N l g) (fullTest _ s.factorial (label i) (u i))| ≤ δ :=
    H (label i) (fun j => ⟨label_positive ..,(i j).isLt⟩) _ (cube.mpr (hu i))
  simp only [Model.pair,rowSum,mul_sum,expect_sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => hs i).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ k+1 by simp) hδ.le).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- SteadyTrial -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {Goal : ℕ → ℕ → Prop}

structure Resolution (s : ℕ) where
  stage : ℕ
  count : ℕ
  radius : ℝ
  high : s ≤ stage
  pos : 0 < radius

def Resolution.has (A : Resolution s) (m : ℕ) (F : ZMod X → ℝ) : Prop :=
  ∃ u : Table m A.count → ZMod X → ℝ, (∀ i x, |u i x| ≤ A.radius) ∧
    F = rowSum A.stage.factorial label u

structure Trial (n N : ℕ) [NeZero N] (l : (ZMod w)ˣ) (η : ℝ) (F : Dom n N → ℝ) : Prop where
  sign : 0 ≤ pair (errorSignal n N l F) F
  upper : wsize (localWheel n N l) F ≤ 4.287 + η

theorem Accessible.trial {p : Demand} [NeZero w] (l : (ZMod w)ˣ)
    (hw : w ∣ wheel s.factorial) (hm : 16384 < m) (hp : Accessible w m p) (he : 0 < η) :
    ∃ A : Resolution s,
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    ∃ F : Dom n N → ℝ, A.has m F ∧ Trial n N l η F ∧ p n N (errorSignal n N l F) := by
  obtain ⟨r,C,R,hr,hR,h⟩ := hp.ascent l hw hm he
  refine ⟨⟨r,C,R,hr,hR⟩,?_⟩
  filter_upwards [h] with n hn
  filter_upwards [hn] with N hN
  intro _ ht
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := hN ht
  exact ⟨_,⟨u,hu,rfl⟩,⟨h₁,h₂⟩,h₃⟩

lemma Resolution.step (A : Resolution s)
    (hA : A.has m F) (hF : Trial n N l η F)
    (hz : Recall A.stage m A.count A.radius (δ/4) n N (errorSignal n N l Z))
    (h : ¬ wsize (localWheel n N l) (Z-F) ≤ δ) :
    wsize (localWheel n N l) F + δ/2 ≤ wsize (localWheel n N l) Z := by
  obtain ⟨u,hu,rfl⟩ := hA
  have hi := ascent_le hF.sign (hz u hu)
  linarith only [hi,not_le.mp h]


end
end Linnik2.Cubes.Full.Half

end

/- SteadyGrow -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {Goal : ℕ → ℕ → Prop}

def Settled (s m : ℕ) (l : (ZMod w)ˣ) (η δ : ℝ) (Goal : ℕ → ℕ → Prop) :=
  ∀ A : Resolution s, ∃ p : Demand, Accessible w m p ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    ∀ F Z : Dom n N → ℝ, A.has m F → Trial n N l η F → Trial n N l η Z →
    p n N (errorSignal n N l Z) → wsize (localWheel n N l) (Z-F) ≤ δ → Goal n N

theorem Settled.grow [NeZero w] (hw : w ∣ wheel s.factorial)
    (hm : 16384 < m) (hη : 0 < η) (hδ : 0 < δ) (h : Settled s m l η δ Goal) (j : ℕ) :
    ∃ A : Resolution s,
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N →
    Goal n N ∨ ∃ F : Dom n N → ℝ, A.has m F ∧ Trial n N l η F ∧
      (j:ℝ)*(δ/2) ≤ wsize (localWheel n N l) F := by
  induction j with
  | zero =>
    obtain ⟨A,H⟩ := (block_reads w s m 1 zero_lt_one zero_lt_one).trial l hw hm hη
    refine ⟨A,?_⟩
    filter_upwards [H] with n hn
    filter_upwards [hn] with N hN
    intro _ ht
    obtain ⟨F,hA,hF,-⟩ := hN ht
    have hw' : ∀ x : Dom n N, 0 ≤ localWheel n N l x :=
      fun x => mul_nonneg (color_nn l x) (scale_nn _ _)
    exact .inr ⟨F,hA,hF,by rw [Nat.cast_zero,zero_mul];exact wsize_nn hw' _⟩
  | succ j ih =>
    obtain ⟨A,ha⟩ := ih
    obtain ⟨p,hp,hG⟩ := h A
    have hr := recall_table w A.stage m A.count A.pos (show 0 < δ/4 by positivity)
    obtain ⟨B,hB⟩ := (hp.both hr).trial l hw hm hη
    refine ⟨B,?_⟩
    filter_upwards [ha,hG,hB] with n hn hn' hn''
    filter_upwards [hn,hn',hn''] with N hN hN' hN''
    intro _ ht
    rcases hN ht with G|⟨F,hA,hF,hF'⟩
    · exact .inl G
    obtain ⟨Z,hZ,hZ',hp',hr'⟩ := hN'' ht
    by_cases he : wsize (localWheel n N l) (Z-F) ≤ δ
    · exact .inl (hN' ht F Z hA hF hZ' hp' he)
    refine .inr ⟨Z,hZ,hZ',?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add hF' le_rfl).trans (A.step hA hF hr' he)

theorem Settled.finish [NeZero w] (hw : w ∣ wheel s.factorial)
    (hm : 16384 < m) (hη : 0 < η) (hδ : 0 < δ) (h : Settled s m l η δ Goal) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], n.factorial ∣ N → Goal n N := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((4.287+η)/(δ/2))
  obtain ⟨A,hA⟩ := h.grow hw hm hη hδ j
  filter_upwards [hA] with n hn
  filter_upwards [hn] with N hN
  intro _ ht
  rcases hN ht with G|⟨F,-,hF,hF'⟩
  · exact G
  exact False.elim (not_le.mpr ((div_lt_iff₀ (by positivity : 0 < δ/2)).mp hj)
    (hF'.trans hF.upper))


end
end Linnik2.Cubes.Full.Half

end

/- OccludeCover -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

lemma Damped.masked [NeZero X] (h : Damped W V f f ε) (hv : v ∈ Cube (ZMod X) 1)
    (hi : Invariant W v) : Damped W V (v*f) (v*f) ε := by
  simpa only [one_mul] using ((h.product hv hi zero_lt_one).flip.product hv hi zero_lt_one).flip


theorem reduced_mask [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    ∃ q : ℕ, ∃ R : ℝ, 0 < R ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
    ∃ f ∈ Cube (Dom n N) R,
      Twin n N (shift (ray _ d h) (χ*weave b a u-(ridge q _ d h)⁻¹ * shift (-(ray _ d h)) f)) ε := by
  let δ := ε/(3*(1+toll (Bool × I)))
  have hδ : 0 < δ := by have ht := toll_nn (Bool × I);unfold δ;positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (2/δ)
  have hl := (div_lt_iff₀ hδ).mp hL
  obtain ⟨q,hq⟩ := (power_change hd hh (by positivity : 0 < (2:ℝ)^L) hδ).exists
  have ht : 0 < tollStep q := zero_lt_one.trans_le (overhead q)
  have hη : 0 < δ/(tollStep q ^ L)^2 := by positivity
  refine ⟨q,2^L*tollStep q,by positivity,?_⟩
  filter_upwards [damp_weave hb hk hη,eventually_ge_atTop q] with n hn hqn
  have hw := wheel_chain hqn
  have ht' := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,prime_control (Bool × I) n,ht'.eventually (hq n hqn),
    ht'.eventually ((span_grows hd).eventually_ge_atTop 1),
    ht'.eventually ((span_grows hb).eventually_ge_atTop 1)] with N hN hp hc h₁ h₂
  intro _ a ha ha' u hu χ hχ hiχ
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (span b (wheel n.factorial*N)) := ⟨by omega⟩
  have hx : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  have hf := cube_mult hχ (weave_bound (b:=b) a hu)
  rw [one_mul] at hf
  obtain ⟨i,hi,hi'⟩ := cheap_step (hw.trans hx) h hf hl (hc hx)
  obtain ⟨f,hf',he'⟩ := round_budget (d:=d) q L h hi hf
  refine ⟨f,hf',?_⟩
  rw [←he',sub_sub_cancel]
  have ho : wheelRaw n (wheel n.factorial*N) = omegaW n.factorial := funext wheelRaw_eq
  rw [ho] at hi'
  exact within_toll hp he hi'
    ((((hN a ha ha' u hu).masked hχ hiχ).after (d:=d) hw hx h i).trans (ample q L hδ hi))


end
end Linnik2.Cubes.Full.Half

end

/- OccludeTest -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}

theorem substitute_mask [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) (m : ℕ) (hr : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
    ∃ g ∈ Cube (Dom n N) D, ∃ v ∈ Cube (Dom n N) 1, Invariant (wheel r.factorial) v ∧
    ∀ Z : Dom n N → ℝ, Tempered n N d h Z R →
      |pair Z (shift (ray _ d h) (χ*weave b a u-v*strideTest _ d m h g))| ≤ ε := by
  have hδ : 0 < ε^2/(8*R) := by positivity
  obtain ⟨q,A,hA,hq⟩ := reduced_mask hb hk hd hh hδ
  obtain ⟨D,hD,h₀⟩ := ray_image m hd hh hA hδ
  refine ⟨D,hD,?_⟩
  filter_upwards [h₀,eventually_ge_atTop q] with r h₁ hqr
  filter_upwards [hq,eventually_ge_atTop r] with n hn hrn
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,ht.eventually (h₁ n hrn)] with N hN hX
  intro _ a ha hₐ u hu χ hχ hiχ
  obtain ⟨f,hf,hf'⟩ := hN a ha hₐ u hu χ hχ hiχ
  have hx : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  obtain ⟨g,hg,v,hv,hv',hv''⟩ := hX hx f hf
  let chi := (ridge q (wheel n.factorial*N) d h)⁻¹
  have hc : chi ∈ Cube (Dom n N) 1 := ridge_contraction _ _ _ _
  have hi := inv_widen (wheel_chain hqr)
    (ridge_inverse_period ((wheel_chain (hqr.trans hrn)).trans hx) d h)
  refine ⟨g,hg,chi*v,by simpa only [one_mul] using cube_mult hc hv,inv_times hi hv',?_⟩
  intro Z hz
  rw [mul_assoc chi]
  exact hz.pass hr hc hf' hv'' he


theorem reads_mask [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) (m : ℕ) (hr : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ Z : Dom n N → ℝ, Tempered n N d h Z R → Reads r m (h*2^r.factorial) D (ε/3) Z →
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
    |pair Z (shift (ray _ d h) (χ*weave b a u))| ≤ ε := by
  have hη : 0 < ε/3 := by positivity
  obtain ⟨D,hD,H⟩ := substitute_mask hb hk hd hh hη m hr
  refine ⟨D,hD,?_⟩
  filter_upwards [H,eventually_ge_atTop d] with r h₀ hdr
  obtain ⟨c,hc⟩ := Nat.dvd_factorial hd hdr
  filter_upwards [h₀] with n hn
  filter_upwards [hn,finish_chop hd hh hc.symm hr hD hη m n] with N hN hp
  intro _ Z hz hT a ha h₁ u hu χ hχ hiχ
  obtain ⟨g,hg,v,hv,hi,hv'⟩ := hN a ha h₁ u hu χ hχ hiχ
  have hm := hv' Z hz
  rw [←pair_undo] at hm
  have h := hp Z hz hT g hg v hv hi
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hm)).trans
    ((add_le_add le_rfl h).trans_eq (by ring))


def MaskedTest (I : Type*) [Fintype I] (b k d h : ℕ) (ε : ℝ) : Demand :=
  fun n N Z => ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
    |pair Z (shift (ray _ d h) (χ*weave b a u))| ≤ ε

theorem masked_test (w m : ℕ) [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) :
    Accessible w m (MaskedTest I b k d h ε) := by
  obtain ⟨R,hR,h₀⟩ := tempered w hd hh
  obtain ⟨D,hD,h₁⟩ := reads_mask hb hk hd hh he m hR
  obtain ⟨L,hL⟩ := exists_nat_gt (D+3/ε)
  have hu : D < L := (lt_add_of_pos_right _ (by positivity : (0:ℝ)<3/ε)).trans hL
  let A := L+h
  have hl : 0 < L := Nat.cast_pos.mp (hD.trans hu)
  have hl' : (L:ℝ) ≤ A := Nat.cast_le.mpr (Nat.le_add_right ..)
  have he' : 1/(A:ℝ) ≤ ε/3 := by
    have h' : 3/ε < (A:ℝ) := lt_of_lt_of_le (by linarith only [hD,hL]) hl'
    have ha : 0 < (A:ℝ) := (hD.trans hu).trans_le hl'
    exact (div_le_div_iff₀ ha (by norm_num : (0:ℝ)<3)).mpr (by
      linarith only [(div_lt_iff₀ he).mp h'])
  refine ⟨A,hl.trans_le (Nat.le_add_right ..),?_⟩
  filter_upwards [h₁] with r hr
  filter_upwards [hr] with n hn
  filter_upwards [hn,h₀ n] with N hN hp
  intro _ l F hF hZ _
  exact hN _ (hp l F hF) (hZ.mono (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) (hu.le.trans hl') he')


end
end Linnik2.Cubes.Full.Half

end

/- OccludeRule -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}

lemma Accessible.weaken {p p' : Demand} (hp : Accessible w m p)
    (ht : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ Z : Dom n N → ℝ, p n N Z → p' n N Z) :
    Accessible w m p' := by
  obtain ⟨L,hL,h⟩ := hp
  refine ⟨L,hL,?_⟩
  filter_upwards [h] with r hr
  filter_upwards [hr,ht] with n hn hn'
  filter_upwards [hn,hn'] with N hN hN'
  intro _ l F hF hZ
  exact hN' _ (hN l F hF hZ)

def IsTemper (d h : ℕ) (R : ℝ) : Demand :=
  fun n N Z => ∀ [NeZero N], Tempered n N d h Z R

lemma accessible_temper (w m : ℕ) (hd : 0 < d) (hh : 0 < h) :
    ∃ R : ℝ, 0 < R ∧ Accessible w m (IsTemper d h R) := by
  obtain ⟨R,hR,H⟩ := tempered w hd hh
  refine ⟨R,hR,1,by decide,Eventually.of_forall fun r => Eventually.of_forall fun n => ?_⟩
  filter_upwards [H n] with N hN
  intro _ l F hF _ _
  exact hN l F hF

def tower (d k h : ℕ) (u : Fin j → ZMod X → ℝ) (x : ZMod X) :=
  ∏ i, strideTest X d k h (u i) x

lemma tower_cube [NeZero (span d X)] (k h : ℕ) (hu : ∀ i, u i ∈ Cube (ZMod X) 1) :
    tower d k h u ∈ Cube (ZMod X) 1 := by
  refine cube.mpr fun x => ?_
  rw [tower,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => strideTest_bound k h (cube.mp (hu i)) x

def MixPower (d h k t : ℕ) (χ f : ZMod X → ℝ) (u : Fin j → ZMod X → ℝ) :=
  χ * ((shift (-(ray X d h)) f)^t * tower d k h u)

def Advanced (d h k t j : ℕ) (D ε : ℝ) : Demand :=
  fun n N Z => ∀ [NeZero N], ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
    ∀ f ∈ Cube (Dom n N) D, ∀ u : Fin j → Dom n N → ℝ, (∀ i, u i ∈ Cube (Dom n N) 1) →
      |pair Z (shift (ray _ d h) (MixPower d h k t χ f u))| ≤ ε

theorem base_advanced (w m : ℕ) (D : ℝ) (hd : 0 < d) (hh : 0 < h) (hj : 0 < j) :
    ∃ k : ℕ, ∀ ε : ℝ, 0 < ε → Accessible w m (Advanced d h k 0 j D ε) := by
  let : NeZero j := ⟨hj.ne'⟩
  let k := 2*exponent (Vertex (Bool × Fin j))+1
  refine ⟨k,fun ε he => ?_⟩
  apply (masked_test w m hd (show 2*exponent (Vertex (Bool × Fin j)) < k from
    Nat.lt_succ_self _) hd hh he).weaken
  filter_upwards [eventually_ge_atTop h] with n hn
  refine Eventually.of_forall fun N => ?_
  intro _ Z hz _ χ hχ hi f hf u hu
  rw [MixPower,pow_zero,one_mul]
  exact hz (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hn) u (fun i => cube.mp (hu i)) χ hχ hi


end
end Linnik2.Cubes.Full.Half

end

/- OccludeMix -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}

lemma MixPower.cube_bound [NeZero (span d X)] (k t h : ℕ) (hχ : χ ∈ Cube (ZMod X) 1)
    (hf : f ∈ Cube (ZMod X) D) (hu : ∀ i, u i ∈ Cube (ZMod X) 1) :
    MixPower d h k t χ f u ∈ Cube (ZMod X) (D^t) := by
  have hp : (shift (-(ray X d h)) f)^t ∈ Cube (ZMod X) (D^t) := by
    refine cube.mpr fun x => ?_
    rw [Pi.pow_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (cube.mp (cube_shift _ hf) x) t
  simpa only [MixPower,one_mul,mul_one] using cube_mult hχ (cube_mult hp (tower_cube k h hu))

lemma tower_cons (d k h : ℕ) (g : ZMod X → ℝ) (u : Fin j → ZMod X → ℝ) :
    tower d k h (Fin.cons g u) = strideTest _ d k h g * tower d k h u := by
  funext x
  simp only [tower,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.mul_apply]

lemma strideTest_smul (d k h : ℕ) (L : ℝ) (g : ZMod X → ℝ) :
    strideTest _ d k h (L • g) = L • strideTest _ d k h g := by
  funext x
  simp only [strideTest,strides,Pi.smul_apply,smul_eq_mul,mul_expect]

lemma mix_extend (d h k t : ℕ) (χ f v g : ZMod X → ℝ) (u : Fin j → ZMod X → ℝ) :
    MixPower d h k (t+1) χ f u - MixPower d h k t (χ*v) f (Fin.cons g u) =
      MixPower d h k t χ f u * (shift (-(ray X d h)) f-v*strideTest _ d k h g) := by
  rw [MixPower,MixPower,MixPower,tower_cons,pow_succ]
  ring

lemma mix_scale (d h k t : ℕ) (χ f g : ZMod X → ℝ) (u : Fin j → ZMod X → ℝ) (L : ℝ) :
    MixPower d h k t χ f (Fin.cons (L • g) u) = L • MixPower d h k t χ f (Fin.cons g u) := by
  rw [MixPower,MixPower,tower_cons,tower_cons,strideTest_smul]
  funext x
  simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

lemma wsize_mult [NeZero X] (hw : ∀ x, 0 ≤ v x) (hf : f ∈ Cube (ZMod X) D)
    (g : ZMod X → ℝ) : wsize v (f*g) ≤ D^2 * wsize v g := by
  rw [wsize,wsize,mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [Pi.mul_apply,mul_pow,mul_left_comm (D^2)]
  apply mul_le_mul_of_nonneg_left _ (hw _)
  rw [←sq_abs (f x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (cube.mp hf x) _) (sq_nonneg _)


end
end Linnik2.Cubes.Full.Half

end

/- HyProbe -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

def Layered (I : Type*) [Fintype I] (d k n : ℕ) (D : ℝ) (v : ZMod X → ℝ) :=
  ∃ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) ∧ (∀ i j, a i j ≤ n) ∧
    ∃ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) ∧
    ∃ χ ∈ Cube (ZMod X) D, Invariant (wheel n.factorial) χ ∧ v = χ*weave d a u

lemma layered_stride [Nonempty I] [NeZero (span d X)]
    (hh : 0 < h) (hn : h ≤ n) (hD : 0 < D) (k : ℕ)
    (hf : f ∈ Cube (ZMod X) D) (hχ : χ ∈ Cube (ZMod X) 1)
    (hi : Invariant (wheel n.factorial) χ) :
    Layered I d k n D (χ*strideTest X d k h f) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let u (j : I) := if j=i then D⁻¹ • f else 1
  have hu (j : I) (x : ZMod X) : |u j x| ≤ 1 := by
    by_cases e : j=i
    · simp only [u,ite_eq_left e,Pi.smul_apply,smul_eq_mul,abs_mul,
        abs_of_pos (inv_pos.mpr hD)]
      exact (inv_mul_le_iff₀ hD).mpr (by rw [mul_one];exact cube.mp hf _)
    simp [u,e]
  refine ⟨fun _ _ => h, fun _ _ => hh,fun _ _ => hn,u,hu,D • χ,cube.mpr ?_,
    fun x y => congrArg (D * ·) (hi x y),?_⟩
  · intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hD]
    exact mul_le_of_le_one_right hD.le (cube.mp hχ x)
  funext x
  rw [Pi.mul_apply,Pi.mul_apply,weave,prod_eq_single_of_mem i (mem_univ _)]
  · rw [show u i = D⁻¹ • f by simp [u] ]
    change χ x * strideTest _ d k h f x = _ * strideTest X d k h (D⁻¹ • f) x
    rw [strideTest_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    field_simp
  intro j _ e
  simp [fullTest,probeList,u,e,expect_const univ_nonempty]


end
end Linnik2.Cubes.Full.Half

end

/- HyMixed -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

theorem Serves.mixed [Nonempty I] (hY : Serves (Bool × I) Y)
    (hd : 0 < d) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (he : 0 < ε) (hr : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ f g : Dom n N → ℝ,
    Layered I d k n R f → Layered I d k n R g →
    Damped (wheel n.factorial) (Y n N-omegaW n.factorial) f g ε := by
  have hp : 0 < ε/R/R := by positivity
  filter_upwards [hY.adjusted hd hk hp] with n hn
  filter_upwards [hn] with N hN
  intro _ f g hf hg
  obtain ⟨a,ha,ha',u,hu,χ,hχ,hχ',rfl⟩ := hf
  obtain ⟨b,hb,hb',v,hv,ψ,hψ,hψ',rfl⟩ := hg
  have h : Damped (wheel n.factorial) (Y n N-omegaW n.factorial) (weave d a u)
      (weave d b v) (ε/R/R) := by
    apply damped_of_unit
    intro s t w hw hw'
    let z (p : Bool × I) (x : Dom n N) := if p.1 then u p.2 (x+s) else v p.2 (x+t)
    let c (p : Bool × I) := if p.1 then a p.2 else b p.2
    have h₂ := hN c
      (fun p i => by unfold c;split;exact ha _ _;exact hb _ _)
      (fun p i => by unfold c;split;exact ha' _ _;exact hb' _ _)
      z (fun p x => by unfold z;split;exact hu _ _;exact hv _ _) w hw hw'
    simpa only [weave,Pi.sub_apply,Fintype.prod_prod_type,Fintype.prod_bool,z,c,↓reduceIte,
      Bool.false_eq_true,full_move] using h₂
  have e := ((h.product hχ hχ' hr).flip.product hψ hψ' hr).flip
  rwa [mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne'] at e


end
end Linnik2.Cubes.Full.Half

end

/- HySquares -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

omit [DecidableEq I] in
lemma Layered.grow (hf : Layered I d k n R f) (hr : R ≤ D) :
    Layered I d k n D f := by
  obtain ⟨a,ha,hc,u,hu,v,hv,hi,rfl⟩ := hf
  exact ⟨a,ha,hc,u,hu,v,cube_bigger hv hr,hi,rfl⟩

theorem Serves.error [Nonempty I] (hY : Serves (Bool × I) Y)
    (hd : 0 < d) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (he : 0 < ε) (hr : 0 < R) (h : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ f g : Dom n N → ℝ,
    Layered I d k n R f → Layered I d k n R g →
    wsize (Y n N) (shift (ray _ d h) (f-g)) ≤
      wsize (omegaW n.factorial) (shift (ray _ d h) (f-g)) + ε := by
  filter_upwards [hY.mixed hd hk (by positivity : 0 < ε/4) hr] with n hn
  filter_upwards [hn,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN hv
  intro _ f g hf hg
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have F := (hN f f hf hf).sub (hN g f hg hf)
  have G := (hN f g hf hg).sub (hN g g hg hg)
  let a := ray (wheel n.factorial*N) d h
  have e := (((F.flip.sub G.flip).move a).flip.move a).diagonal
  rw [wsize_diff] at e
  linarith only [(abs_le.mp e).2]


end
end Linnik2.Cubes.Full.Half

end

/- HyLinear -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

theorem Serves.shifted [Nonempty I] (hY : Serves I Y)
    (hd : 0 < d) (hk : 2*exponent (Vertex I) < k)
    (he : 0 < ε) (hr : 0 < R) (h : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ f : Dom n N → ℝ,
    Layered I d k n R f →
    |pair (Y n N-omegaW n.factorial) (shift (ray _ d h) f)| ≤ ε := by
  filter_upwards [hY.adjusted hd hk (div_pos he hr)] with n hn
  filter_upwards [hn,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN hv
  intro _ f hf
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  obtain ⟨a,ha,ha',u,hu,χ,hχ,hχ',rfl⟩ := hf
  have q : Damped (wheel n.factorial) (Y n N-omegaW n.factorial) (weave d a u) 1 (ε/R) := by
    apply damped_of_unit
    intro s t v hv hi
    have e := hN a ha ha' (fun i x => u i (x+s)) (fun i _ => hu i _) v hv hi
    simpa only [weave,Pi.sub_apply,Pi.one_apply,mul_one,full_move] using e
  have h₀ := ((q.product hχ hχ' hr).move (ray (wheel n.factorial*N) d h)) 0 0
    1 zero_lt_one 1 (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  simpa only [Model.pair,Pi.one_apply,mul_one,one_mul,add_zero,mul_div_cancel₀ _ hr.ne'] using h₀


end
end Linnik2.Cubes.Full.Half

end

/- HyReduction -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

lemma wsize_path [NeZero X] (hz : ∀ x, 0 ≤ z₀ x) (f g v : ZMod X → ℝ) :
    wsize z₀ (f-v) ≤ 2*wsize z₀ (f-g) + 2*wsize z₀ (g-v) := by
  rw [wsize,wsize,wsize,mul_expect,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  simp only [Pi.sub_apply]
  linarith only [mul_nonneg (hz x) (sq_nonneg (f x-2*g x+v x))]

theorem project_mask [Nonempty I] (hb : 0 < b) (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hd : 0 < d) (hh : 0 < h) (he : 0 < ε) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
    ∃ g ∈ Cube (Dom n N) D, ∃ v ∈ Cube (Dom n N) 1, Invariant (wheel r.factorial) v ∧
      wsize (omegaW n.factorial) (shift (ray _ d h) (χ*weave b a u-v*strideTest _ d m h g)) ≤ ε := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨q,A,hA,hq⟩ := reduced_mask hb hk hd hh hδ
  obtain ⟨D,hD,h₀⟩ := ray_image m hd hh hA hδ
  refine ⟨D,hD,?_⟩
  filter_upwards [h₀,eventually_ge_atTop q] with r h₁ hqr
  filter_upwards [hq,eventually_ge_atTop r] with n hn hrn
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,ht.eventually (h₁ n hrn)] with N hN hX
  intro _ a ha hₐ u hu χ hχ hiχ
  obtain ⟨f,hf,hf'⟩ := hN a ha hₐ u hu χ hχ hiχ
  have hx : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  obtain ⟨g,hg,v,hv,hv',hv''⟩ := hX hx f hf
  let chi := (ridge q (wheel n.factorial*N) d h)⁻¹
  have hc : chi ∈ Cube (Dom n N) 1 := ridge_contraction _ _ _ _
  have hi := inv_widen (wheel_chain hqr)
    (ridge_inverse_period ((wheel_chain (hqr.trans hrn)).trans hx) d h)
  refine ⟨g,hg,chi*v,by simpa only [one_mul] using cube_mult hc hv,inv_times hi hv',?_⟩
  rw [mul_assoc chi,map_sub]
  rw [map_sub] at hf'
  refine (wsize_path (fun _ => scale_nn _ _) _ _ _).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hf'.1 (by norm_num : (0:ℝ) ≤ 2)) ?_).trans_eq
       (show 2*(ε/4)+2*(ε/4) = ε by ring))
  rw [←map_sub,←mul_sub]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (ridge_sizes d h _).1.trans ((wsize_damp (fun x => zero_le_one.trans
    (ridge_pos n _ d h x)) hc _).trans hv'')


end
end Linnik2.Cubes.Full.Half

end

/- HyDamage -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
variable {H : ℕ}
variable {Y Y' : Stream}


open Skew.Band (ceiling ceiling_size ceiling_bounds)

variable {L : ℝ}

variable {j : ℕ} {V χ z₀ : ZMod X → ℝ}

lemma pair_mean [NeZero X] (hz : ∀ x, 0 ≤ z₀ x)
    (hm : (𝔼 x, z₀ x) ≤ 4) (hv : wsize z₀ v ≤ D) :
    |Model.pair z₀ v| ≤ Real.sqrt (4*D) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have t := wcs hz 1 v
  rw [mul_one,show wsize z₀ 1 = 𝔼 x, z₀ x by simp [wsize] ] at t
  exact t.trans (mul_le_mul hm hv (wsize_nn hz _) (by norm_num))

lemma estimate_cost (f : Dom n N → ℝ) (Y : Dom n N → ℝ) (A : Dom n N → ℝ)
    (hy : ∀ x, 0 ≤ Y x) (hm : Model.mass (Y-omegaW n.factorial) ≤ 3)
    (hD : 0 ≤ D) (hA : ∀ x, Y x ≤ D*A x) (hv : wsize (omegaW n.factorial) f ≤ δ)
    (hw : wsize A f ≤ wsize (omegaW n.factorial) f + δ) :
    |Model.pair (Y-omegaW n.factorial) f| ≤ Real.sqrt (4*(D*(δ+δ))) + Real.sqrt (4*δ) := by
  have hp := wheel_mean (N:=N) (Nat.factorial_pos n)
  have hB : (𝔼 x, Y x) ≤ 4 := by
    have h₁ := expect_le_expect (s:=univ) fun x _ =>
      le_abs_self (Y x-omegaW n.factorial x)
    replace h₁ := h₁.trans hm
    simp only [expect_sub_distrib,hp] at h₁
    linarith
  have h : wsize Y f ≤ D*(δ+δ) := (wmono hA f).trans
    (mul_le_mul_of_nonneg_left (hw.trans (add_le_add hv le_rfl)) hD)
  rw [Model.pair_sub]
  exact (abs_sub _ _).trans (add_le_add (pair_mean hy hB h)
    (pair_mean (fun _ => scale_nn _ _) (hp.le.trans (by norm_num)) hv))


end
end Linnik2.Cubes.Full.Half

end

/- OccludeEstimate -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}

lemma Advanced.rescaled (hz : Advanced d h k t (j+1) D (ε/R) n N Z) (hr : 0 < R)
    {χ f g : Dom n N → ℝ} {u : Fin j → Dom n N → ℝ} (hχ : χ ∈ Cube (Dom n N) 1)
    (hi : Invariant (wheel n.factorial) χ) (hf : f ∈ Cube (Dom n N) D)
    (hg : g ∈ Cube (Dom n N) R) (hu : ∀ i, u i ∈ Cube (Dom n N) 1) :
    |pair Z (shift (ray _ d h) (MixPower d h k t χ f (Fin.cons g u)))| ≤ ε := by
  let G := R⁻¹ • g
  have hG : G ∈ Cube (Dom n N) 1 := by
    refine cube.mpr fun x => ?_
    rw [show G x = R⁻¹*g x from rfl,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one];exact cube.mp hg _)
  have hu' (i : Fin (j+1)) : ((Fin.cons G u : Fin (j+1) → Dom n N → ℝ) i) ∈ Cube (Dom n N) 1 := by
    cases i using Fin.cases with
    | zero => exact hG
    | succ i => rw [Fin.cons_succ];exact hu i
  have hc := hz χ hχ hi f hf _ hu'
  rw [show g = R • G from (smul_inv_smul₀ hr.ne' g).symm,mix_scale,map_smul,pair_right,
    abs_mul,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left hc hr.le).trans_eq (mul_div_cancel₀ _ hr.ne')

lemma Tempered.delta (hz : Tempered n N d h Z R) (hr : 0 < R) (hD : 0 < D) (he : 0 < ε)
    {f g : Dom n N → ℝ} (hf : f ∈ Cube (Dom n N) D)
    (hg : wsize (ridge n _ d h) g ≤ ε^2/(R*D^2)) :
    |pair Z (shift (ray _ d h) (f*g))| ≤ ε := by
  have h₀ := wsize_mult (fun x => zero_le_one.trans (ridge_pos n _ d h x)) hf g
  apply (sq_le_sq₀ (abs_nonneg _) he.le).mp
  rw [sq_abs]
  refine (hz.moved _).trans ((mul_le_mul_of_nonneg_left h₀ hr.le).trans ?_)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))


end
end Linnik2.Cubes.Full.Half

end

/- OccludeAdvance -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}

theorem advance (w m : ℕ) (hd : 0 < d) (hh : 0 < h) (hD : 0 < D) (t j : ℕ) (hj : 0 < j) :
    ∃ k : ℕ, ∀ ε : ℝ, 0 < ε → Accessible w m (Advanced d h k t j D ε) := by
  induction t generalizing j with
  | zero => exact base_advanced w m D hd hh hj
  | succ t ih =>
    obtain ⟨k,hk⟩ := ih (j+1) (by omega)
    refine ⟨k,fun ε he => ?_⟩
    obtain ⟨R,hR,h₀⟩ := accessible_temper w m hd hh
    let δ := (ε/2)^2/(R*(D^t)^2)
    have hδ : 0 < δ := by unfold δ;positivity
    obtain ⟨A,hA,h₁⟩ := ray_image k hd hh hD hδ
    obtain ⟨q,hq⟩ := h₁.exists
    apply ((hk (ε/2/A) (by positivity)).both h₀).weaken
    filter_upwards [eventually_ge_atTop q] with n hqn
    have ht := dilation (wheel_pos (Nat.factorial_pos n))
    filter_upwards [ht.eventually (hq n hqn),ht.eventually ((span_grows hd).eventually_ge_atTop 1)]
      with N hN hX
    intro _ Z hz _ χ hχ hi f hf u hu
    let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
    obtain ⟨g,hg,v,hv,hv',hv''⟩ := hN (dvd_mul_right ..) f hf
    have hc := Advanced.rescaled (n:=n) (N:=N) (d:=d) (h:=h) (j:=j) (k:=k) (t:=t) (D:=D)
      (ε:=ε/2) hz.1 hA (by simpa only [one_mul] using cube_mult hχ hv)
      (inv_times hi (inv_widen (wheel_chain hqn) hv')) hf hg hu
    have hm := Tempered.delta hz.2 hR (pow_pos hD t) (half_pos he)
      (MixPower.cube_bound (d:=d) k t h hχ hf hu) hv''
    rw [←mix_extend,←pair_undo] at hm
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hm)).trans
      ((add_le_add le_rfl hc).trans_eq (add_halves ε))


end
end Linnik2.Cubes.Full.Half

end

/- OccludeMono -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}

def Shape (d h : ℕ) (D ε : ℝ) (ψ : ℝ → ℝ) : Demand :=
  fun n N Z => ∀ [NeZero N], ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
    ∀ f ∈ Cube (Dom n N) D,
      |pair Z (shift (ray _ d h) (χ * (ψ ∘ shift (-(ray _ d h)) f)))| ≤ ε

lemma tower_one [NeZero (span d X)] (k h j : ℕ) :
    tower d k h (fun _ : Fin j => (1 : ZMod X → ℝ)) = 1 := by
  funext x
  simp only [tower,strideTest,strides,Pi.one_apply,expect_const univ_nonempty,prod_const_one]

theorem power_shape (w m : ℕ) (hd : 0 < d) (hh : 0 < h) (hD : 0 < D)
    (he : 0 < ε) (t : ℕ) (c : ℝ) :
    Accessible w m (Shape d h D ε (fun x => c*x^t)) := by
  obtain ⟨k,hk⟩ := advance w m hd hh hD t 1 (by decide)
  let δ := ε/(|c|+1)
  have hδ : 0 < δ := by unfold δ;positivity
  apply (hk δ hδ).weaken
  refine Eventually.of_forall fun n => ?_
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [ht.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN
  intro _ Z hz _ χ hχ hi f hf
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have H := hz χ hχ hi f hf (fun _ => 1) (fun _ => cube.mpr (fun _ => by simp))
  rw [MixPower,tower_one,mul_one] at H
  let Y := shift (-(ray _ d h)) f
  have hc : χ * ((fun x : ℝ => c*x^t) ∘ Y) = c • (χ*Y^t) := by
    funext x
    exact mul_left_comm _ _ _
  rw [hc,map_smul,pair_right,abs_mul]
  refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) H (abs_nonneg _) (by positivity)).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- OccludePolynomial -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}

lemma pair_weight_sum [NeZero X] (V χ f g : ZMod X → ℝ) (d h : ℕ) :
    pair V (shift (ray _ d h) (χ*(f+g))) =
    pair V (shift (ray _ d h) (χ*f)) + pair V (shift (ray _ d h) (χ*g)) := by
  rw [mul_add,map_add]
  simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib]

theorem polynomial_shape (w m : ℕ) (hd : 0 < d) (hh : 0 < h) (hD : 0 < D)
    (p : Polynomial ℝ) (he : 0 < ε) :
    Accessible w m (Shape d h D ε (fun x => p.eval x)) := by
  induction p using Polynomial.induction_on' generalizing ε with
  | monomial t c =>
    simpa only [Polynomial.eval_monomial] using power_shape w m hd hh hD he t c
  | add p q hp hq =>
    apply ((hp (half_pos he)).both (hq (half_pos he))).weaken
    refine Eventually.of_forall fun n => Eventually.of_forall fun N => ?_
    intro _ Z hz _ χ hχ hi f hf
    let Y := shift (-(ray _ d h)) f
    have hu : (fun x => (p+q).eval x) ∘ Y =
        ((fun x => p.eval x) ∘ Y) + ((fun x => q.eval x) ∘ Y) := by
      funext x
      exact Polynomial.eval_add
    rw [hu,pair_weight_sum]
    exact (abs_add_le ..).trans ((add_le_add (hz.1 χ hχ hi f hf) (hz.2 χ hχ hi f hf)).trans_eq
      (add_halves ε))

lemma ridge_mean [NeZero X] [NeZero (span d X)] (hn : wheel n.factorial ∣ X) (h : ℕ) :
    (𝔼 x, ridge n X d h x) = 2 := by
  unfold ridge Model.metric
  simp only [Pi.add_apply,expect_add_distrib,Pi.one_apply,expect_const univ_nonempty,
    shift_avg,raw_mean hn]
  norm_num


end
end Linnik2.Cubes.Full.Half

end

/- OccludeContinuous -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}

theorem continuous_shape (w m : ℕ) (hd : 0 < d) (hh : 0 < h) (hD : 0 < D)
    {ψ : ℝ → ℝ} (hc : ContinuousOn ψ (Set.Icc (-D) D)) (he : 0 < ε) :
    Accessible w m (Shape d h D ε ψ) := by
  obtain ⟨R,hR,h₀⟩ := accessible_temper w m hd hh
  let δ := (ε/2)/(R+1)
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-D) D ψ hc δ hδ
  apply ((polynomial_shape w m hd hh hD p (half_pos he)).both h₀).weaken
  refine Eventually.of_forall fun n => ?_
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [ht.eventually ((span_grows hd).eventually_ge_atTop 1),
    ht.eventually (PNT zero_lt_one)] with N hN hP
  intro _ Z hz _ χ hχ hi f hf
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let Y := shift (-(ray _ d h)) f
  have hu : ψ ∘ Y - ((fun x => p.eval x) ∘ Y) ∈ Cube (Dom n N) δ := by
    refine cube.mpr fun x => ?_
    rw [Pi.sub_apply,comp_apply,comp_apply,abs_sub_comm]
    exact (hp _ (abs_le.mp (cube.mp (cube_shift _ hf) x))).le
  have hv := cube_mult hχ hu
  rw [one_mul,mul_sub] at hv
  have hp' : (𝔼 x : Dom n N, P _ x) ≤ 2 := by linarith only [(abs_le.mp hP).2]
  have H := Tempered.bounded hz.2 hR hp' (cube_shift (ray _ d h) hv)
  rw [abs_of_pos hδ,show (R+1)*δ=ε/2 from mul_div_cancel₀ _ (by positivity),←pair_undo] at H
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans H)).trans
    ((add_le_add le_rfl (hz.1 χ hχ hi f hf)).trans_eq (add_halves ε))


end
end Linnik2.Cubes.Full.Half

end

/- CoarseHead -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}

lemma full_head (d : ℕ) (a : Fin (k+1) → ℕ) (f : ZMod X → ℝ) :
    fullTest X d a f = shift (ray X d (a 0)) (fullTest X d (fun i => a i.succ) f) := by
  rw [fullTest,probe_succ]
  change shift (multiSteps X d (fun i : Fin k => a i.succ)) (shift (ray X d (a 0)) f) =
    shift (ray X d (a 0)) (fullTest X d (fun i => a i.succ) f)
  rw [shift_cross]
  rfl

def raySum (d : ℕ) (α : J → ℕ) (z : J → ZMod X → ℝ) (x : ZMod X) :=
  ∑ i, shift (ray X d (α i)) (z i) x

lemma raySum_cap [NeZero (span d X)] {z : J → ZMod X → ℝ} (α : J → ℕ)
    (hz : ∀ i, z i ∈ Cube (ZMod X) U) :
    raySum d α z ∈ Cube (ZMod X) (Fintype.card J * U) := by
  refine cube.mpr fun x => (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun i _ => cube.mp (cube_shift (ray X d (α i)) (hz i)) x)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

def packLabel (a : J → Fin (k+1) → ℕ) : Option J → ℕ
  | none => 1
  | some i => a i 0

lemma pack_sum [NeZero (span d X)] (hw : w ∣ wheel d) (hi : Invariant w χ)
    (hχ : χ ∈ Cube (ZMod X) U) (a : J → Fin (k+1) → ℕ)
    {z : J → ZMod X → ℝ} (hz : ∀ i x, |z i x| ≤ R) (hr : 0 ≤ R) (hU : 0 ≤ U) :
    ∃ y : Option J → ZMod X → ℝ, (∀ i, y i ∈ Cube (ZMod X) (U*(1+R))) ∧
      χ*(1+rowSum d a z) = raySum d (packLabel a) y := by
  let one : Fin 1 → ℕ := fun _ => 1
  let g (i : J) := colorInput χ (a i) (z i)
  let y : Option J → ZMod X → ℝ := fun i => match i with
    | none => colorInput χ one 1
    | some j => fullTest X d (fun k => a j k.succ) (g j)
  refine ⟨y,?_,?_⟩
  · rintro (_|i)
    · refine cube.mpr fun x => ?_
      simp only [y,colorInput,Pi.one_apply,mul_one]
      exact (cube.mp hχ _).trans (le_mul_of_one_le_right hU (le_add_of_nonneg_right hr))
    refine cube.mpr fun x => fullTest_bound (d:=d) (fun k => a i k.succ) (f:=g i) (fun t => ?_) x
    unfold g
    rw [colorInput,abs_mul]
    exact (mul_le_mul (cube.mp hχ _) (hz i _) (abs_nonneg _) hU).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hU)
  funext x
  have h₀ : shift (ray X d 1) (y none) x = χ x := by
    have ht := multicolor hw hi one (1 : ZMod X → ℝ) x
    change strideTest X d 1 1 _ x = χ x * strideTest X d 1 1 1 x at ht
    rw [ray_one,ray_one,shift_one,Pi.one_apply,mul_one] at ht
    exact ht
  rw [raySum,Fintype.sum_option,Pi.mul_apply,Pi.add_apply,Pi.one_apply,mul_add,mul_one,
    packLabel,h₀,rowSum,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [←multicolor hw hi,full_head]
  rfl


end
end Linnik2.Cubes.Full.Half

end

/- CoarsePair -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}

lemma raw_diff [NeZero X] (hm : wheel m.factorial ∣ X) (hn : wheel n.factorial ∣ X) :
    Model.mass (wheelRaw m X-wheelRaw n X) ≤ 2 := by
  have h := expect_le_expect (s:=univ) (fun x _ =>
    abs_sub (wheelRaw m X x) (wheelRaw n X x))
  simpa only [Model.mass,Pi.sub_apply,abs_of_nonneg (raw_nn ..),expect_add_distrib,
    raw_mean hm,raw_mean hn,one_add_one_eq_two] using h

def CloseAt [NeZero X] (n d : ℕ) (V : ZMod X → ℝ) (ε : ℝ) :=
  ∀ A B : ℕ, 0 < A → 0 < B → A ≤ n → B ≤ n →
    ∀ f ∈ Cube (ZMod X) 1, ∀ g ∈ Cube (ZMod X) 1,
    |𝔼 x, V x * (shift (ray X d A) f x * shift (ray X d B) g x)| ≤ ε

theorem paired_change (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X → CloseAt n d (wheelRaw m X-wheelRaw n X) ε := by
  filter_upwards [change_wheel (I:=Bool) hd zero_lt_one he] with n hn
  intro m hm
  filter_upwards [hn m hm] with X hX
  intro _ hx A B hA hB h₁ h₂ f hf g hg
  let z := fun i : Bool => if i then f else g
  let a := fun i : Bool => if i then A else B
  have hz : ∀ i x, |z i x| ≤ 1 := by intro i x;unfold z;split;exact cube.mp hf x;exact cube.mp hg x
  have ha : ∀ i, 0 < a i := by intro i;unfold a;split;exact hA;exact hB
  have ha' : ∀ i, a i ≤ n := by intro i;unfold a;split;exact h₁;exact h₂
  simpa only [Pi.sub_apply,Fintype.prod_bool,z,a,ray_one,↓reduceIte,Bool.false_eq_true] using hX hx a ha ha' z hz

lemma CloseAt.chop [NeZero X] [NeZero b] (h₀ : CloseAt n (d*b) V ε) (hd : 0 < d)
    (hA : 0 < h) (hB : 0 < H) (ha : h*2^(d*b) ≤ n) (hb : H ≤ n)
    (hf : f ∈ Cube (ZMod X) 1) (hg : g ∈ Cube (ZMod X) 1) :
    |𝔼 x, V x * (chopped X d b 1 h f x * shift (ray X (d*b) H) g x)| ≤ ε := by
  simp only [chop_eq,expect_mul,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun z _ => ?_)
  let a := tags d h z
  have he : fullTest X (d*b) a f = shift (ray X (d*b) (a 0)) f := by
    rw [full_head]
    have h₁ : fullTest X (d*b) (fun i : Fin 0 => a i.succ) f = f := by
      funext x
      simp only [fullTest,probeList,Finset.sum_of_isEmpty,Nat.cast_zero,add_zero,
        expect_const univ_nonempty]
    rw [h₁]
  change |𝔼 x, V x * (fullTest X (d*b) a f x * _)| ≤ ε
  rw [he]
  exact h₀ _ _ (tags_ok hd hA z 0).1 hB ((tags_ok hd hA z 0).2.trans ha) hb f hf g hg


end
end Linnik2.Cubes.Full.Half

end

/- CoarseCross -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}

def CrossAt [NeZero X] (d h b C : ℕ) (V : ZMod X → ℝ) (ε : ℝ) :=
  ∀ H : ℕ, 0 < H → H ≤ C →
    ∀ f ∈ Cube (ZMod X) 1, ∀ g ∈ Cube (ZMod X) 1,
    |𝔼 x, V x * (shift (ray X d h) f x * shift (ray X b H) g x)| ≤ ε

theorem cross_change (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hd' : d ∣ b)
    (C : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X → CrossAt d h b C (wheelRaw m X-wheelRaw n X) ε := by
  obtain ⟨a,rfl⟩ := hd'
  have ha := Nat.pos_of_mul_pos_left hb
  let : NeZero a := ⟨ha.ne'⟩
  have hδ : 0 < ε/4 := by positivity
  filter_upwards [paired_change hb (half_pos he),eventually_ge_atTop (h*2^(d*a)),
    eventually_ge_atTop C] with n hn h₁ h₂
  intro m hm
  filter_upwards [hn m hm,chop_round 1 hd ha zero_lt_one hδ] with X hX ht
  intro _ hx H hH hC f hf g hg
  let : NeZero (span (d*a) X) := ⟨ht.1.ne'⟩
  have h₀ := (hX hx).chop hd hh hH h₁ (hC.trans h₂) hf hg
  refine (price_sup (ε:=ε/4) (raw_diff hx ((wheel_chain hm).trans hx)) ?_).trans
    ((add_le_add h₀ le_rfl).trans_eq (by ring))
  intro x
  rw [←sub_mul,abs_mul,←ray_one]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cube.mp (cube_shift _ hg) x)).trans
    (ht.2.2 h f (cube.mp hf) x)

lemma CrossAt.scale [NeZero X] (ht : CrossAt d h b C V ε) (hu : 0 < U)
    (hH : 0 < H) (hc : H ≤ C) (hf : f ∈ Cube (ZMod X) 1) (hg : g ∈ Cube (ZMod X) U) :
    |𝔼 x, V x * (shift (ray X d h) f x * shift (ray X b H) g x)| ≤ U*ε := by
  have h' : U⁻¹ • g ∈ Cube (ZMod X) 1 := by
    refine cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hu)]
    exact (inv_mul_le_iff₀ hu).mpr (by rw [mul_one];exact cube.mp hg _)
  have h₀ := ht H hH hc f hf _ h'
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm _ U⁻¹,←mul_expect,abs_mul,
    abs_of_pos (inv_pos.mpr hu)] at h₀
  exact (inv_mul_le_iff₀ hu).mp h₀


end
end Linnik2.Cubes.Full.Half

end

/- CoarseMove -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}

lemma CrossAt.move [NeZero X] (ht : CrossAt d h b C V ε) (hu : 0 < U)
    (hα : ∀ i, 0 < α i ∧ α i ≤ C) {y : J → ZMod X → ℝ} (hy : ∀ i, y i ∈ Cube (ZMod X) U) :
    Model.mass (shift (-(ray X d h)) (V * raySum b α y)) ≤ Fintype.card J*(U*ε) := by
  rw [←one_mul (Model.mass _)]
  refine l1 zero_le_one fun f hf => ?_
  rw [←pair_adj]
  have he :
      pair (V * raySum b α y) (shift (ray X d h) f) =
      ∑ i, 𝔼 x, V x * (shift (ray X d h) f x * shift (ray X b (α i)) (y i) x) := by
    rw [Model.pair,←expect_sum_comm]
    refine expect_congr rfl fun x _ => ?_
    rw [Pi.mul_apply,raySum,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ =>
    ht.scale hu (hα i).1 (hα i).2 hf (hy i))).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem move_sum (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hd' : d ∣ b)
    (hα : ∀ i, 0 < α i ∧ α i ≤ C) (hu : 0 < U) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ n : ℕ, q ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel n.factorial ∣ X → ∀ y : J → ZMod X → ℝ, (∀ i, y i ∈ Cube (ZMod X) U) →
    Model.mass (shift (-(ray X d h)) (wheelRaw n X * raySum b α y) -
      shift (-(ray X d h)) (wheelRaw q X * raySum b α y)) ≤ ε := by
  let δ := ε/((Fintype.card J:ℝ)+1)/U
  have hδ : 0 < δ := by unfold δ;positivity
  filter_upwards [cross_change hd hh hb hd' C hδ] with q hq
  intro n hn
  filter_upwards [hq n hn] with X hX
  intro _ hx y hy
  rw [←map_sub,←sub_mul]
  refine ((hX hx).move hu hα hy).trans ?_
  rw [show U*δ = ε/((Fintype.card J:ℝ)+1) from mul_div_cancel₀ _ hu.ne']
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))


end
end Linnik2.Cubes.Full.Half

end

/- CoarseDensity -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}

def density (q : ℕ) (l : (ZMod w)ˣ) (F : ZMod X → ℝ) :=
  wheelRaw q X * (color l * (1 + F))

def traceRay (q d h : ℕ) (l : (ZMod w)ˣ) (F : ZMod X → ℝ) :=
  shift (-(ray X d h)) (density q l F)

def Resolution.width (A : Resolution s) (w : ℕ) : ℝ :=
  ((w.totient:ℝ)+1)*(1+A.radius)

lemma Resolution.width_pos (A : Resolution s) (w : ℕ) : 0 < A.width w := by
  have hp := A.pos
  unfold width
  positivity

abbrev Resolution.directions (A : Resolution s) (k : ℕ) : Option (Table (k+1) A.count) → ℕ :=
  packLabel label

lemma Resolution.direction_bounds (A : Resolution s) (k : ℕ)
    (i : Option (Table (k+1) A.count)) :
    0 < A.directions k i ∧ A.directions k i ≤ A.count+1 := by
  cases i with
  | none => exact ⟨zero_lt_one,Nat.succ_le_succ (Nat.zero_le _)⟩
  | some j => exact ⟨label_positive ..,Nat.le_succ_of_le (j 0).isLt⟩

lemma Resolution.pack [NeZero X] (A : Resolution s) [NeZero (span A.stage.factorial X)]
    (hw : w ∣ wheel s.factorial) (hw' : w ∣ X) (l : (ZMod w)ˣ) (hf : A.has (k+1) f) :
    ∃ y : Option (Table (k+1) A.count) → ZMod X → ℝ,
      (∀ i, y i ∈ Cube (ZMod X) (A.width w)) ∧
      color l * (1+f) = raySum A.stage.factorial (A.directions k) y := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact pack_sum (hw.trans (wheel_chain A.high)) (color_inv l hw')
    (cube_bigger (color_cube l) (le_add_of_nonneg_right zero_le_one)) label hu A.pos.le
    (by positivity)

def Resolution.ceiling (A : Resolution s) (k w q : ℕ) :=
  residueMass q.factorial * (Fintype.card (Option (Table (k+1) A.count)) * A.width w)

lemma Resolution.ceiling_pos (A : Resolution s) (k w q : ℕ) : 0 < A.ceiling k w q := by
  have h₀ := A.width_pos w
  have h₁ := zero_lt_one.trans_le (residue_ge q.factorial)
  unfold ceiling
  positivity

lemma Resolution.density_cap [NeZero X] (A : Resolution s) [NeZero (span A.stage.factorial X)]
    (hw : w ∣ wheel s.factorial) (hw' : w ∣ X) (l : (ZMod w)ˣ) (hf : A.has (k+1) f) (q : ℕ) :
    density q l f ∈ Cube (ZMod X) (A.ceiling k w q) := by
  obtain ⟨y,hy,he⟩ := A.pack hw hw' l hf
  rw [density,he]
  exact cube_mult (raw_cap ..) (raySum_cap _ hy)


end
end Linnik2.Cubes.Full.Half

end

/- CoarseTrace -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}

open Linnik2.Skew.Band.Mean
variable {X T k h d b K : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {a : J → Fin k → ℕ}
variable {w : ℕ} {l : (ZMod w)ˣ} {v : ZMod X → ℝ}
open Model
variable {q s : ℕ} {D η δ : ℝ}
open Strong (degree powerCap major)
variable {H : ℕ}
open Strong (pulse marginalBound Window Rows)
variable {Z F : Dom n N → ℝ}
variable {V : ZMod X → ℝ}
variable {j t : ℕ} {χ : ZMod X → ℝ} {u : Fin j → ZMod X → ℝ}
variable {U : ℝ} {α : J → ℕ} {z₀ : ZMod X → ℝ}

theorem Resolution.trace_fit (A : Resolution s) (k : ℕ) (hw : w ∣ wheel s.factorial)
    (hd : 0 < d) (hh : 0 < h) (hs : d ≤ s) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ n : ℕ, q ≤ n → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ l : (ZMod w)ˣ, ∀ F : Dom n N → ℝ, A.has (k+1) F →
      density q l F ∈ Cube (Dom n N) (A.ceiling k w q) ∧
      Model.mass (traceRay n d h l F - traceRay q d h l F) ≤ ε := by
  have h₀ := Nat.factorial_pos A.stage
  have h₁ := move_sum hd hh h₀ (Nat.dvd_factorial hd (hs.trans A.high))
    (A.direction_bounds k) (A.width_pos w) he
  filter_upwards [h₁,eventually_ge_atTop s] with q hq hq'
  intro n hn
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [ht.eventually (hq n hn),
    ht.eventually ((span_grows h₀).eventually_ge_atTop 1)] with N hN hs'
  intro _ l F hF
  let : NeZero (span A.stage.factorial (wheel n.factorial*N)) := ⟨by omega⟩
  have hX : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  have hw' := hw.trans ((wheel_chain (hq'.trans hn)).trans hX)
  obtain ⟨y,hy,hy'⟩ := A.pack hw hw' l hF
  refine ⟨A.density_cap hw hw' l hF q,?_⟩
  simp only [traceRay,density,hy']
  exact hN hX y hy

def primeRay (d h : ℕ) (l : (ZMod w)ˣ) (X : ℕ) :=
  shift (-(ray X d h)) (P X * color l)

lemma error_adj (Z : Dom n N → ℝ) (l : (ZMod w)ˣ) (d h : ℕ) (f : Dom n N → ℝ) :
    pair (errorSignal n N l Z) (shift (ray _ d h) f) =
      pair (primeRay d h l _ - traceRay n d h l Z) f := by
  have ht : errorSignal n N l Z = P _ * color l - density n l Z := by
    funext x
    simp only [errorSignal,localPrime,localWheel,density,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
      Pi.one_apply,wheelRaw_eq]
    ring
  rw [ht,pair_adj,map_sub,pair_symm]
  rfl


end
end Linnik2.Cubes.Full.Half

end

/- TrimScalar -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

def trim (C x : ℝ) := min C (max 0 x)

variable {x y C : ℝ}

lemma trim_range (hc : 0 ≤ C) (x : ℝ) : 0 ≤ trim C x ∧ trim C x ≤ C :=
  ⟨le_min hc (le_max_left _ _),min_le_left _ _⟩

lemma trim_small (hc : 0 < C) (hy : 0 ≤ y) (x : ℝ) :
    (x-trim C x)^2 ≤ 2*((x-y)*(x-trim C x)) + y^8/C^6 := by
  rcases le_total x 0 with hx|hx
  · rw [trim,max_eq_left hx,min_eq_right hc.le,sub_zero]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hx hy,sq_nonneg x,
      show 0 ≤ y^8/C^6 by positivity]
  rw [trim,max_eq_right hx]
  rcases le_total x C with ha|ha
  · rw [min_eq_right ha,sub_self,mul_zero]
    simp only [zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [min_eq_left ha]
  rcases le_total y C with h|h
  · linarith only [sq_nonneg (x-C),show 0 ≤ y^8/C^6 by positivity,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  have he : (y-C)^2 ≤ y^8/C^6 := by
    refine (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self y hc.le) 2).trans ?_
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le h _) (sq_nonneg _)).trans_eq
      (pow_add _ 2 6).symm
  linarith only [he,sq_nonneg (x-y)]

lemma trim_eighth (hc : 0 ≤ C) (hy : 0 ≤ y) (x : ℝ) :
    (trim C x)^8 ≤ 2*((x-y)*(trim C x)^7) + 256*y^8 := by
  have hv := (trim_range hc x).1
  have ht : (trim C x)^8 ≤ x*(trim C x)^7 := by
    rcases le_total x 0 with h|h
    · rw [trim,max_eq_left h,min_eq_right hc]
      norm_num
    rw [pow_succ',trim,max_eq_right h]
    exact mul_le_mul_of_nonneg_right (min_le_right ..) (by rw [trim,max_eq_right h] at hv;positivity)
  have hu : 2*y*(trim C x)^7 ≤ (trim C x)^8 + 256*y^8 := by
    rcases le_total (2*y) (trim C x) with h|h
    · rw [pow_succ' _ 7]
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h 7) (by positivity : 0 ≤ 2*y)
    exact H.trans ((show 2*y*(2*y)^7 = 256*y^8 by ring).le.trans
      (le_add_of_nonneg_left (by positivity)))
  linarith only [ht,hu]


end
end Linnik2.Model

end

/- TrimMask -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {y s v z χ t u : G → ℝ} {C D A B H K δ η θ : ℝ}

def BinaryMask (χ : G → ℝ) := ∀ x, χ x = 0 ∨ χ x = 1

omit [Fintype G] in
lemma clipTop_binary (C : ℝ) (y : G → ℝ) : BinaryMask (clipTop C y) := by
  intro x
  unfold clipTop
  split <;> simp

def trimmed (C : ℝ) (χ s : G → ℝ) := χ * (trim C ∘ s)

def discrepancy (C : ℝ) (χ s : G → ℝ) := χ * s - trimmed C χ s

omit [Fintype G] in
lemma discrepancy_eq (C : ℝ) (χ s : G → ℝ) :
    discrepancy C χ s = χ * ((fun x => x-trim C x) ∘ s) := by
  funext x
  simp only [discrepancy,trimmed,Pi.sub_apply,Pi.mul_apply,Function.comp_apply,mul_sub]

omit [Fintype G] in
lemma BinaryMask.power7 (h : BinaryMask χ) (C : ℝ) (s : G → ℝ) :
    (trimmed C χ s)^7 = χ * ((fun x => (trim C x)^7) ∘ s) := by
  funext x
  rcases h x with a|a <;> simp [trimmed,a]

omit [Fintype G] in
lemma BinaryMask.trimmed_range (h : BinaryMask χ) (hc : 0 ≤ C) (s : G → ℝ) (x : G) :
    0 ≤ trimmed C χ s x ∧ trimmed C χ s x ≤ C := by
  simp only [trimmed,Pi.mul_apply,Function.comp_apply]
  rcases h x with a|a
  · rw [a,zero_mul];exact ⟨le_rfl,hc⟩
  rw [a,one_mul]
  exact trim_range hc _

omit [Fintype G] in
lemma BinaryMask.discrepancy_cap (h : BinaryMask χ) (hc : 0 ≤ C) (hs : χ*s ∈ Cube G B) :
    discrepancy C χ s ∈ Cube G (B+C) := by
  refine cube.mpr fun x => (abs_sub ((χ*s) x) (trimmed C χ s x)).trans (add_le_add (cube.mp hs x) ?_)
  rw [abs_of_nonneg (h.trimmed_range hc s x).1]
  exact (h.trimmed_range hc s x).2

lemma BinaryMask.small (h : BinaryMask χ) (hc : 0 < C) (hy : ∀ x, 0 ≤ y x) (s : G → ℝ) :
    size (discrepancy C χ s) ≤
      2*pair (s-y) (discrepancy C χ s) + (𝔼 x, y x^8)/C^6 := by
  rw [size,pair,mul_expect,div_eq_mul_inv,expect_mul,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [discrepancy_eq,Pi.mul_apply,Function.comp_apply,Pi.sub_apply,←div_eq_mul_inv]
  rcases h x with a|a
  · rw [a,zero_mul,mul_zero,mul_zero,zero_add]
    norm_num
    positivity
  rw [a,one_mul]
  exact trim_small hc (hy x) _

lemma BinaryMask.eighth (h : BinaryMask χ) (hc : 0 ≤ C) (hy : ∀ x, 0 ≤ y x) (s : G → ℝ) :
    (𝔼 x, trimmed C χ s x ^ 8) ≤
      2*pair (s-y) ((trimmed C χ s)^7) + 256*(𝔼 x, y x^8) := by
  rw [pair,mul_expect,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  simp only [trimmed,Pi.pow_apply,Pi.mul_apply,Function.comp_apply,Pi.sub_apply]
  rcases h x with a|a
  · rw [a,zero_mul]
    norm_num
    positivity
  rw [a,one_mul]
  exact trim_eighth hc (hy x) _


end
end Linnik2.Model

end

/- TrimGate -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {y s v z χ t u : G → ℝ} {C D A B H K δ η θ : ℝ}

open Fusion

lemma pair_abs_bound (hf : size f ≤ A) (hg : size g ≤ B) :
    |pair f g| ≤ Real.sqrt (A*B) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (expect_mul_sq_le_sq_mul_sq univ f g).trans
    (mul_le_mul hf hg (size_nn _) ((size_nn _).trans hf))

lemma mass_bound (hf : size f ≤ A) : mass f ≤ Real.sqrt A := by
  apply Real.le_sqrt_of_sq_le
  have h := sq_avg (fun x => |f x|)
  simp only [sq_abs] at h
  exact h.trans hf

omit [Fintype G] in
lemma gate_cube (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (f : G → ℝ) :
    gate θ ∘ f ∈ Cube G 1 := by
  refine cube.mpr fun x => ?_
  rw [Function.comp_apply,abs_of_nonneg (gate_nn hθ _)]
  exact (min_le_left ..).trans hθ'

def insideGate (C θ : ℝ) (χ s : G → ℝ) :=
  χ * ((fun x => gate θ (trim C x)) ∘ s)

lemma BinaryMask.gate_eq (h : BinaryMask χ) (C θ : ℝ) (y s : G → ℝ) :
    pair (y-trimmed C χ s) (gate θ ∘ trimmed C χ s) =
      pair (y-s) (insideGate C θ χ s) + pair (discrepancy C χ s) (gate θ ∘ trimmed C χ s) +
      pair y ((1-χ)*(gate θ ∘ trimmed C χ s)) := by
  simp only [pair,insideGate,discrepancy,trimmed,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,
    Function.comp_apply,←expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  rcases h x with a|a <;> (rw [a]; simp)
  ring

lemma BinaryMask.gate_bound (h : BinaryMask χ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hy : size y ≤ A) (ht : size (1-χ) ≤ ε)
    (h₁ : pair (y-s) (insideGate C θ χ s) ≤ 3*ε)
    (h₂ : size (discrepancy C χ s) ≤ 14*ε) :
    pair (y-trimmed C χ s) (gate θ ∘ trimmed C χ s) ≤
      3*ε + Real.sqrt (14*ε) + Real.sqrt (A*ε) := by
  let g := gate θ ∘ trimmed C χ s
  have hg := gate_cube hθ hθ' (trimmed C χ s)
  have hi : size ((1-χ)*g) ≤ ε := by
    rw [mul_comm,←wsize_one]
    exact (wsize_damp (t:=(1 : G → ℝ)) (fun _ => zero_le_one) hg (1-χ)).trans (by rw [wsize_one];exact ht)
  have hc := physical (g:=discrepancy C χ s) hg
  rw [one_mul] at hc
  rw [h.gate_eq]
  apply add_le_add _ ((le_abs_self _).trans (pair_abs_bound hy hi))
  rw [pair_symm (discrepancy C χ s)]
  exact add_le_add h₁ ((le_abs_self _).trans (hc.trans (mass_bound h₂)))


end
end Linnik2.Model

end

/- TrimControl -/
section
namespace Linnik2.Model
open Finset
open scoped BigOperators
noncomputable section

variable {ι G : Type*} [Fintype G] {p w f g : G → ℝ} {R U ε : ℝ}
variable {y s v z χ t u : G → ℝ} {C D A B H K δ η θ : ℝ}

structure Compared (u s z t : G → ℝ) (η δ : ℝ) : Prop where
  near : mass (u-s) ≤ η
  step : ∀ g, pair (s-z) g ^ 2 ≤ δ*wsize t g

lemma Compared.error (h : Compared u s z t η δ) (hh : f ∈ Cube G B) (hb : 0 ≤ B)
    (h₀ : B*η ≤ ε) (ht : δ*wsize t f ≤ K^2) (hk : 0 ≤ K)
    (hf : |pair (y-z) f| ≤ ε) : |pair (y-u) f| ≤ 2*ε+K := by
  have h₁ := (physical (g:=u-s) hh).trans
    ((mul_le_mul_of_nonneg_left h.near hb).trans h₀)
  rw [pair_symm] at h₁
  have h₂ : |pair (s-z) f| ≤ K := by
    apply (sq_le_sq₀ (abs_nonneg _) hk).mp
    rw [sq_abs]
    exact (h.step _).trans ht
  rw [pair_sub] at hf h₁ h₂ ⊢
  rw [abs_le] at hf h₁ h₂ ⊢
  constructor <;> linarith only [hf.1,hf.2,h₁.1,h₁.2,h₂.1,h₂.2]

lemma Compared.small (h : Compared s u z t η δ) (hc : 0 < C) (he : 0 < ε)
    (hm : BinaryMask χ) (hy : ∀ x, 0 ≤ y x) (hy' : (𝔼 x, y x^8)/C^6 ≤ ε)
    (hs : χ*s ∈ Cube G B) (hb : 0 ≤ B) (hn : (B+C)*η ≤ ε)
    (ht : δ*wsize t (discrepancy C χ s) ≤ ε*(size (discrepancy C χ s)/2 + ε))
    (hf : |pair (y-z) (discrepancy C χ s)| ≤ ε) :
    size (discrepancy C χ s) ≤ 14*ε := by
  let f := discrepancy C χ s
  have hk : 0 ≤ ε + size f/4 := add_nonneg he.le (by have := size_nn f;positivity)
  have h₀ := h.error (hm.discrepancy_cap hc.le hs) (by positivity) hn
    (ht.trans (by change ε*(size f/2+ε) ≤ _;linarith only [sq_nonneg (size f)])) hk hf
  have h₁ := hm.small hc hy s
  change |pair (y-s) (discrepancy C χ s)| ≤ 2*ε+(ε + size (discrepancy C χ s)/4) at h₀
  rw [pair_sub,abs_le] at h₀
  rw [pair_sub] at h₁
  linarith only [hy',h₀.1,h₁]


end
end Linnik2.Model

end
