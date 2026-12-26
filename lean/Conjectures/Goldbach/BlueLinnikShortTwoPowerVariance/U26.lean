import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U25
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger026 for the common LinnikFiveUnconditional environment.

/- StrandTrain -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma FromTrain.stable (hV : FromTrain 𝒱 s k V) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    StableBound 𝒱 k V := by
  obtain ⟨Q,i,D,hD,h⟩ := hV
  filter_upwards [eventually_ge_atTop Q.stage] with r hr
  let d := Q.stage.factorial
  have hd : 0 < d := Nat.factorial_pos _
  obtain ⟨b,hb⟩ := Nat.factorial_dvd_factorial hr
  change r.factorial = d*b at hb
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos r : 0 < d*b)
  let : NeZero b := ⟨hb'.ne'⟩
  let a : Table k Q.count → Fin k → ℕ := label
  let c := Q.count*2^(d*b)
  let J := Table k Q.count × WordSpace b k
  have ha (i : J) (j : Fin k) : 0 < refineTag d b a i j ∧ refineTag d b a i j ≤ c := by
    have h₀ := tags_ok hd (label_positive i.1 j) i.2 j
    exact ⟨h₀.1,h₀.2.trans (Nat.mul_le_mul_right _ (i.1 j).isLt)⟩
  have hR := Q.pos
  refine ⟨Fintype.card J*Q.radius+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop i,eventually_ge_atTop 1]
    with m hm hi hm'
  intro ε he
  filter_upwards [h,(o.space_tends.eventually (split_close a hd hb' hR he)).filter_mono hv]
    with x hx hX
  obtain ⟨_,z,⟨u,hu,rfl⟩,_,hz,hz'⟩ := hx
  let v := rowSum (d*b) (refineTag d b a) (share b k u)
  have hh : signedBound Unit (d*b) k m (Fintype.card J*Q.radius) v :=
    signed_row hm' (fun i j => (ha i j).1) (fun i j => (ha i j).2.trans hm)
      hR (share_bound hu)
  rw [hb]
  refine ⟨_,(hh.shade hz hi).weaken (le_add_of_nonneg_right zero_le_one),?_⟩
  rw [hz']
  refine Model.cube.mpr fun y => ?_
  rw [Pi.sub_apply,shadeOff,shadeOff,←sub_mul]
  exact hz.bound (f:=rowSum d a u - v) (fun t => hX u hu t) y


end
end Linnik2.Cubes.Full.Half

end

/- StrandProfile -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

theorem FromTrain.fixed_stable (hV : FromTrain 𝒱 s k V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (q h : ℕ) :
    StableBound 𝒱 k (fixedTrace q d h V) := by
  let W : FieldAt := fun x => wheelRaw q x.modulus
  have h₀ : 0 < residueMass q.factorial := zero_lt_one.trans_le (residue_ge _)
  have hw : ∀ᶠ x in 𝒱,
      W x ∈ Cube x.Space (residueMass q.factorial) ∧ Invariant (wheel q.factorial) (W x) := by
    filter_upwards [(o.tends.eventually_ge_atTop q).filter_mono hv] with x hx
    exact ⟨raw_cap _ _,raw_inv ((wheel_chain hx).trans (dvd_mul_right _ x.period))⟩
  have hf := (((stable_one hv).add (hV.stable hv)).cover h₀ hw).trace hv hd h
  have he : fixedTrace q d h V =
      (fun x => shift (-(ray x.modulus d h)) ((W*(1+V)) x)) := by
    funext x
    rw [fixedTrace,traceRay,density,color_trivial,one_mul]
    rfl
  exact he.symm ▸ hf


end
end Linnik2.Cubes.Full.Half

end

/- StrandCap -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable [NeZero (span d X)]

lemma SignedTerm.cap (hf : SignedTerm I d k m 1 f) : f ∈ Cube (ZMod X) 1 := by
  obtain ⟨e,a,ha,hb,u,hu,v,hv,hi,rfl⟩ := hf
  have hh : signedWeave d e a u ∈ Cube (ZMod X) 1 := by
    refine Model.cube.mpr fun x => ?_
    rw [signedWeave,abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun i _ => fullTest_bound _ (hu i) _)
  simpa only [one_mul] using cube_mult hv hh

lemma SignedSum.cap (hf : SignedSum I d k m f A) : f ∈ Cube (ZMod X) A := by
  induction hf with
  | mono h => exact h.cap
  | plus _ _ h g => exact cube_add h g
  | scale r _ h =>
    refine Model.cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (Model.cube.mp h _) (abs_nonneg _)

lemma signedBound.cap (hf : signedBound I d k m A f) : f ∈ Cube (ZMod X) A := by
  obtain ⟨r,hr,h⟩ := hf
  exact cube_bigger hr.cap h


end
end Linnik2.Cubes.Full.Half

end

/- StrandNear -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma square_close {x y : ℝ} (he : ε ≤ 1) (hh : |x-y| ≤ ε) (hy : |y| ≤ D) :
    |x^2-y^2| ≤ ε*(2*D+1) := by
  rw [sq_sub_sq,abs_mul,mul_comm]
  refine mul_le_mul hh ?_ (abs_nonneg _) ((abs_nonneg _).trans hh)
  rw [show x+y = y+y+(x-y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hy hy))
    (hh.trans he)).trans_eq (by ring))

lemma wsize_near [NeZero X] (hz : ∀ x, 0 ≤ z x) (hm : (𝔼 x, z x) ≤ 2)
    (he : ε ≤ 1) (hf : f-g ∈ Cube (ZMod X) ε) (hg : g ∈ Cube (ZMod X) D) :
    |wsize z f - wsize z g| ≤ 2*(ε*(2*D+1)) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (cube.mp hg 0)
  have he' : 0 ≤ ε := (abs_nonneg _).trans (cube.mp hf 0)
  unfold wsize
  rw [←expect_sub_distrib]
  refine (abs_expect_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hm (show 0 ≤ ε*(2*D+1) by positivity)))
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_sub,abs_mul,abs_of_nonneg (hz x)]
  exact mul_le_mul_of_nonneg_left (square_close he (cube.mp hf x) (cube.mp hg x)) (hz x)


end
end Linnik2.Cubes.Full.Half

end

/- StrandControl -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma strand_parameters (hD : 0 < D) (hC : 0 < C) (he : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧
      2*(δ*(2*D+1)) + C*(2*(δ*(2*D+1)) + D*D*η) ≤ ε := by
  let r := 2*(2*D+1) + C*(2*(2*D+1) + D*D)
  have hr : 0 < r := by unfold r;positivity
  let δ := min 1 (ε/r)
  have hδ : 0 < δ := lt_min one_pos (div_pos he hr)
  refine ⟨δ,δ,hδ,min_le_left ..,hδ,?_⟩
  have hu : δ*r ≤ ε := (le_div_iff₀ hr).mp (min_le_right ..)
  unfold r at hu
  linarith only [hu]

lemma signed_transfer [NeZero X] [NeZero (span d X)]
    (hP : (𝔼 x, P X x) ≤ 2) (hw : wheel m.factorial ∣ X)
    (hs : weighs_signed d k m I (P X) (wheelRaw m X) C η)
    (hu : signedBound I d k m D g) (hf : f-g ∈ Cube (ZMod X) δ)
    (hC : 0 < C) (hd : δ ≤ 1) (hη : 0 < η)
    (hδ : 2*(δ*(2*D+1)) + C*(2*(δ*(2*D+1)) + D*D*η) ≤ ε) :
    wsize (P X) f ≤ C*wsize (wheelRaw m X) f + ε := by
  have hh := (abs_le.mp (wsize_near (fun x => (P_range x).1) hP hd hf hu.cap)).2
  have hm := (abs_le.mp (wsize_near (raw_nn m X) ((raw_mean hw).le.trans one_le_two)
    hd hf hu.cap)).1
  have ht : wsize (P X) g ≤ C*(wsize (wheelRaw m X) g + D*D*η) :=
    hu.fits hs le_rfl hC.le hη.le
  linarith only [hh,ht,hδ,mul_le_mul_of_nonneg_left hm hC.le]


end
end Linnik2.Cubes.Full.Half

end

/- StrandSieve -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

def SmoothSum (𝒱 : Ultrafilter Sample) (I : Type) [Fintype I] (k : ℕ) (F : FieldAt) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝒱,
    ∃ f : x.Func, signedBound I r.factorial k m D f ∧ F x-f ∈ Cube x.Space ε

def PrimeSquareBound (𝒱 : Ultrafilter Sample) (C : ℝ) (F : FieldAt) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
    wsize (P x.modulus) (F x) ≤ C*wsize (wheelRaw m x.modulus) (F x) + ε

variable [DecidableEq I] [Nonempty I]

theorem SmoothSum.pays (hf : SmoothSum 𝒱 I k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hj : p.first ≤ j) (hy : Serves (Bool × I) (p.narrow j))
    (hk : 2*exponent (Vertex (Bool × I)) < k) :
    PrimeSquareBound 𝒱 (4.001 * Setting.fee j) F := by
  intro ε he
  obtain ⟨r,D,hD,h⟩ := hf.exists
  have hr := Nat.factorial_pos r
  have hp := Setting.fee_pos j
  have hC : 0 < 4.001 * Setting.fee j := by positivity
  obtain ⟨δ,η,hδ,hd,hη,hδ'⟩ := strand_parameters hD hC he
  filter_upwards [p.price_signed hj hy hr hk hη,h] with m hm h₀
  have hb := o.sitewise (P:=fun n N [_] => weighs_signed r.factorial k m I
      (P (wheel n.factorial*N)) (wheelRaw m (wheel n.factorial*N)) (4.001*Setting.fee j) η)
    ((eventually_ge_atTop m).mono hm)
  filter_upwards [h₀ _ hδ, hb.filter_mono hv,
    (o.tends.eventually_ge_atTop m).filter_mono hv,(o.span hr).filter_mono hv,
    (o.space_tends.eventually (PNT zero_lt_one)).filter_mono hv] with x hx hs hmx hh hP
  let : NeZero (span r.factorial x.modulus) := ⟨hh.ne'⟩
  obtain ⟨f,hf',hu⟩ := hx
  exact signed_transfer (by linarith only [(abs_le.mp hP).2])
    ((wheel_chain hmx).trans (dvd_mul_right _ x.period)) hs hf' hu hC hd hη hδ'


end
end Linnik2.Cubes.Full.Half

end

/- StrandMix -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma cube_product_error {u v : ZMod X → ℝ} (hD : 0 < D)
    (hf : f ∈ Cube (ZMod X) D) (hg : g ∈ Cube (ZMod X) D)
    (hu : u-f ∈ Cube (ZMod X) (min 1 (ε/(1+2*D))))
    (hv : v-g ∈ Cube (ZMod X) (min 1 (ε/(1+2*D)))) :
    u*v-f*g ∈ Cube (ZMod X) ε := by
  let δ := min 1 (ε/(1+2*D))
  have h₀ : δ*(1+2*D) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have h₁ := cube_add (cube_add (cube_mult (cube_bigger hu (min_le_left ..)) hv)
    (cube_mult hf hv)) (cube_mult hu hg)
  rw [show u*v-f*g = (u-f)*(v-g) + f*(v-g) + (u-f)*g by ring]
  exact cube_bigger h₁ (show 1*δ+D*δ+δ*D ≤ ε by linarith only [h₀])

theorem StableBound.product (hf : StableBound 𝒱 k F) (hg : StableBound 𝒱 k G)
    (hv : (𝒱 : Filter Sample) ≤ o.models) :
    SmoothSum 𝒱 (Bool × Unit) k (F*G) := by
  filter_upwards [hf,hg] with r h₁ h₂
  obtain ⟨B,hB,hb⟩ := h₁
  obtain ⟨C,hC,hc⟩ := h₂
  let D := B+C
  have hD : 0 < D := add_pos hB hC
  refine ⟨D*D,by positivity,?_⟩
  filter_upwards [hb,hc] with m hm hm'
  intro ε he
  have hδ : 0 < min 1 (ε/(1+2*D)) := by positivity
  filter_upwards [hm _ hδ,hm' _ hδ,(o.span (Nat.factorial_pos r)).filter_mono hv] with x hx hx' hs
  let : NeZero (span r.factorial x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,hf',hu⟩ := hx
  obtain ⟨g,hg',hw⟩ := hx'
  have a := hf'.weaken (le_add_of_nonneg_right hC.le)
  have b := hg'.weaken (le_add_of_nonneg_left hB.le)
  exact ⟨f*g,a.mix b,cube_product_error hD a.cap b.cap hu hw⟩


end
end Linnik2.Cubes.Full.Half

end

/- ShoreProduct -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {a b f g u v z w y t : ℝ}

lemma clip_step (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : u ≤ 5*w) (hg : |g| ≤ B) :
    |f*g| ≤ B* |f-u| + 5*z* |g-v| + (5*B* |w-z| + u*v) := by
  let t := min u (5*z)
  have ht : 0 ≤ t := le_min hu (by positivity)
  have hl : t ≤ u := min_le_left ..
  have hb : 0 ≤ B := (abs_nonneg _).trans hg
  have ha : |u-t| ≤ 5* |w-z| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    rcases le_total u (5*z) with h|h
    · rw [show t = u from min_eq_left h,sub_self]
      positivity
    rw [show t = 5*z from min_eq_right h]
    linarith only [hr,le_abs_self (w-z)]
  have e : f*g = (f-u)*g + t*(g-v) + ((u-t)*g + t*v) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)
  · rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (min_le_right ..) (abs_nonneg _)
  · rw [abs_mul,mul_right_comm]
    exact mul_le_mul ha hg (abs_nonneg _) (by positivity)
  · rw [abs_of_nonneg (mul_nonneg ht hv)]
    exact mul_le_mul_of_nonneg_right hl hv

lemma cross_step (hf : |f| ≤ A) (hg : |g| ≤ B) (ht : 0 ≤ t)
    (h : |f*g| ≤ a + b + t) :
    (f*g)^2 ≤ 2*a^2 + 2*b^2 + 2*(A*B)*t := by
  have he : |f*g| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)
  have hc := mul_le_mul_of_nonneg_left h (abs_nonneg (f*g))
  rw [←sq,sq_abs] at hc
  have h₀ := sq_nonneg (|f*g|-2*a)
  have h₁ := sq_nonneg (|f*g|-2*b)
  rw [sub_sq,sq_abs] at h₀ h₁
  linarith only [hc,h₀,h₁,mul_le_mul_of_nonneg_right he ht]


end
end Linnik2.Cubes.Full.Half

end

/- ShoreUnit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma terrain_unit [NeZero X] [NeZero (span 1 X)] (hw : wheel (0:ℕ).factorial ∣ X) (x : ZMod X) :
    terrain 0 X 1 1 x = wheelRaw 0 X x := by
  have he (i : Fin (span 1 X)) :
      wheelRaw 0 X (x + -(ray X 1 1 i)) = wheelRaw 0 X x := by
    have h₂ : wheel (0:ℕ).factorial = 2 := by decide
    have hd : 2 ∣ 1*2^(1*i.val+1) :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    obtain ⟨t,ht⟩ := hd
    have H : -(ray X 1 1 i) = (wheel (0:ℕ).factorial:ZMod X)*(-t:ZMod X) := by
      rw [ray,ht,h₂,Nat.cast_mul,mul_neg]
    rw [H,raw_inv hw _ _]
  simp only [terrain,shift_at,Pi.neg_apply,he,expect_const univ_nonempty]

lemma unit_dom [NeZero X] [NeZero (span 1 X)] (hw : wheel m.factorial ∣ X)
    (x : ZMod X) :
    wheelRaw m X x ≤ wheelRaw m X x * terrain 0 X 1 1 x ^ 2 := by
  have hd := wheel_chain (Nat.zero_le m)
  rw [terrain_unit (hd.trans hw)]
  by_cases h : (wheel m.factorial).Coprime x.val
  · have he : 1 ≤ wheelRaw 0 X x := by
      rw [wheelRaw,scale,ite_eq_left (h.of_dvd_left hd)]
      exact residue_ge _
    exact le_mul_of_one_le_right (raw_nn ..) (one_le_pow₀ he)
  simp only [wheelRaw,scale,h,↓reduceIte,zero_mul,le_refl]

lemma unit_size [NeZero X] [NeZero (span 1 X)] (hw : wheel m.factorial ∣ X)
    (f : ZMod X → ℝ) : wsize (wheelRaw m X) f ≤
      wsize (wheelRaw m X*(terrain 0 X 1 1)^2) f :=
  expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (unit_dom hw x) (sq_nonneg _)


end
end Linnik2.Cubes.Full.Half

end

/- ShorePoint -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma mixed_cost {p w z u v f g u₀ v₀ : ℝ} (hp : 0 ≤ p) (hm : p ≤ D)
    (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) (hul : u ≤ u₀) (hvl : v ≤ v₀)
    (hr : u ≤ 5*w) (hf : |f| ≤ A) (hg : |g| ≤ B) :
    p*(f*g)^2 ≤ 2*B^2*(p*(u-f)^2) + 50*(p*z^2*(v-g)^2) +
      2*(A*B)*D*(5*B* |w-z| + u₀*v₀) := by
  have hB := (abs_nonneg _).trans hg
  have hA := (abs_nonneg _).trans hf
  have ht : 0 ≤ 5*B* |w-z| + u*v := by positivity
  have ht' : 5*B* |w-z| + u*v ≤ 5*B* |w-z| + u₀*v₀ := add_le_add le_rfl (mul_le_mul hul hvl hv (hu.trans hul))
  have hh := cross_step hf hg ht (clip_step hz hu hv hr hg)
  rw [mul_pow B,sq_abs,sub_sq_comm f u,mul_pow (5*z),sq_abs,sub_sq_comm g v] at hh
  have hD := hp.trans hm
  have he := mul_le_mul_of_nonneg_left (mul_le_mul hm ht' ht hD) (show 0 ≤ 2*(A*B) by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh hp,he]


end
end Linnik2.Cubes.Full.Half

end

/- ShoreMean -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {u v u₀ v₀ w : ZMod X → ℝ}

lemma mixed_mean [NeZero X] (m : ℕ)
    (hz : ∀ x, 0 ≤ z x) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hul : ∀ x, u x ≤ u₀ x) (hvl : ∀ x, v x ≤ v₀ x)
    (hr : ∀ x, u x ≤ 5*w x) (hf : f ∈ Cube (ZMod X) A) (hg : g ∈ Cube (ZMod X) B) :
    wsize (wheelRaw m X) (f*g) ≤
      2*B^2*wsize (wheelRaw m X) (u-f) + 50*wsize (wheelRaw m X*z^2) (v-g) +
      2*(A*B)*residueMass m.factorial*(5*B*Model.mass (w-z) + pair u₀ v₀) := by
  simp only [wsize,Model.mass,Model.pair,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,
    mul_expect,←expect_add_distrib]
  exact expect_le_expect fun x _ => mixed_cost (raw_nn m X x)
    ((le_abs_self _).trans (cube.mp (raw_cap _ _) _)) (hz x) (hu x) (hv x)
    (hul x) (hvl x) (hr x) (cube.mp hf _) (cube.mp hg _)

lemma wsize_turn [NeZero X] (c : ZMod X) (w u v : ZMod X → ℝ) :
    wsize w (turn c u - turn c v) = wsize (returnTo w c) (u-v) := by
  refine Fintype.expect_equiv (Equiv.subLeft c) _ _ fun x => ?_
  simp only [Equiv.subLeft_apply,returnTo,turn,sub_sub_cancel,Pi.sub_apply]


end
end Linnik2.Cubes.Full.Half

end

/- ShoreSupport -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {α : Origin} {a : ℕ}

def BoundedAt (𝒱 : Ultrafilter Sample) (F : FieldAt) (A : ℝ) :=
  ∀ᶠ x in 𝒱, F x ∈ Cube x.Space A

lemma StableBound.bounded (hf : StableBound 𝒱 k F) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∃ A : ℝ, 0 < A ∧ BoundedAt 𝒱 F A := by
  obtain ⟨r,D,hD,h⟩ := hf.exists
  obtain ⟨m,hm⟩ := h.exists
  refine ⟨1+D,by positivity,?_⟩
  filter_upwards [hm _ zero_lt_one,(o.span (Nat.factorial_pos r)).filter_mono hv] with x hx h₀
  let : NeZero (span r.factorial x.modulus) := ⟨h₀.ne'⟩
  obtain ⟨f,hf',hu⟩ := hx
  simpa only [sub_add_cancel] using cube_add hu hf'.cap

def WheelClose (𝒱 : Ultrafilter Sample) (F U : FieldAt) (δ : ℝ) :=
  ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, wsize (wheelRaw m x.modulus) (U x-F x) ≤ δ

def CloseWeighted (𝒱 : Ultrafilter Sample) (F U : FieldAt) (d h : ℕ) (δ : ℝ) :=
  ∀ᶠ m : ℕ in atTop, ∀ i : ℕ, ∀ᶠ x in 𝒱, wsize (wPair m i d h x) (U x-F x) ≤ δ

lemma CloseWeighted.plain (hf : CloseWeighted 𝒱 F U 1 1 δ)
    (hv : (𝒱 : Filter Sample) ≤ o.models) : WheelClose 𝒱 F U δ := by
  filter_upwards [hf] with m hm
  filter_upwards [hm 0,(o.tends.eventually_ge_atTop m).filter_mono hv,
    (o.span zero_lt_one).filter_mono hv] with x hx hs h₀
  let : NeZero (span 1 x.modulus) := ⟨h₀.ne'⟩
  exact (unit_size ((wheel_chain hs).trans (dvd_mul_right _ x.period)) _).trans hx


end
end Linnik2.Cubes.Full.Half

end

/- ShoreApprox -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {o₀ : Run s (k+1) neutral η} {α : Origin} {a c : ℕ}

theorem Profile.near_unturned (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (he : 0 < ε) :
    ∃ F, StableBound 𝒱 (k+1) F ∧ WheelClose 𝒱 F (leveled d h U) ε := by
  obtain ⟨W,hW,hq⟩ := hU.fixed_train hd hh zero_lt_one zero_lt_one hv he
  obtain ⟨q,hr⟩ := hq.exists
  refine ⟨_,hW.fixed_stable hv hd q h,CloseWeighted.plain ?_ hv⟩
  exact (eventually_ge_atTop q).mono hr

theorem Profile.near_turn (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (ha : 0 < a) (hc : 0 < c) (α : Origin)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (he : 0 < ε) :
    ∃ F, StableBound 𝒱 (k+1) F ∧
      CloseWeighted 𝒱 F (opposite α (leveled d h U)) a c ε := by
  obtain ⟨W,hW,hq⟩ := hU.fixed_return hd hh ha hc hv he
  obtain ⟨q,hr⟩ := hq.exists
  refine ⟨opposite α (fixedTrace q d h W),(hW.fixed_stable hv hd q h).reflect α,?_⟩
  filter_upwards [eventually_ge_atTop q] with m hm
  intro i
  filter_upwards [hr m hm i] with x hx
  rw [opposite,opposite,wsize_turn]
  exact hx _


end
end Linnik2.Cubes.Full.Half

end

/- ShorePair -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {o₀ : Run s (k+1) neutral η} {α : Origin} {a c : ℕ}

lemma Profile.leveled_nonneg (hU : Profile o₀ d h U) (x : Sample) (z : x.Space) :
    0 ≤ leveled d h U x z :=
  le_min (hU.pos x z) (mul_nonneg (by norm_num) (terrain_nn ..))

lemma level_five (U : FieldAt) (d h : ℕ) (x : Sample) (z : x.Space) :
    leveled d h U x z ≤ 5*ground d h x z :=
  (min_le_right ..).trans (mul_le_mul_of_nonneg_right (by norm_num) (terrain_nn ..))

lemma pair_parameters (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2*(A*B)*D*(5*B*δ + δ) ≤ ε := by
  refine ⟨ε/(2*(A*B)*D*(5*B+1)),by positivity,?_⟩
  rw [←add_one_mul,←mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem Profile.mixed_fixed (hU : Profile o₀ d h U) (hV : Profile o₀ a c V)
    (hd : 0 < d) (hh : 0 < h)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hf : Fades o₀ (overlap U (opposite α V)))
    (hF : WheelClose 𝒱 F (leveled d h U) δ)
    (hG : CloseWeighted 𝒱 G (opposite α (leveled a c V)) d h L)
    (hA : 0 < A) (hB : 0 < B) (hb : BoundedAt 𝒱 F A) (hc : BoundedAt 𝒱 G B) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      wsize (wheelRaw m x.modulus) (F x*G x) ≤ 2*B^2*δ + 50*L + ε := by
  filter_upwards [hF,hG] with m hm hn
  have hD := zero_lt_one.trans_le (residue_ge m.factorial)
  obtain ⟨r,hr,h₀⟩ := pair_parameters hA hB hD he
  obtain ⟨i,hi⟩ := (o₀.ground_approx hd hh hr).exists
  filter_upwards [hm,hn i,hb,hc,hi.filter_mono hv,(hf r hr).filter_mono hv] with
    x hx hx' hu hg hw hz
  have H := mixed_mean (u:=leveled d h U x) (v:=opposite α (leveled a c V) x)
    (u₀:=U x) (v₀:=opposite α V x) m (terrain_nn i x.modulus d h)
    (hU.leveled_nonneg x) (fun z => hV.leveled_nonneg x (α x-z))
    (fun _ => min_le_left ..) (fun _ => min_le_left ..) (level_five U d h x) hu hg
  refine H.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hx' (by norm_num))) (le_trans ?_ h₀))
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
    ((le_abs_self _).trans hz)) (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- ShoreFree -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma terrain_unit_all [NeZero X] [NeZero (span d X)] (hw : wheel (0:ℕ).factorial ∣ X) (x : ZMod X) :
    terrain 0 X d h x = wheelRaw 0 X x := by
  have he (i : Fin (span d X)) :
      wheelRaw 0 X (x + -(ray X d h i)) = wheelRaw 0 X x := by
    have h₂ : wheel (0:ℕ).factorial = 2 := by decide
    have hd : 2 ∣ h*2^(d*i.val+1) :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    obtain ⟨t,ht⟩ := hd
    have H : -(ray X d h i) = (wheel (0:ℕ).factorial:ZMod X)*(-t:ZMod X) := by
      rw [ray,ht,h₂,Nat.cast_mul,mul_neg]
    rw [H,raw_inv hw _ _]
  simp only [terrain,shift_at,Pi.neg_apply,he,expect_const univ_nonempty]

lemma unit_dom_all [NeZero X] [NeZero (span d X)] (hw : wheel m.factorial ∣ X)
    (x : ZMod X) :
    wheelRaw m X x ≤ wheelRaw m X x * terrain 0 X d h x ^ 2 := by
  have hd := wheel_chain (Nat.zero_le m)
  rw [terrain_unit_all (hd.trans hw)]
  by_cases h : (wheel m.factorial).Coprime x.val
  · have he : 1 ≤ wheelRaw 0 X x := by
      rw [wheelRaw,scale,ite_eq_left (h.of_dvd_left hd)]
      exact residue_ge _
    exact le_mul_of_one_le_right (raw_nn ..) (one_le_pow₀ he)
  simp only [wheelRaw,scale,h,↓reduceIte,zero_mul,le_refl]

lemma unit_size_all [NeZero X] [NeZero (span d X)] (hw : wheel m.factorial ∣ X)
    (f : ZMod X → ℝ) : wsize (wheelRaw m X) f ≤
      wsize (wheelRaw m X*(terrain 0 X d h)^2) f :=
  expect_le_expect fun x _ => mul_le_mul_of_nonneg_right (unit_dom_all (h:=h) hw x) (sq_nonneg _)


lemma CloseWeighted.unweight (hf : CloseWeighted 𝒱 F U d h δ) (hd : 0 < d)
    (hv : (𝒱 : Filter Sample) ≤ o.models) : WheelClose 𝒱 F U δ := by
  filter_upwards [hf] with m hm
  filter_upwards [hm 0,(o.tends.eventually_ge_atTop m).filter_mono hv,
    (o.span hd).filter_mono hv] with x hx hs h₀
  let : NeZero (span d x.modulus) := ⟨h₀.ne'⟩
  exact (unit_size_all (h:=h) ((wheel_chain hs).trans (dvd_mul_right _ x.period)) _).trans hx


end
end Linnik2.Cubes.Full.Half

end

/- ShoreRules -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

structure PrimeControl (𝒱 : Ultrafilter Sample) (k : ℕ) (C : ℝ) : Prop where
  single : ∀ {F}, StableBound 𝒱 k F → PrimeSquareBound 𝒱 C F
  product : ∀ {F G}, StableBound 𝒱 k F → StableBound 𝒱 k G → PrimeSquareBound 𝒱 C (F*G)

theorem prime_control_exists (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k)
    (hk' : 2*exponent (Vertex (Bool × (Bool × Unit))) < k) :
    ∃ C : ℝ, 0 < C ∧ PrimeControl 𝒱 k C := by
  obtain ⟨p⟩ := choose_setting
  obtain ⟨j,⟨hj,h⟩,_,h'⟩ := ((p.arbitrary (Bool × Unit)).and
    (p.arbitrary (Bool × (Bool × Unit)))).exists
  have hc := Setting.fee_pos j
  refine ⟨4.001*Setting.fee j,by positivity,?_,?_⟩
  · intro F hF
    exact SmoothSum.pays (show SmoothSum 𝒱 Unit k F from hF) hv hj h hk
  intro F G hF hG
  exact (hF.product hG hv).pays hv hj h' hk'


lemma StableBound.sub (hF : StableBound 𝒱 k F) (hG : StableBound 𝒱 k G) :
    StableBound 𝒱 k (F-G) := by
  have h : ∀ᶠ x in 𝒱, (-1:FieldAt) x ∈ Cube x.Space 1 ∧
      Invariant (wheel (0:ℕ).factorial) ((-1:FieldAt) x) :=
    Eventually.of_forall fun _ => ⟨cube.mpr fun _ => by simp,fun _ _ => rfl⟩
  simpa only [neg_one_mul,sub_eq_add_neg] using hF.add (hG.cover zero_lt_one h)

lemma PrimeSquareBound.apply (hc : PrimeSquareBound 𝒱 C F) (hC : 0 < C)
    (h : ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, wsize (wheelRaw m x.modulus) (F x) ≤ A)
    (he : 0 < ε) :
    ∀ᶠ x in 𝒱, wsize (P x.modulus) (F x) ≤ C*A+ε := by
  obtain ⟨m,hm,hm'⟩ := ((hc ε he).and h).exists
  filter_upwards [hm,hm'] with x hx hx'
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left hx' hC.le) le_rfl)


end
end Linnik2.Cubes.Full.Half

end

/- ShoreMutual -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma WheelClose.mono (h : WheelClose 𝒱 F U A) (hA : A ≤ B) : WheelClose 𝒱 F U B :=
  Eventually.mono h fun _ hm => hm.mono fun _ hx => hx.trans hA

def Mutual (𝒱 : Ultrafilter Sample) (k : ℕ) (U V : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∃ F G : FieldAt, StableBound 𝒱 k F ∧ StableBound 𝒱 k G ∧
    WheelClose 𝒱 F U ε ∧ WheelClose 𝒱 G V ε ∧
    ∀ᶠ x in 𝒱, wsize (P x.modulus) (F x*G x) ≤ ε

lemma mutual_cost (hC : 0 < C) (he : 0 < ε) :
    ∃ L, 0 < L ∧ L ≤ ε ∧
      ∀ B : ℝ, 0 < B → ∃ δ, 0 < δ ∧ δ ≤ ε ∧ C*(2*B^2*δ + 50*L + L)+L ≤ ε := by
  let L := ε/(52*C+1)
  have hL : 0 < L := by unfold L;positivity
  have hl : L ≤ ε := div_le_self he.le (le_add_of_nonneg_left (by positivity))
  refine ⟨L,hL,hl,fun B hB => ?_⟩
  let δ := min ε (L/(2*B^2))
  have hδ : 0 < δ := by unfold δ;positivity
  refine ⟨δ,hδ,min_le_left ..,?_⟩
  have hb : 2*B^2*δ ≤ L := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  have h₀ : L*(52*C+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [h₀,mul_le_mul_of_nonneg_left hb hC.le]

variable {o₀ : Run s (k+1) neutral η} {α : Origin} {a c : ℕ}

theorem Profile.mutual_prime (hU : Profile o₀ d h U) (hV : Profile o₀ a c V)
    (hd : 0 < d) (hh : 0 < h) (ha : 0 < a) (hc : 0 < c)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hf : Fades o₀ (overlap U (opposite α V)))
    (hC : 0 < C) (hp : PrimeControl 𝒱 (k+1) C) :
    Mutual 𝒱 (k+1) (leveled d h U) (opposite α (leveled a c V)) := by
  intro ε he
  obtain ⟨L,hL,hl,hm⟩ := mutual_cost hC he
  obtain ⟨G,hG,hG'⟩ := hV.near_turn ha hc hd hh α hv hL
  obtain ⟨B,hB,hb⟩ := hG.bounded hv
  obtain ⟨δ,hδ,ht,h₀⟩ := hm B hB
  obtain ⟨F,hF,hF'⟩ := hU.near_unturned hd hh hv hδ
  obtain ⟨A,hA,hA'⟩ := hF.bounded hv
  refine ⟨F,G,hF,hG,hF'.mono ht,(hG'.unweight hd hv).mono hl,?_⟩
  have hw := hU.mixed_fixed hV hd hh hv hf hF' hG' hA hB hA' hb hL
  exact ((hp.product hF hG).apply hC hw hL).mono fun _ hx => hx.trans h₀


end
end Linnik2.Cubes.Full.Half

end

/- WashGap -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma wsize_reverse [NeZero X] (w f g : ZMod X → ℝ) : wsize w (f-g) = wsize w (g-f) := by
  exact expect_congr rfl fun x _ => by simp only [Pi.sub_apply,sub_sq_comm (f x) (g x)]

theorem PrimeControl.gap (hp : PrimeControl 𝒱 k C) (hC : 0 < C) (he : 0 < ε)
    (hf : StableBound 𝒱 k F) (hg : StableBound 𝒱 k G)
    (h₁ : WheelClose 𝒱 F U A) (h₂ : WheelClose 𝒱 G U B) :
    ∀ᶠ x in 𝒱, wsize (P x.modulus) (F x-G x) ≤ C*(2*A+2*B)+ε := by
  refine (hp.single (hf.sub hg)).apply hC ?_ he
  filter_upwards [h₁,h₂] with m hm hn
  filter_upwards [hm,hn] with x hx hy
  rw [wsize_reverse] at hx
  exact (dock_add (raw_nn m _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx zero_le_two) (mul_le_mul_of_nonneg_left hy zero_le_two))

lemma minimum_pair (x y a b : ℝ) :
    min (x^2) (y^2) ≤ 2*(x-a)^2 + 2*(y-b)^2 + 2*(|a| * |b|) := by
  rcases le_total |a| |b| with h|h
  · have ht := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    rw [←sq,sq_abs] at ht
    exact (min_le_left ..).trans (by linarith only [ht,sq_nonneg (x-2*a),sq_nonneg (y-b)])
  have ht := mul_le_mul_of_nonneg_right h (abs_nonneg b)
  rw [←sq,sq_abs] at ht
  exact (min_le_right ..).trans (by linarith only [ht,sq_nonneg (y-2*b),sq_nonneg (x-a)])


end
end Linnik2.Cubes.Full.Half

end

/- WashMinimum -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

def lower [NeZero X] (p f g : ZMod X → ℝ) :=
  𝔼 x, p x * min (f x^2) (g x^2)

lemma lower_bound [NeZero X] (p f g u v : ZMod X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    lower p f g ≤ 2*wsize p (f-u) + 2*wsize p (g-v) + 2*(𝔼 x, p x * |u x| * |v x|) := by
  simp only [lower,wsize,mul_expect,←expect_add_distrib,Pi.sub_apply]
  exact expect_le_expect fun x _ => by
    linarith only [mul_le_mul_of_nonneg_left (minimum_pair (f x) (g x) (u x) (v x)) (hp x)]

lemma Run.prime_two (o : Run s (t+1) neutral η)
    (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∀ᶠ x : Sample in 𝒱, (𝔼 i, P x.modulus i) ≤ 2 := by
  filter_upwards [(o.space_tends.eventually (PNT zero_lt_one)).filter_mono hv] with x hx
  have hx : |(𝔼 i, P x.modulus i) - 1| ≤ 1 := @hx (inferInstanceAs (NeZero x.modulus))
  linarith only [(abs_le.mp hx).2]

theorem Mutual.lower_prime (h : Mutual 𝒱 k U V)
    (hp : PrimeControl 𝒱 k C) (hC : 0 < C) (he : 0 < ε)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hf : StableBound 𝒱 k F) (hg : StableBound 𝒱 k G)
    (h₁ : WheelClose 𝒱 F U A) (h₂ : WheelClose 𝒱 G V B) :
    ∀ᶠ x in 𝒱, lower (P x.modulus) (F x) (G x) ≤ 4*C*(A+B)+ε := by
  let r := min ((ε/8/2)^2) (ε/2/(8*C+4))
  have hr : 0 < r := by unfold r;positivity
  have hr' : r*(8*C+4) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨u,v,hu,hw,hu',hw',h'⟩ := h r hr
  filter_upwards [hp.gap hC hr hf hu h₁ hu',hp.gap hC hr hg hw h₂ hw',
    h',o.prime_two hv] with x hx hy hz hm
  have hb := ink_abs (show 0 < ε/8 by positivity) hm
    (f := u x) (g := v x) (hz.trans (min_le_left ..))
  exact (lower_bound (P x.modulus) (F x) (G x) (u x) (v x) (fun i => (P_range i).1)).trans (by
    linarith only [hx,hy,hb,hr',he])


end
end Linnik2.Cubes.Full.Half

end

/- WashSlice -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable [NeZero X] {p₀ : ZMod X → ℝ}

def restrSq (p : ZMod X → ℝ) (A : Set (ZMod X)) (f : ZMod X → ℝ) :=
  𝔼 x, p x * Ink.mask A x * f x ^ 2

lemma restr_perturb (hp : ∀ x, 0 ≤ p₀ x) (A : Set (ZMod X)) (f g : ZMod X → ℝ) :
    restrSq p₀ A f ≤ 2*wsize p₀ (f-g) + 2*restrSq p₀ A g := by
  simp only [restrSq,wsize,mul_expect,←expect_add_distrib,Pi.sub_apply]
  refine expect_le_expect fun x _ => ?_
  by_cases h : x ∈ A
  · simp only [Ink.mask,h,ite_true,mul_one]
    linarith only [mul_nonneg (hp x) (sq_nonneg (f x-2*g x))]
  simp only [Ink.mask,h,ite_false,mul_zero,zero_mul,add_zero]
  exact mul_nonneg zero_le_two (mul_nonneg (hp x) (sq_nonneg _))

lemma restr_control (hp : ∀ x, 0 ≤ p₀ x)
    {A : Set (ZMod X)} {g : J → ZMod X → ℝ}
    (h : ∀ x ∈ A, ∃ j, f x ^2 ≤ g j x ^2)
    (hh : ∀ j, lower p₀ f (g j) ≤ δ) :
    restrSq p₀ A f ≤ Fintype.card J * δ := by
  calc
    _ ≤ ∑ j : J, lower p₀ f (g j) := by
      unfold restrSq lower
      rw [←expect_sum_comm]
      refine expect_le_expect fun x _ => ?_
      have hn : ∀ j ∈ (univ : Finset J),
          0 ≤ p₀ x * min (f x^2) (g j x^2) :=
        fun j _ => mul_nonneg (hp x) (le_min (sq_nonneg _) (sq_nonneg _))
      by_cases hx : x ∈ A
      · obtain ⟨j,hj⟩ := h x hx
        apply le_trans _ (single_le_sum hn (mem_univ j))
        simp [Ink.mask,hx,min_eq_left hj]
      simp only [Ink.mask,hx,ite_false,mul_zero,zero_mul]
      exact sum_nonneg hn
    _ ≤ ∑ _j : J, δ := sum_le_sum fun j _ => hh j
    _ = _ := by simp

theorem restr_partition (hp : ∀ x, 0 ≤ p₀ x)
    {F : I → ZMod X → ℝ} {G : J → ZMod X → ℝ}
    (h : ∀ i j, lower p₀ (F i) (G j) ≤ δ) :
    ∃ A : Set (ZMod X), (∀ i, restrSq p₀ A (F i) ≤ Fintype.card J * δ) ∧
      ∀ j, restrSq p₀ Aᶜ (G j) ≤ Fintype.card I * δ := by
  let A := {x | ∀ i, ∃ j, F i x ^2 ≤ G j x ^2}
  refine ⟨A,fun i => restr_control hp (fun x hx => hx i) (h i),fun j =>
    restr_control hp (g:=F) ?_ ?_⟩
  · intro x hx
    change ¬∀ i, ∃ j, F i x ^2 ≤ G j x ^2 at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,(hi j).le⟩
  intro i
  simpa only [lower,min_comm (F i _ ^2) (G j _ ^2)] using h i j


end
end Linnik2.Cubes.Full.Half

end

/- WashFamily -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {𝒰 : I → FieldAt} {𝒲 : J → FieldAt}

theorem mutual_family (hm : ∀ i j, Mutual 𝒱 k (𝒰 i) (𝒲 j))
    (hp : PrimeControl 𝒱 k C) (hC : 0 < C) (he : 0 < ε)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    {f : I → FieldAt} {g : J → FieldAt}
    (hf : ∀ i, StableBound 𝒱 k (f i)) (hg : ∀ j, StableBound 𝒱 k (g j))
    (h₁ : ∀ i, WheelClose 𝒱 (f i) (𝒰 i) δ) (h₂ : ∀ j, WheelClose 𝒱 (g j) (𝒲 j) δ) :
    ∀ᶠ x : Sample in 𝒱, ∃ A : Set x.Space,
      (∀ i, restrSq (P x.modulus) A (f i x) ≤ Fintype.card J * (4*C*(δ+δ)+ε)) ∧
      ∀ j, restrSq (P x.modulus) Aᶜ (g j x) ≤ Fintype.card I * (4*C*(δ+δ)+ε) := by
  have hr : ∀ᶠ x : Sample in 𝒱, ∀ i j,
      lower (P x.modulus) (f i x) (g j x) ≤ 4*C*(δ+δ)+ε :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hm i j).lower_prime hp hC he hv (hf i) (hg j) (h₁ i) (h₂ j)
  exact hr.mono fun x hx => restr_partition (F := fun i => f i x)
    (G := fun j => g j x) (fun i => (P_range i).1) hx

lemma partition_cost (I J : Type) [Fintype I] [Fintype J]
    (hC : 0 < C) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ 4*C*δ + 2*δ + 2*(Fintype.card I * (4*C*(δ+δ)+δ)) ≤ ε ∧
        4*C*δ + 2*δ + 2*(Fintype.card J * (4*C*(δ+δ)+δ)) ≤ ε := by
  let L : ℝ := 4*C+2+2*((Fintype.card I:ℝ)+Fintype.card J)*(8*C+1)
  have hL : 0 < L := by unfold L; positivity
  let δ := ε / L
  have hδ : 0 < δ := div_pos he hL
  have hall : δ * L = ε := div_mul_cancel₀ _ hL.ne'
  unfold L at hall
  refine ⟨δ,hδ,?_,?_⟩
  · linarith only [hall,show 0 ≤ δ * Fintype.card J * (8*C+1) by positivity]
  linarith only [hall,show 0 ≤ δ * Fintype.card I * (8*C+1) by positivity]


end
end Linnik2.Cubes.Full.Half

end

/- WashFinal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {𝒰 : I → FieldAt} {𝒲 : J → FieldAt}

lemma restr_cutoff [NeZero X] {w : ZMod X → ℝ}
    (hw : ∀ i, 0 ≤ w i) {T : Set (ZMod X)}
    (h : wsize w (f-g) ≤ C*(2*A+2*δ)+δ)
    (h' : restrSq w T g ≤ B) (h₀ : 4*C*δ+2*δ+2*B ≤ ε) :
    restrSq w T f ≤ 4*C*A+ε :=
  (restr_perturb hw T f g).trans (by linarith only [h,h',h₀])

/-- Simultaneous separation. The error coefficients are independent of both
family sizes, including for repeated entries and arbitrary stable representatives. -/
theorem mutual_partition [Nonempty I] [Nonempty J]
    (hm : ∀ i j, Mutual 𝒱 k (𝒰 i) (𝒲 j))
    (hp : PrimeControl 𝒱 k C) (hC : 0 < C) (he : 0 < ε)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    {f : I → FieldAt} {g : J → FieldAt} {a : I → ℝ} {b : J → ℝ}
    (hf : ∀ i, StableBound 𝒱 k (f i)) (hg : ∀ j, StableBound 𝒱 k (g j))
    (h₁ : ∀ i, WheelClose 𝒱 (f i) (𝒰 i) (a i)) (h₂ : ∀ j, WheelClose 𝒱 (g j) (𝒲 j) (b j)) :
    ∀ᶠ x : Sample in 𝒱, ∃ A : Set x.Space,
      (∀ i, restrSq (P x.modulus) A (f i x) ≤ 4*C*a i+ε) ∧
      ∀ j, restrSq (P x.modulus) Aᶜ (g j x) ≤ 4*C*b j+ε := by
  obtain ⟨δ,hδ,ht,ht'⟩ := partition_cost I J hC he
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  have ha (i) : ∃ F, StableBound 𝒱 k F ∧ WheelClose 𝒱 F (𝒰 i) δ := by
    obtain ⟨F,_,hf',_,hx,-⟩ := hm i j δ hδ
    exact ⟨F,hf',hx⟩
  have hb (j) : ∃ G, StableBound 𝒱 k G ∧ WheelClose 𝒱 G (𝒲 j) δ := by
    obtain ⟨_,G,_,hg',_,hy,-⟩ := hm i j δ hδ
    exact ⟨G,hg',hy⟩
  choose u hu h₃ using ha
  choose v hw h₄ using hb
  filter_upwards [mutual_family hm hp hC hδ hv hu hw h₃ h₄,
    eventually_all.mpr (fun i => hp.gap hC hδ (hf i) (hu i) (h₁ i) (h₃ i)),
    eventually_all.mpr (fun j => hp.gap hC hδ (hg j) (hw j) (h₂ j) (h₄ j))]
    with x hx hF hG
  obtain ⟨A,hA,hB⟩ := hx
  exact ⟨A,fun i => restr_cutoff (fun l => (P_range l).1) (hF i) (hA i) ht',
    fun j => restr_cutoff (fun l => (P_range l).1) (hG j) (hB j) ht⟩


end
end Linnik2.Cubes.Full.Half

end

/- LandDecay -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}

open AP
variable {o : Run s (k+1) neutral η}

lemma no_triple (hp : poor o.U) (hd : 0 < d) (hu : 0 < u) (v b : ℕ) :
    Fades o (triple d (2^v) aim (rawPrime d (2^u) neutral) (rawPrime d (2^b) neutral)) := by
  intro ε he
  let K := 2^(8*(u+v+b+2)+8)
  have hB := site_large (fun n X => 65536 + K + 2*pad n ≤ X) (fun _ => eventually_ge_atTop _)
  have hE := site_large (fun n X => edge (pad n) X ≤ ε/2)
    (fun _ => edge_small _ (by positivity))
  have hL : ∀ᶠ x in o.U, loss (target x) < ε/2 / (4000000*(d:ℝ))^3 :=
    Tendsto.eventually_lt_const (by positivity) hp
  filter_upwards [o.lift hB,o.lift hE,on_run o hL,o.span hd] with x hb ha hl hs
  obtain ⟨hx,hy,_⟩ := target_bounds x.site
  have hk' : 0 ≤ K := Nat.zero_le K
  have hh : 65536 ≤ target x.site := by omega
  have hk : K ≤ target x.site := by omega
  have hr : circumference x.site ≤ 2*target x.site := by omega
  rw [raw_play,abs_of_nonneg (play_nn ..)]
  refine (play_bound (v:=v) (b:=b) hd hu hh hk hx hr hy hs).trans ?_
  exact (add_le_add ((lt_div_iff₀ (by positivity)).mp hl).le ha).trans_eq (add_halves ε)


end
end Linnik2.Landing

end

/- LandReduction -/
section
namespace Linnik2.Landing
open Skew.Band.Mean Finset Real Filter Model Cubes Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology
noncomputable section

variable {d b h j t i a u v m n N H X W D K s k z : ℕ} {A c ε δ η : ℝ}


variable {o : Run s (k+1) neutral η}
abbrev Screen := ℕ → ℕ → FieldAt

structure Missing (o : Run s (k+1) neutral η) (Y : Screen) : Prop where
  forms : ∀ d, 0 < d → d ≤ s → ∀ h, 0 < h → Profile o d h (Y d h)
  triples : ∀ d, 0 < d → d ≤ s → ∀ u, 0 < u → ∀ v b : ℕ,
    Fades o (triple d (2^v) aim (Y d (2^u)) (Y d (2^b)))
  pairs : ∀ d, 0 < d → d ≤ s → ∀ u, 0 < u → ∀ v b : ℕ,
    Fades o (overlap (Y d (2^u+2^v)) (opposite aim (Y d (2^b))))

theorem missing (hp : poor o.U) : ∃ Y, Missing o Y := by
  classical
  have hh (d h : ℕ) : ∃ Y, 0 < d → d ≤ s → 0 < h → Profile o d h Y := by
    by_cases hd : 0 < d ∧ d ≤ s ∧ 0 < h
    · obtain ⟨Y,hY⟩ := o.profile hd.1 hd.2.2 hd.2.1
      exact ⟨Y,fun _ _ _ => hY⟩
    exact ⟨fun _ => 0,fun ha hb hc => False.elim (hd ⟨ha,hb,hc⟩)⟩
  choose Y hY using hh
  refine ⟨Y,fun d hd hs h hx => hY d h hd hs hx,?_,?_⟩
  · intro d hd hs u hu v b
    exact (hY d _ hd hs (by positivity : 0 < 2^u)).endpoints
      (hY d _ hd hs (by positivity : 0 < 2^b)) hd (by positivity) (by positivity)
      (by positivity) (no_triple hp hd hu v b)
  · intro d hd hs u hu v b
    exact (hY d _ hd hs (by positivity : 0 < 2^u)).triple_double
      (hY d _ hd hs (by positivity : 0 < 2^b))
      (hY d _ hd hs (by positivity : 0 < 2^u+2^v)) hd (by positivity) (by positivity)
      (by positivity) (no_triple hp hd hu v b)

theorem reduce_three (s k : ℕ) (hk : 16384 < k+1) (he : 0 < η) (ht : η ≤ 0.7)
    (hc : ∀ o : Run s (k+1) neutral η, ∀ Y, ¬Missing o Y) :
    Frozen.LinnikThreeCarryShortPrimeFirstMoment := by
  change Rich d₃
  by_contra hn
  obtain ⟨U,hU,hp⟩ := choose_poor hn
  let o : Run s (k+1) neutral η := ⟨U,hU,one_dvd _,hk,he,ht⟩
  obtain ⟨Y,hY⟩ := missing (o:=o) hp
  exact hc o Y hY


end
end Linnik2.Landing

end

/- WashMiss -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {o₀ : Run s (k+1) neutral η} {Z : Screen}

abbrev fromSingle (Z : Screen) (d b : ℕ) := leveled d (2^b) (Z d (2^b))

abbrev fromPair (Z : Screen) (d u v : ℕ) :=
  opposite aim (leveled d (2^(u+1)+2^v) (Z d (2^(u+1)+2^v)))

theorem miss_mutual (h : Missing o₀ Z) (hd : 0 < d) (hs : d ≤ s)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hC : 0 < C) (hp : PrimeControl 𝒱 (k+1) C) (b u v : ℕ) :
    Mutual 𝒱 (k+1) (fromSingle Z d b) (fromPair Z d u v) := by
  have h₁ := h.forms d hd hs (2^b) (by positivity)
  have h₂ := h.forms d hd hs (2^(u+1)+2^v) (by positivity)
  apply h₁.mutual_prime h₂ hd (by positivity) hd (by positivity) hv _ hC hp
  intro ε he
  filter_upwards [h.pairs d hd hs _ (Nat.succ_pos u) v b ε he] with x hx
  exact (congrArg (fun t : ℝ => |t| ≤ ε)
    (turn_pair (aim x) (Z d (2^(u+1)+2^v) x) (Z d (2^b) x))).mp hx

theorem miss_single (h : Missing o₀ Z) (hd : 0 < d) (hs : d ≤ s)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hC : 0 < C) (hp : PrimeControl 𝒱 (k+1) C) (b u : ℕ) :
    Mutual 𝒱 (k+1) (fromSingle Z d b) (opposite aim (fromSingle Z d (u+2))) := by
  have ha : (2:ℕ)^(u+2) = 2^(u+1)+2^(u+1) := by rw [pow_succ,mul_two]
  unfold fromSingle
  rw [ha]
  exact miss_mutual h hd hs hv hC hp b u (u+1)


end
end Linnik2.Cubes.Full.Half

end

/- WashCount -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

abbrev Selection := ∀ x : Sample, Set x.Space

lemma simultaneous {T : Type} [Nonempty T] [Countable T]
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (Q : T → ∀ x : Sample, Set x.Space → Prop)
    (h : ∀ n : ℕ, ∀ g : Fin (n+1) → T,
      ∀ᶠ x : Sample in 𝒱, ∃ A, ∀ j, Q (g j) x A) :
    ∃ A : Selection, ∀ j, ∀ᶠ x : Sample in 𝒱, Q j x (A x) := by
  obtain ⟨p,hp⟩ := exists_surjective_nat T
  let R (x : Sample) (n : ℕ) := ∃ A, ∀ j : Fin (n+1), Q (p j.val) x A
  let top (x : Sample) := Nat.findGreatest (R x) x.modulus
  have ch (x : Sample) : ∃ A, R x (top x) → ∀ j : Fin (top x+1), Q (p j.val) x A := by
    by_cases hh : R x (top x)
    · obtain ⟨A,hA⟩ := hh
      exact ⟨A,fun _ => hA⟩
    exact ⟨∅,fun hx => (hh hx).elim⟩
  choose A hA using ch
  refine ⟨A,?_⟩
  intro i
  obtain ⟨n,rfl⟩ := hp i
  have hR : ∀ᶠ x : Sample in 𝒱, R x n := h n fun j => p j.val
  filter_upwards [hR,(o.space_tends.eventually (eventually_ge_atTop n)).filter_mono hv]
    with x hx hm
  have hh : n ≤ top x := Nat.le_findGreatest (P:=R x) hm hx
  exact hA x (Nat.findGreatest_spec hm hx) ⟨n,Nat.lt_succ_of_le hh⟩

def Separates (𝒱 : Ultrafilter Sample) (k : ℕ) (C : ℝ) (A : Selection) (U : FieldAt) :=
  ∀ {F : FieldAt} {B : ℝ}, StableBound 𝒱 k F → WheelClose 𝒱 F U B →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : Sample in 𝒱, restrSq (P x.modulus) (A x) (F x) ≤ 4*C*B+ε


end
end Linnik2.Cubes.Full.Half

end

/- WashAll -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {T : Type} [Nonempty T] [Countable T]
variable {𝒰 𝒲 : T → FieldAt}

theorem countable_partition (hm : ∀ i j, Mutual 𝒱 k (𝒰 i) (𝒲 j))
    (hp : PrimeControl 𝒱 k C) (hC : 0 < C)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    {f g : T → FieldAt} {a : T → ℝ} (ha : ∀ i, 0 < a i)
    (hf : ∀ i, StableBound 𝒱 k (f i)) (hg : ∀ j, StableBound 𝒱 k (g j))
    (h₁ : ∀ i, WheelClose 𝒱 (f i) (𝒰 i) (a i)) (h₂ : ∀ j, WheelClose 𝒱 (g j) (𝒲 j) (a j)) :
    ∃ A : Selection, ∀ i, ∀ᶠ x : Sample in 𝒱,
      restrSq (P x.modulus) (A x) (f i x) ≤ 4*C*a i+a i ∧
      restrSq (P x.modulus) (A x)ᶜ (g i x) ≤ 4*C*a i+a i := by
  apply simultaneous hv (fun i x A => restrSq (P x.modulus) A (f i x) ≤ 4*C*a i+a i ∧
    restrSq (P x.modulus) Aᶜ (g i x) ≤ 4*C*a i+a i)
  intro n l
  obtain ⟨r,_,hr⟩ := exists_min_image univ (fun i => a (l i)) univ_nonempty
  have hs := mutual_partition (𝒰 := 𝒰 ∘ l) (𝒲 := 𝒲 ∘ l)
    (f := f ∘ l) (g := g ∘ l) (a := a ∘ l) (b := a ∘ l)
    (fun i j => hm (l i) (l j)) hp hC (ha (l r)) hv
    (fun i => hf (l i)) (fun i => hg (l i)) (fun i => h₁ (l i)) (fun i => h₂ (l i))
  filter_upwards [hs] with x hx
  obtain ⟨A,hA,hB⟩ := hx
  exact ⟨A,fun i => ⟨(hA i).trans (add_le_add le_rfl (hr i (mem_univ _))),
    (hB i).trans (add_le_add le_rfl (hr i (mem_univ _)))⟩⟩

theorem separates_of_small (hp : PrimeControl 𝒱 k C) (hC : 0 < C) {A : Selection}
    (hs : ∀ δ : ℝ, 0 < δ → ∃ g, StableBound 𝒱 k g ∧ WheelClose 𝒱 g U δ ∧
      ∀ᶠ x : Sample in 𝒱, restrSq (P x.modulus) (A x) (g x) ≤ 4*C*δ+δ) :
    Separates 𝒱 k C A U := by
  intro F B hf h₁ ε he
  let δ := ε/(12*C+4)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨g,hg,h₂,hm⟩ := hs δ hδ
  have hb : δ*(12*C+4) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hm,hp.gap hC hδ hf hg h₁ h₂] with x hx hy
  exact restr_cutoff (fun i => (P_range i).1) hy hx (by linarith only [hb])


end
end Linnik2.Cubes.Full.Half

end

/- WashUniversal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {T : Type} [Nonempty T] [Countable T]
variable {𝒰 𝒲 : T → FieldAt}

theorem universal_partition (hm : ∀ i j, Mutual 𝒱 k (𝒰 i) (𝒲 j))
    (hp : PrimeControl 𝒱 k C) (hC : 0 < C) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∃ A : Selection, ∀ i, Separates 𝒱 k C A (𝒰 i) ∧ Separates 𝒱 k C (fun x => (A x)ᶜ) (𝒲 i) := by
  let a (i : T × ℕ) := 1/((i.2:ℝ)+1)
  have ha (i) : 0 < a i := by unfold a;positivity
  choose f g hf hg h₁ h₂ _ using fun i : T × ℕ => hm i.1 i.1 (a i) (ha i)
  obtain ⟨A,hA⟩ := countable_partition
    (𝒰 := fun i : T × ℕ => 𝒰 i.1) (𝒲 := fun i : T × ℕ => 𝒲 i.1)
    (fun i j => hm i.1 j.1) hp hC hv ha hf hg h₁ h₂
  have ha' (i : T) {δ : ℝ} (hδ : 0 < δ) :
      ∃ n, a (i,n) ≤ δ ∧ 4*C*a (i,n)+a (i,n) ≤ 4*C*δ+δ := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n,hn.le,add_le_add (mul_le_mul_of_nonneg_left hn.le (by positivity)) hn.le⟩
  refine ⟨A,fun i => ⟨separates_of_small hp hC ?_,separates_of_small hp hC ?_⟩⟩
  · intro δ hδ
    obtain ⟨n,hn,ht⟩ := ha' i hδ
    exact ⟨f (i,n),hf _,(h₁ (i,n)).mono hn,(hA (i,n)).mono fun _ hx => hx.1.trans ht⟩
  intro δ hδ
  obtain ⟨n,hn,ht⟩ := ha' i hδ
  exact ⟨g (i,n),hg _,(h₂ (i,n)).mono hn,(hA (i,n)).mono fun _ hx => hx.2.trans ht⟩


end
end Linnik2.Cubes.Full.Half

end

/- WashResult -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Pier
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s : ℕ} [NeZero N] {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}

variable {r h : ℕ} {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {o₀ : Run s (k+1) neutral η} {Z : Screen}

/-- Under a three-carry miss, one class of primes avoids all single shifts
and the complementary class avoids all reflected double shifts, in the
limiting sense specified by Separates. -/
structure PrimeSplit (𝒱 : Ultrafilter Sample) (k d : ℕ) (Z : Screen)
    (C : ℝ) (A : Selection) : Prop where
  positive : 0 < C
  control : PrimeControl 𝒱 k C
  single : ∀ b, Separates 𝒱 k C A (fromSingle Z d b)
  double : ∀ u v, Separates 𝒱 k C (fun x => (A x)ᶜ) (fromPair Z d u v)

theorem PrimeSplit.reflected {A : Selection} (h : PrimeSplit 𝒱 k d Z C A) (b : ℕ) :
    Separates 𝒱 k C (fun x => (A x)ᶜ) (opposite aim (fromSingle Z d (b+2))) := by
  have ha : (2:ℕ)^(b+2) = 2^(b+1)+2^(b+1) := by rw [pow_succ,mul_two]
  unfold fromSingle
  rw [ha]
  intro F B
  exact h.double b (b+1) (F:=F) (B:=B)

theorem miss_partition (h : Missing o₀ Z) (hd : 0 < d) (hs : d ≤ s)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hk' : 2*exponent (Vertex (Bool × (Bool × Unit))) < k+1) :
    ∃ C A, PrimeSplit 𝒱 (k+1) d Z C A := by
  obtain ⟨C,hC,hp⟩ := prime_control_exists hv hk hk'
  obtain ⟨A,hA⟩ := universal_partition
    (𝒰 := fun i : ℕ × ℕ => fromSingle Z d i.1)
    (𝒲 := fun i : ℕ × ℕ => fromPair Z d i.1 i.2)
    (fun i j => miss_mutual h hd hs hv hC hp i.1 j.1 j.2) hp hC hv
  exact ⟨C,A,hC,hp,fun b => (hA (b,0)).1,fun u v => (hA (u,v)).2⟩


end
end Linnik2.Cubes.Full.Half

end

/- PaintMask -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

/-- The subset fraction in a single residue class with its actual prime weights. -/
def share [NeZero X] (l : (ZMod w)ˣ) (A : Set (ZMod X)) :=
  (𝔼 x, color l x * P X x * Ink.mask A x) / (𝔼 x : ZMod X, color l x * P X x)

variable [NeZero X]

omit [NeZero w] in
lemma share_range (l : (ZMod w)ˣ) (A : Set (ZMod X))
    (hp : 0 < 𝔼 x : ZMod X, color l x * P X x) :
    0 ≤ share l A ∧ share l A ≤ 1 := by
  unfold share
  constructor
  · exact div_nonneg (expect_nonneg fun x _ => mul_nonneg
      (mul_nonneg (color_nn l x) (P_range x).1) (by unfold Ink.mask;split <;> norm_num)) hp.le
  apply (div_le_one hp).mpr
  refine expect_le_expect fun x _ => ?_
  exact mul_le_of_le_one_right (mul_nonneg (color_nn l x) (P_range x).1)
    (by unfold Ink.mask;split <;> norm_num)

omit [NeZero w] in
lemma share_center (l : (ZMod w)ˣ) (A : Set (ZMod X))
    (hp : 0 < 𝔼 x : ZMod X, color l x * P X x) :
    (𝔼 x, color l x * P X x * (Ink.mask A x-share l A)) = 0 := by
  simp only [mul_sub,expect_sub_distrib,←expect_mul]
  rw [share,mul_div_cancel₀ _ hp.ne',sub_self]

lemma mask_variance {Ω : Type*} (A : Set Ω) (x : Ω) (t : ℝ) :
    (Ink.mask A x-t)^2 = (1-2*t)*(Ink.mask A x-t)+t*(1-t) := by
  unfold Ink.mask
  split <;> ring

omit [NeZero w] in
lemma share_variance (l : (ZMod w)ˣ) (A : Set (ZMod X))
    (hp : 0 < 𝔼 x : ZMod X, color l x * P X x) :
    (𝔼 x, color l x * P X x * (Ink.mask A x-share l A)^2) =
      (𝔼 x : ZMod X, color l x * P X x) * (share l A*(1-share l A)) := by
  simp only [mask_variance,mul_add,expect_add_distrib,mul_left_comm _ (1-2*share l A),
    ←mul_expect,←expect_mul]
  rw [share_center l A hp,mul_zero,zero_add]


end
end Linnik2.Cubes.Full.Crown

end

/- PaintRisk -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

def risk (X : ℕ) [NeZero X] (l : (ZMod w)ˣ) :=
  (log X - 2*capital X)*(𝔼 x : ZMod X, color l x * P X x) + 𝔼 x : ZMod X, color l x * V X x ^ 2

theorem risk_bound (l : (ZMod w)ˣ) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], risk X l ≤ 0.52247 * log X := by
  filter_upwards [large,gain_at,colored_V l,cap_bounds,
    colored_PNT l (by norm_num : (0:ℝ)<0.000001)] with X H hg hV hC hp
  intro _
  have ht : |log X - 2*capital X| ≤ 21*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,H.log]
  have he := mul_le_mul ht hp (abs_nonneg _) (by linarith [H.log])
  rw [←abs_mul] at he
  unfold risk
  linarith only [(abs_le.mp he).2,hg,H.log,hV]

lemma risk_point (u v c L a b r s : ℝ) (hc : 0 ≤ c) (hu : u^2 ≤ L*u) (hv : v*u = r*u) :
    c * ((a+b*s)*u-a*v)^2 ≤
      a^2 * ((L-2*r)*(c*u) + c*v^2) +
      2*a*b*(L-r)*(c*u*s) + b^2*L*(c*u*s^2) := by
  have h := mul_le_mul_of_nonneg_left hu (mul_nonneg hc (sq_nonneg (a+b*s)))
  linear_combination h - 2*c*a*(a+b*s)*hv

def joint (α β : ℝ) (l : (ZMod w)ˣ) (A : Set (ZMod X)) [NeZero X] (x : ZMod X) :=
  (α + β*(Ink.mask A x-share l A))*P X x - α*V X x

omit [NeZero w] in
theorem joint_variance [NeZero X] (H : Large X) (l : (ZMod w)ˣ)
    (hp : 0 < 𝔼 x : ZMod X, color l x * P X x) (A : Set (ZMod X)) (α β : ℝ) :
    (𝔼 x, color l x * joint α β l A x ^2) ≤
      α^2 * risk X l + β^2*log X*((𝔼 x : ZMod X, color l x * P X x) *
        (share l A*(1-share l A))) := by
  have h := expect_le_expect (s := univ) (fun x _ =>
    risk_point _ _ _ _ α β _ (Ink.mask A x - share l A)
      (color_nn l x) (P_square x) (V_on_prime H x))
  simp only [expect_add_distrib,←mul_expect] at h
  rw [share_center l A hp,mul_zero,add_zero,share_variance l A hp] at h
  exact h


end
end Linnik2.Cubes.Full.Crown

end

/- PaintCap -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

def jointPrice (α β t : ℝ) := 4.181 * α^2 + 8.002 * β^2 * (t*(1-t))

lemma joint_budget (hL : 0 ≤ R) (hb : 0.12498*R ≤ b)
    (hU : C ≤ 0.52247*R) (hp : D ≤ 1.000001)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (α β : ℝ) :
    α^2*C + β^2*R*(D*(t*(1-t))) ≤ jointPrice α β t*b := by
  have hc : C ≤ 4.181*b := by linarith only [hU,hL,hb]
  have hd : R*D ≤ 8.002*b := by linarith only [mul_le_mul_of_nonneg_left hp hL,hL,hb]
  unfold jointPrice
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg α),
    mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg β) (mul_nonneg ht (sub_nonneg.mpr ht')))]

theorem joint_cost (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (A : Set (ZMod X)) (α β : ℝ),
    (𝔼 x, color l x * joint α β l A x ^2) ≤ jointPrice α β (share l A) * base B X := by
  filter_upwards [large,risk_bound l,base_lower hb,colored_PNT l
    (by norm_num : (0:ℝ) < 0.000001)] with X H hr ht hp
  intro _ A α β
  have hp' := abs_le.mp hp
  have h : 0 < 𝔼 x : ZMod X, color l x * P X x := by linarith only [hp'.1]
  have hs := share_range l A h
  exact (joint_variance H l h A α β).trans
    (joint_budget (log_natCast_nonneg X) ht hr (by linarith only [hp'.2]) hs.1 hs.2 α β)

def mixedCharge [NeZero X] (B : ℕ) (l : (ZMod w)ˣ)
    (A : Set (ZMod X)) (α β : ℝ) (x : ZMod X) :=
    (α + β*(Ink.mask A x-share l A))*P X x - α*charge B X x

omit [NeZero w] in
lemma charge_identity [NeZero X] (hb : 0 < base B X) (l : (ZMod w)ˣ)
    (A : Set (ZMod X)) (α β : ℝ) (x : ZMod X)
    (hP : L B X x * P X x = base B X * P X x) :
    mixedCharge B l A α β x = joint α β l A x * L B X x / base B X := by
  unfold mixedCharge joint charge
  field_simp
  linear_combination -(α + β*(Ink.mask A x-share l A))*hP


end
end Linnik2.Cubes.Full.Crown

end

/- PaintSquare -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

omit [NeZero w] in
lemma joint_point [NeZero X] (hb : 0 < base B X) (l : (ZMod w)ˣ)
    (A : Set (ZMod X)) (α β : ℝ) (f : ZMod X → ℝ) (x : ZMod X)
    (hP : L B X x * P X x = base B X * P X x) :
    2 * (color l x * mixedCharge B l A α β x * f x) ≤
    color l x * joint α β l A x ^2 / base B X + color l x * rootCost B X x * f x^2 := by
  rw [charge_identity hb l A α β x hP,rootCost]
  field_simp
  linarith only [mul_nonneg (color_nn l x) (sq_nonneg (joint α β l A x - L B X x * f x))]

theorem joint_projected (l : (ZMod w)ˣ) (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (A : Set (ZMod X)) (α β : ℝ) (f : ZMod X → ℝ),
    2 * (𝔼 x, color l x * mixedCharge B l A α β x * f x) ≤
      jointPrice α β (share l A) + 𝔼 x, color l x * rootCost B X x * f x ^ 2 := by
  filter_upwards [large,joint_cost l hb,L_on_prime hb,base_lower hb] with X H h hP h₀
  intro _ A α β f
  have hp : 0 < base B X := by linarith [H.log]
  rw [mul_expect]
  refine (expect_le_expect fun x _ => joint_point hp l A α β f x (hP x)).trans ?_
  rw [expect_add_distrib,←expect_div]
  exact add_le_add ((div_le_iff₀ hp).mpr (h A α β)) le_rfl


end
end Linnik2.Cubes.Full.Crown

end

/- PaintFirst -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

lemma first_profile (hx : 1 ≤ X) (h : q ∈ Icc 1 (firstLength X))
    {j : ℕ} (hj : j ≤ 124) : q ∈ mask j X ∧ profile j X q = 1 := by
  induction j with
  | zero => simpa only [mask,below_first,profile,and_true] using h
  | succ j ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    refine ⟨?_,?_⟩
    · rw [mask_cut hj hx]
      exact mem_union_left _ ha
    rw [profile,ite_eq_left (mem_Icc.mp ha).2,hb]

lemma fits_first (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, enlarged B (smoothLength X) ⊆ Icc 1 (firstLength X) := by
  have hn : size a < size 437300 := by norm_num [size,a]
  filter_upwards [large,Half.power_fit (W:=1) (wheel B:ℝ) hn] with X H h
  rw [one_mul] at h
  have hx := H.pos
  have hs := mul_le_mul_of_nonneg_left (Skew.Band.Crown.cutoff_size hx (size a)) (Nat.cast_nonneg (wheel B))
  refine (expand_outside hb).trans ((filter_subset _ _).trans (Icc_subset_Icc le_rfl ?_))
  apply Nat.le_floor
  rw [Real.rpow_def_of_pos (by positivity) (size 437300),mul_comm (log _)] at h
  rw [Nat.cast_mul]
  exact hs.trans h.le

lemma early_fit (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop,
      enlarged B (smoothLength X) ⊆ mask 124 X ∧
      ∀ q ∈ enlarged B (smoothLength X), profile 124 X q = 1 := by
  filter_upwards [fits_first hb,large] with X ht H
  exact ⟨fun _ h => (first_profile H.pos (ht h) le_rfl).1,
    fun _ h => (first_profile H.pos (ht h) le_rfl).2⟩


end
end Linnik2.Cubes.Full.Crown

end

/- PaintSplice -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Linnik2.Skew.Band (mu)

def spice (B X : ℕ) (t : ℝ) (q : ℕ) :=
  profile 124 X q + if q ∈ enlarged B (smoothLength X) then t else 0

lemma spice_abs (H : Large X) (ht : |t| ≤ 1) :
    ∀ q ∈ mask 124 X, |spice B X t q| ≤ 6 := by
  intro q hq
  have ha : |profile 124 X q| ≤ 5 := profile_abs le_rfl (by linarith [H.log]) hq
  unfold spice
  split
  · exact (abs_add_le _ _).trans ((add_le_add ha ht).trans (by norm_num))
  rw [add_zero]
  exact ha.trans (by norm_num)

variable {S : Finset ℕ}
lemma spice_sum (hs : enlarged B (smoothLength X) ⊆ S)
    (t : ℝ) (f : ℕ → ℝ) :
    (∑ q ∈ S, (if q ∈ enlarged B (smoothLength X) then t else 0)*f q) =
      t * ∑ q ∈ enlarged B (smoothLength X), f q := by
  rw [mul_sum,←sum_subset hs (f:=fun q => (if q ∈ enlarged B (smoothLength X)
    then t else 0)*f q) (by intro q _ hq;simp [hq])]
  exact sum_congr rfl fun q hq => by simp [hq]

lemma spice_pulse (hs : enlarged B (smoothLength X) ⊆ mask 124 X) (t : ℝ) (x : ZMod X) :
    pulse (mask 124 X) (spice B X t) x.val = V X x + t * L B X x := by
  rw [V,carrier,L,Half.box,pulse,pulse,pulse]
  simp only [spice,add_mul,sum_add_distrib,one_mul]
  rw [spice_sum hs]

lemma spice_gram (hb : 0 < B) (hs : enlarged B (smoothLength X) ⊆ mask 124 X)
    (hp : ∀ q ∈ enlarged B (smoothLength X), profile 124 X q = 1) :
    gram (mask 124 X) (spice B X 1) - gram (mask 124 X) (spice B X (-1)) = 4 * base B X := by
  rw [gram,gram,←sum_sub_distrib,base,←Half.den_eq hb]
  refine Eq.trans ?_ (spice_sum hs 4 mu)
  apply sum_congr rfl
  intro q _
  by_cases hq : q ∈ enlarged B (smoothLength X)
  · simp only [spice,hq,hp q hq,ite_true]
    ring
  simp [spice,hq]


end
end Linnik2.Cubes.Full.Crown

end

/- PaintGram -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

lemma spice_difference (hs : enlarged B (smoothLength X) ⊆ mask 124 X) (x : ZMod X) :
    pulse (mask 124 X) (spice B X 1) x.val ^2 -
    pulse (mask 124 X) (spice B X (-1)) x.val ^2 = 4 * (L B X x * V X x) := by
  rw [spice_pulse hs,spice_pulse hs]
  ring

theorem cross_mean (hb : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      |(𝔼 x : ZMod X, L B X x * V X x) - base B X| ≤ 1 := by
  filter_upwards [large,early_fit hb,eval_pulse 6 (by norm_num) zero_lt_one]
    with X H ht h
  intro _
  have hp := h (mask_small H) (spice_abs (B:=B) (t:=1) H (by norm_num))
  have hm := h (mask_small H) (spice_abs (B:=B) (t:=-1) H (by norm_num))
  have he := expect_congr (s := (univ : Finset (ZMod X))) rfl
    (fun x _ => spice_difference ht.1 x)
  rw [expect_sub_distrib,←mul_expect] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hm,he,spice_gram hb ht.1 ht.2]

theorem cross_residues (hb : 0 < B) (w : ℕ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ l s : (ZMod w)ˣ,
      |𝔼 x : ZMod X, strokes l s x.val * (L B X x * V X x)| ≤ 1 := by
  filter_upwards [large,early_fit hb,stripe_eval w 6 (by norm_num) zero_lt_one]
    with X H ht h
  intro _ l s
  have hp := h (mask_small H) (spice_abs (B:=B) (t:=1) H (by norm_num)) l s
  have hm := h (mask_small H) (spice_abs (B:=B) (t:=-1) H (by norm_num)) l s
  have he := expect_congr (s := (univ : Finset (ZMod X))) rfl
    (fun x _ => congrArg (strokes l s x.val * ·) (spice_difference ht.1 x))
  simp only [mul_sub,expect_sub_distrib,mul_left_comm _ (4:ℝ),←mul_expect] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hm,he]


end
end Linnik2.Cubes.Full.Crown

end

/- PaintSupport -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus factors_mod mod_pos ordinary ordinary_eq Invariant inv_at)

lemma charge_support (x : ZMod X) (hn : ¬IsUnit (x.val : ZMod (modulus n))) :
    L n.factorial X x = 0 := by
  rw [ZMod.isUnit_iff_coprime] at hn
  have h : ¬(modulus n).Coprime x.val := fun e => hn e.symm
  have hh : pulse (hub (wheel n.factorial)) (fun _ => 1) x.val = 0 := by
    have ht := ordinary_eq (mod_pos n) x.val
    rw [ordinary,ite_eq_right h,hub,factors_mod] at ht
    exact ht.symm
  rw [L,Half.box,extended_eq (Nat.factorial_pos n),hh,zero_mul]

lemma unit_coverage (x : ZMod X) (hu : IsUnit (x.val : ZMod w)) :
    (∑ s : (ZMod w)ˣ, paint s x.val) = 1 := by
  have he (s : (ZMod w)ˣ) : (x.val : ZMod w) = ↑s ↔ s=hu.unit :=
    ⟨fun a => Units.ext a.symm,by rintro rfl;rfl⟩
  simp [paint,he]

lemma cross_coverage [NeZero X] (n : ℕ) :
    (∑ s : (ZMod (modulus n))ˣ, 𝔼 x : ZMod X,
      paint s x.val * (L n.factorial X x * V X x)) =
    𝔼 x : ZMod X, L n.factorial X x * V X x := by
  rw [←expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [←sum_mul]
  by_cases hu : IsUnit (x.val : ZMod (modulus n))
  · rw [unit_coverage x hu,one_mul]
  rw [charge_support x hu,zero_mul,mul_zero]


end
end Linnik2.Cubes.Full.Crown

end

/- PaintBalance -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos)

lemma unit_average [NeZero X] (n : ℕ) (l : (ZMod (modulus n))ˣ)
    (h : ∀ s, |𝔼 x : ZMod X, strokes l s x.val * (L n.factorial X x * V X x)| ≤ 1) :
    |(𝔼 x : ZMod X, color l x * (L n.factorial X x * V X x)) -
      (𝔼 x : ZMod X, L n.factorial X x * V X x)| ≤ (modulus n).totient := by
  rw [←cross_coverage n]
  simp only [color,mul_assoc,←mul_expect]
  rw [←nsmul_eq_mul,←ZMod.card_units_eq_totient,←card_univ,←sum_const,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [strokes,sub_mul,expect_sub_distrib] at h
  exact (sum_le_sum fun s _ => h s).trans_eq (by simp [ZMod.card_units_eq_totient])

lemma base_large (hb : 0 < B) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C ≤ base B X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [base_lower hb,ht.eventually_ge_atTop (C/0.12498)] with X hx h
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<0.12498)).mp h |>.trans hx

theorem charge_class (n : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ l : (ZMod (modulus n))ˣ,
    |(𝔼 x : ZMod X, color l x * charge n.factorial X x) - 1| ≤ ε := by
  have hn := Nat.factorial_pos n
  filter_upwards [cross_mean hn,cross_residues hn (modulus n),base_large hn 1,
    base_large hn ((((modulus n).totient:ℝ)+1)/ε)] with X h h₁ hb h₂
  intro _ l
  have ht := unit_average n l (h₁ l)
  have hp : 0 < base n.factorial X := zero_lt_one.trans_le hb
  simp only [charge,←mul_div_assoc,←expect_div]
  rw [div_sub' hp.ne',mul_one,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (abs_sub_le _ _ _).trans ((add_le_add ht h).trans ((div_le_iff₀' he).mp h₂))


end
end Linnik2.Cubes.Full.Crown

end

/- PaintResidue -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass)

lemma charge_off [NeZero X] (h : ¬ (modulus n).Coprime r) :
    localMass (modulus n) r (charge n.factorial X) = 0 := by
  apply expect_eq_zero
  intro x _
  split
  · next e =>
    have ha : ¬ IsUnit (x.val : ZMod (modulus n)) := by
      rw [ZMod.isUnit_iff_coprime]
      intro ho
      apply h
      apply (Half.copp _ _).mp
      rw [←show x.val % modulus n = r % modulus n from e]
      exact (Half.copp _ _).mpr ho.symm
    rw [charge,charge_support x ha,zero_mul,zero_div]
  · rfl

lemma charge_on [NeZero X] (l : (ZMod w)ˣ) (f : ZMod X → ℝ)
    (h : |(𝔼 x, color l x * f x) - 1| ≤ ε) (he : 0 < ε) :
    |localMass w l.val.val f - (w.totient:ℝ)⁻¹| ≤ ε := by
  have hw : 1 ≤ (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos w)
  have hp : 0 < (w.totient:ℝ) := zero_lt_one.trans_le hw
  simp only [color,mul_assoc,tint,←mul_expect] at h
  rw [←one_div,sub_div' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (w.totient:ℝ)]
  exact h.trans (le_mul_of_one_le_right he.le hw)

theorem charge_residue (n : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ i : Fin (modulus n),
      |localMass (modulus n) i.val (charge n.factorial X) - ordinary (modulus n) i.val / (modulus n)| ≤ ε := by
  filter_upwards [charge_class n he] with X h
  intro _ i
  rw [ordinary]
  split
  · next hc =>
    rw [div_right_comm,div_self (Nat.cast_ne_zero.mpr (mod_pos n).ne'),one_div]
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc.symm
    have ht := charge_on hu.unit _ (h hu.unit) he
    rw [IsUnit.unit_spec,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt] at ht
    exact ht
  · next hc =>
    rw [charge_off hc,zero_div,sub_zero,abs_zero]
    exact he.le


end
end Linnik2.Cubes.Full.Crown

end

/- PaintPeriodic -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant)

theorem charge_law (n : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], modulus n ∣ X → ∀ i : Fin (modulus n),
      |localMass (modulus n) i.val (charge n.factorial X) -
        localMass (modulus n) i.val (wheelWeight (modulus n) X)| ≤ ε := by
  filter_upwards [charge_residue n he] with X h
  intro e ht i
  obtain ⟨N,rfl⟩ := ht
  let : NeZero N := ⟨fun he => e.out (by rw [he,mul_zero])⟩
  rw [Half.wheel_class i]
  exact h i

theorem charge_periodic (n : ℕ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], modulus n ∣ X →
      ∀ f : ZMod X → ℝ, Invariant (modulus n) f → (∀ x, |f x| ≤ C) →
        |𝔼 x, (charge n.factorial X x-wheelWeight (modulus n) X x)*f x| ≤ ε := by
  let δ := ε/(modulus n*C+1)
  have hd : 0 < δ := by unfold δ;positivity
  filter_upwards [charge_law n hd] with X h
  intro _ ht f hf h'
  have ha : (modulus n*C+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  exact (Half.compare_inv hf h' (h ht)).trans (by linarith only [ha,hd])


end
end Linnik2.Cubes.Full.Crown

end

/- PaintWash -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open Linnik2.Skew.Band.Mean (travel travel_size travel_diffuse travel_rare span span_grows)
open scoped Topology
open scoped SchwartzMap BigOperators
noncomputable section

open Linnik2.Skew.UnitHeight GBLin GBLin.ShiftDisp GBLin.ShiftSel
variable {X j R S : ℕ} {F G : ℤ → ℝ} {u : ℝ → ℝ}
open GBLin.RowWeight
variable {C E L B A : ℝ} {W : ℤ → ℝ} {T Y : ℕ} {w : 𝓢(ℝ,ℂ)} {d : ℕ} {k : ℕ} {b : Fin k → ℕ}

theorem travel_wash (hu : Shape u) (hd : 0 < d) (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, IsRow u X F →
        ∃ W : ℤ → ℝ, ShortPoly R D W ∧ ms X (wash (travel (m:=span d X) d b) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := travel_diffuse hd (show 0 < k by omega) hterms hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := diagonal R D
  obtain ⟨E,hE,h⟩ := ready hu w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,travel_size hd b,
    (span_grows hd).eventually_ge_atTop 1,travel_rare hd hk hterms (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.paired H hu
  obtain ⟨W,hw',hg⟩ := (hc' H hp).project hC (Nat.le_succ Y)
  refine ⟨W,hw',?_⟩
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (mean_estimate H.pos ht ht' hw hE (travel (m:=span d X) d b) h₄ e e' r (h₂ hp hw') hg).trans ?_
  have hl : leakage X Y (travel (m:=span d X) d b) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * atom (travel (m:=span d X) d b) ≤ ε/3 := h₆
  have hh : RowWeight.mass w * (C^2 * leakage X Y (travel (m:=span d X) d b)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]


end
end Linnik2.Skew.Band.Crown.Mean

end

/- PaintTest -/
section
namespace Linnik2.Skew.Band.Crown.Mean
open Finset Real Filter
open Linnik2.Skew.Band.Mean (travel travel_size span span_grows Word)
open scoped Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {X r T : ℕ} {a : ι → ℤ} {C R ε : ℝ}
variable {F W : ℤ → ℝ} {u : ℝ → ℝ} {g : ZMod X → ℝ}
variable {d K : ℕ} {k : ℕ} {b : Fin k → ℕ}


theorem travel_test (hu : Shape u) (hd : 0 < d)
    (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ} {F : ℤ → ℝ}
      {g : ZMod X → ℝ} {R : ℝ}, IsRow u X F → T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * jumpMean (travel (m:=span d X) d b) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := travel_wash hu hd hk hterms (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := coefficients
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,travel_size hd b,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ T F g R hF ht hT h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F (hF.paired H hu)).eval (by positivity)
  have hj (i : Word (span d X) k) : (travel (m:=span d X) d b i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (control (capX_nonneg X hp.le) hf hj hw' hh.le h₁ ht (Short_period hw hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR


theorem travel_blend (hu : Shape u) (hd : 0 < d)
    (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, blend 124 X u x.val * jumpMean (travel (m:=span d X) d b) g x| ≤ ε*R := by
  obtain ⟨K,h⟩ := travel_test hu hd hk hterms (by positivity : 0 < ε/621)
  refine ⟨K,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X hX hx
  intro _ T g R ht hc h₁ hR h₂
  exact (triangle hx
    (fun _ hf => hX hf ht hc h₁ hR h₂)).trans_eq (by ring)


end
end Linnik2.Skew.Band.Crown.Mean

end

/- PaintLinear -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (probeList list_cap line_sum mixed_eval rowSum fullTest)
variable {a : J → Fin k → ℕ}
variable {b : Fin k → ℕ}

theorem list_orthogonal (hd : 0 < d) (hk : 20 ≤ k) (hterms : ∀ i, 0 < b i) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ}
      {g : ZMod X → ℝ} {R : ℝ}, T ∣ X → covers K T → Centered T g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, charge B X x * probeList (span d X) d b g x| ≤ ε*R := by
  have hh : 0 < ε/10 := by positivity
  obtain ⟨u,hu,h⟩ := approx_charge hh
  obtain ⟨K,hk⟩ := travel_blend hu hd hk hterms hh
  refine ⟨K,?_⟩
  intro B hb
  filter_upwards [h B hb,hk,(span_grows hd).eventually_ge_atTop 1] with X hX h₀ h₁
  intro _ T g R ht hK h₂ hR hg
  let : NeZero (span d X) := ⟨by omega⟩
  refine (mean_error hR (list_cap (M:=span d X) d b hg) hX.2.2).trans ?_
  rw [Half.as_travel]
  simp only [mul_assoc (rateX B X),←mul_expect,abs_mul,abs_of_nonneg hX.1]
  exact (add_le_add le_rfl (mul_le_mul hX.2.1 (h₀ ht hK h₂ hR hg) (abs_nonneg _)
    (by norm_num))).trans_eq (by ring)


theorem multi_linear (hd : 0 < d) (hk : 20 ≤ k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∃ K : ℕ, ∀ B : ℕ, 0 < B → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {T : ℕ},
      T ∣ X → covers K T →
      ∀ u : J → ZMod X → ℝ, (∀ i, Centered T (u i)) → (∀ i x, |u i x| ≤ 1) →
      |𝔼 x : ZMod X, charge B X x * rowSum d a u x| ≤ (Fintype.card J:ℝ)*ε := by
  choose t h using fun i => list_orthogonal hd hk (ha i) he
  refine ⟨∑ i, t i,?_⟩
  intro B hb
  filter_upwards [eventually_all.mpr (fun i => h i B hb)] with X hX
  intro _ T ht hT u hu h₁
  refine mixed_eval (f:=fun i => fullTest X d (a i) (u i)) ?_
  intro i
  have h₂ : covers (t i) T := fun q hq => hT q (Icc_subset_Icc le_rfl (line_sum t i) hq)
  exact (hX i ht h₂ (hu i) zero_le_one (h₁ i)).trans_eq (mul_one ε)

end
end Linnik2.Cubes.Full.Crown

end

/- PaintMain -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

lemma charge_open [NeZero X] (hw : Invariant M v)
    (h₁ : |𝔼 x, g x * Half.delta M f x| ≤ C)
    (h₂ : |𝔼 x, (g x-v x) * Skew.Band.Mean.avgClass M f x| ≤ D) :
    |𝔼 x, (g x-v x) * f x| ≤ C+D := by
  have hh : (𝔼 x, (g x-v x) * f x) =
      (𝔼 x, g x * Half.delta M f x) + (𝔼 x, (g x-v x) * Skew.Band.Mean.avgClass M f x) -
      (𝔼 x, v x * Half.delta M f x) := by
    rw [←expect_add_distrib,←expect_sub_distrib]
    exact expect_congr rfl fun x _ => by rw [Half.delta]; ring
  rw [hh,center_cancel hw (delta_center _ _),sub_zero]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem charge_test (hd : 0 < d) (hk : 20 ≤ k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
      |𝔼 x, (charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) *
        rowSum d a u x| ≤ ε := by
  let L : ℝ := Fintype.card (J × Bool)
  let η := ε/(L+1)
  have hL : 0 ≤ L := by unfold L;positivity
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨K,hK⟩ := multi_linear (a:= fun z : J × Bool => a z.1) hd hk (fun z => ha z.1) hη
  filter_upwards [eventually_ge_atTop K] with n hn
  have hb := Nat.factorial_pos n
  have hm := dilation (wheel_pos hb)
  filter_upwards [hm.eventually (hK _ hb),
    hm.eventually (charge_periodic n (C:=Fintype.card J) (by positivity) hη),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ hdv u hu
  have ht : modulus n ∣ wheel n.factorial*N := Nat.mul_dvd_mul_left _ hdv
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hc := half_ok (modulus n) hu
  have hv := hN ht (modulus_all hn) _ hc.1 hc.2
  rw [double_rowSum] at hv
  have hf := hp ht _ (average_inv _ (rowSum d a u)) (class_le _ (rowSum_bound a hu))
  have hw := weight_inv ht
  have hω : omegaW n.factorial (N:=N) = wheelWeight (modulus n) (wheel n.factorial*N) :=
    funext Half.omega_eq
  rw [←hω] at hf hw
  exact (charge_open hw hv hf).trans_eq (by
    change L*η+η=ε
    rw [←add_one_mul]
    exact mul_div_cancel₀ _ (by positivity))


end
end Linnik2.Cubes.Full.Crown

end

/- PaintMove -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

def combo [NeZero X] (p u : ZMod X → ℝ) (A : Set (ZMod X)) (α β t : ℝ) (x : ZMod X) :=
  (α + β*(Ink.mask A x - t))*p x - α*u x

omit [NeZero w] in
lemma joint_shift [NeZero X] (l : (ZMod w)ˣ) (A : Set (ZMod X))
    (f v : ZMod X → ℝ)
    (hc : |𝔼 x, color l x * (charge B X x - v x) * f x| ≤ C)
    (hr : |𝔼 x, (color l x * rootCost B X x - color l x * v x) * f x^2| ≤ D)
    (hj : 2 * (𝔼 x, color l x * mixedCharge B l A α β x * f x) ≤
      jointPrice α β (share l A) + 𝔼 x, color l x * rootCost B X x * f x ^ 2) :
    2 * (𝔼 x, color l x * combo (P X) v A α β (share l A) x * f x) ≤
      jointPrice α β (share l A) + (𝔼 x, color l x * v x * f x ^ 2) + (2 * |α| * C+D) := by
  have hh : (𝔼 x, color l x * combo (P X) v A α β (share l A) x * f x) =
      (𝔼 x, color l x * mixedCharge B l A α β x * f x) +
        α * 𝔼 x, color l x * (charge B X x - v x) * f x := by
    rw [mul_expect,←expect_add_distrib]
    exact expect_congr rfl fun x _ => by rw [combo,mixedCharge];ring
  have ht := mul_le_mul_of_nonneg_left hc (abs_nonneg α)
  rw [←abs_mul] at ht
  simp only [sub_mul,expect_sub_distrib] at hr
  rw [hh]
  linarith only [hj,(abs_le.mp ht).2,(abs_le.mp hr).2]


end
end Linnik2.Cubes.Full.Crown

end

/- PaintTrain -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

open Half (stampList_bound dye_power dye_push)

theorem joint_train (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α β : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
      ∀ A : Set (Dom n N),
    2 * (𝔼 x, color l x * combo (P (wheel n.factorial*N)) (omegaW n.factorial) A α β (share l A) x * rowSum d a u x) ≤
      jointPrice α β (share l A) + (𝔼 x, color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  let L : ℝ := Fintype.card J
  let D : ℝ := w.totient
  let δ := ε/(2 * |α| * D + D*L^2 + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [charge_test hd (by omega) ha hδ,Half.multi_square hd hk ha hδ,
    eventually_ge_atTop w] with n hc hr hn
  have hb := Nat.factorial_pos n
  filter_upwards [hc,hr,(dilation (wheel_pos hb)).eventually (joint_projected l hb)] with N h₁ h₂ hj
  intro _ ht u hu A
  have hx : w ∣ wheel n.factorial*N := (modulus_all hn w (mem_Icc.mpr ⟨NeZero.pos w,le_rfl⟩)).trans
    (Nat.mul_dvd_mul_left (wheel n.factorial) ht)
  have hv := stampList_bound l a hu
  have hlin := dye_push (a:=a) (u:=u) l hw hx (fun x => charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) (h₁ ht _ hv)
  have hq := dye_power (a:=a) (u:=u) l hw hx (Half.rootCost n.factorial (wheel n.factorial*N)) (omegaW n.factorial) (h₂ _ hv)
  refine (joint_shift (B:=n.factorial) (C:=D*δ) (D:=D*(L^2*δ)) (α:=α) (β:=β) l A (rowSum d a u) (omegaW n.factorial) hlin hq (hj A α β _)).trans ?_
  refine add_le_add le_rfl ?_
  change 2 * |α| * (D*δ)+D*(L^2*δ) ≤ ε
  have h : (2 * |α| * D + D*L^2 + 1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]


end
end Linnik2.Cubes.Full.Crown

end

/- PaintWide -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

open Half (dilute dilute_list)

theorem joint_wide (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α β R : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
      ∀ A : Set (Dom n N),
    2 * (𝔼 x, color l x * combo (P (wheel n.factorial*N)) (omegaW n.factorial) A α β (share l A) x *
      rowSum d a u x) ≤ jointPrice α β (share l A) +
      (𝔼 x, color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 R)
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  let : NeZero m := ⟨(Nat.cast_pos.mp hm').ne'⟩
  filter_upwards [joint_train (a:=fun z : J × Fin m => a z.1) l hd hw hk
    (fun z => ha z.1) α β he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht u hu A
  have hv : ∀ z x, |dilute m u z x| ≤ 1 := by
    intro z x
    rw [dilute,abs_div,abs_of_pos hm',div_le_one hm']
    exact (hu _ _).trans ((le_max_right _ _).trans hm.le)
  have h := hN ht _ hv A
  rw [dilute_list] at h
  exact h

lemma combo_cap {Ω : Type} (A : Set Ω) (x : Ω) (α β : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |α+β*(Ink.mask A x-t)| ≤ |α| + |β| := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [Ink.mask,abs_le]
  split <;> constructor <;> linarith


end
end Linnik2.Cubes.Full.Crown

end

/- PaintWeight -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

lemma row_bound [NeZero (span d X)] {u : J → ZMod X → ℝ} (a : J → Fin k → ℕ)
    (hu : ∀ i x, |u i x| ≤ R) (x : ZMod X) :
    |rowSum d a u x| ≤ Fintype.card J * R := by
  rw [rowSum]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => Half.fullTest_bound (a i) (hu i) x)).trans_eq (by simp))

theorem combo_error (l : (ZMod w)ˣ) (α β : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ (f u : ZMod X → ℝ), (∀ x, |f x| ≤ R) →
      ∀ A : Set (ZMod X),
      (𝔼 x, color l x * combo (Half.P X) u A α β (share l A) x * f x) ≤
        (𝔼 x, color l x * combo (P X) u A α β (share l A) x * f x) + ε := by
  filter_upwards [prime_error (w.totient * (|α| + |β|) * R) (by positivity) he,
    colored_PNT l (by norm_num : (0:ℝ) < 1/2)] with X h hP
  intro _ f u hf A
  have hm : 0 < 𝔼 x : ZMod X, color l x * P X x := by linarith only [(abs_le.mp hP).1]
  have ht := share_range l A hm
  let g (x : ZMod X) := color l x * (α+β*(Ink.mask A x-share l A)) * f x
  have hg (x) : |g x| ≤ w.totient * (|α| + |β|) * R := by
    unfold g
    rw [abs_mul,abs_mul,abs_of_nonneg (color_nn l x)]
    exact mul_le_mul (mul_le_mul (color_le l x) (combo_cap A x α β ht.1 ht.2)
      (abs_nonneg _) (by positivity)) (hf x) (abs_nonneg _) (by positivity)
  rw [add_comm,←sub_le_iff_le_add,←expect_sub_distrib]
  refine le_trans (le_of_eq ?_) ((abs_le.mp (h g hg)).2)
  exact expect_congr rfl fun x _ => by unfold combo g;ring


end
end Linnik2.Cubes.Full.Crown

end

/- PaintResult -/
section
namespace Linnik2.Cubes.Full.Crown
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Crown Linnik2.Skew.Band.Crown.Mean Linnik2.Skew.UnitHeight
open Linnik2.Skew.Band.Mean (span span_grows)
open Half (dilation depth normalized sharp box den)
variable {M m n N B z y X k h d w q r j : ℕ} [NeZero N] [NeZero w]
variable {J : Type*} [Fintype J] {α β b t R C D ε η δ : ℝ}
variable {l : (ZMod w)ˣ} {A : Set (ZMod X)} {f g v : ZMod X → ℝ}

open Half (modulus mod_pos ordinary localMass wheelWeight Invariant rowSum delta class_le
  average_inv rowSum_bound center_cancel delta_center weight_inv double_rowSum half_ok modulus_all)
variable {a : J → Fin k → ℕ}

/-- The joint covariance test holds for every subset of the prime support,
even if it depends on the test. The subset fraction uses the Crown cutoff. -/
theorem joint_primes (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (α β : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
      ∀ A : Set (Dom n N),
    2 * (𝔼 x, color l x * combo (Half.P (wheel n.factorial*N)) (omegaW n.factorial) A α β (share l A) x *
      rowSum d a u x) ≤ jointPrice α β (share l A) +
      (𝔼 x, color l x * omegaW n.factorial x * rowSum d a u x ^2) + ε := by
  have h : 0 < ε/3 := by positivity
  filter_upwards [joint_wide l hd hw hk ha α β R h] with n hn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm.eventually (combo_error (R:=Fintype.card J * R) l α β (by positivity) h),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ ht u hu A
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hw' := hp _ (omegaW n.factorial) (row_bound (d:=d) a hu) A
  linarith only [hw',hN ht u hu A]


end
end Linnik2.Cubes.Full.Crown

end

/- OrbitGrid -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}


def ang [NeZero X] (y : ZMod X) := (y.val:ℝ)/X

lemma char_mul [NeZero X] (v : ZMod X) (k : ℕ) :
    stdAddChar ((k:ZMod X)*v) = phase (k*ang v) := by
  let r := (k:ℤ)*v.val
  have e : (r:ZMod X) = (k:ZMod X)*v := by simp [r]
  rw [←e,ZMod.stdAddChar_coe,phase]
  congr 1
  unfold r ang
  push_cast
  ring

def poly (K : ℕ) (w : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ range K, (w k:ℂ)*phase (k*t)

lemma orth [NeZero X] {i j : ℕ} (hi : i < X) (hj : j < X) :
    (∑ y : ZMod X, phase (i*ang y) * conj (phase (j*ang y))) =
      if i=j then (X:ℂ) else 0 := by
  have he : (i:ZMod X) = j ↔ i=j := by
    refine ⟨fun e => ?_,congrArg _⟩
    simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using congrArg ZMod.val e
  simp_rw [←char_mul,←Spectral.char_neg,←AddChar.map_add_eq_mul,←sub_eq_add_neg,←sub_mul,mul_comm ((i:ZMod X)-j)]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar X),ZMod.card]
  simp [sub_eq_zero,he]

lemma fine [NeZero X] (h : K ≤ X) (w : ℕ → ℝ) :
    (∑ y : ZMod X, ‖poly K w (ang y)‖^2) = (X:ℝ) * ∑ i ∈ range K, w i^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
    ←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  simp only [poly,map_sum,map_mul,Complex.conj_ofReal,sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp_rw [mul_mul_mul_comm (w i:ℂ),←mul_sum]
  rw [sum_eq_single_of_mem i hi]
  · rw [orth ((mem_range.mp hi).trans_le h) ((mem_range.mp hi).trans_le h),ite_eq_left rfl]
    ring
  intro j hj he
  rw [orth ((mem_range.mp hi).trans_le h) ((mem_range.mp hj).trans_le h),ite_eq_right he.symm,
    mul_zero]


end
end Linnik2.Orbit

end

/- OrbitDouble -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}


def twice [NeZero X] (y : ZMod X) : ZMod (2*X) := ↑(2*y.val)

lemma twice_val [NeZero X] (y : ZMod X) : (twice y).val = 2*y.val :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) (by decide))

lemma twice_ang [NeZero X] (y : ZMod X) : ang (twice y) = ang y := by
  rw [ang,ang,twice_val]
  push_cast
  exact mul_div_mul_left _ _ (by norm_num)

lemma twice_inj [NeZero X] : Function.Injective (twice (X:=X)) := by
  intro i j h
  have e := congrArg ZMod.val h
  rw [twice_val,twice_val] at e
  exact ZMod.val_injective X (by omega)

lemma bigger [NeZero X] (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t) :
    ∑ y : ZMod X, F (ang y) ≤ ∑ y : ZMod (2*X), F (ang y) := by
  calc
    _ = ∑ y ∈ univ.image (twice (X:=X)), F (ang y) := by
      rw [sum_image twice_inj.injOn]
      simp_rw [twice_ang]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hF _)

lemma sample [NeZero X] (h : K+1 ≤ 2*X) (w : ℕ → ℝ) :
    (∑ y : ZMod X, ‖poly (K+1) w (ang y)‖^2) ≤
      2*X*(∫ t in (0:ℝ)..1, ‖poly (K+1) w t‖^2) := by
  refine (bigger (X:=X) (fun t => ‖poly (K+1) w t‖^2) (fun _ => sq_nonneg _)).trans_eq ?_
  rw [fine h,Nat.cast_mul,Nat.cast_ofNat]
  exact congrArg _ (Conjectures.Goldbach.ContinuousParseval K w).symm


end
end Linnik2.Orbit

end

/- OrbitStep -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

/- Coefficient identity adapted from Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SteppedParseval. -/
private def grain (N d H : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ∑ j ∈ range H, if n + d * j = k then f n else 0

private lemma grain_fourier (N d H : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    (∑ k ∈ range (N + d * (H - 1) + 1), (grain N d H f k : ℂ) * phase ((k : ℝ) * t)) =
      sharpSum N f t * B H ((d : ℝ) * t) := by
  classical
  unfold grain sharpSum
  rw [B_eq_sum, sum_mul_sum]
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ j ∈ range H, ∑ k ∈ range (N + d * (H - 1) + 1),
        ((if n + d * j = k then f n else 0 : ℝ) : ℂ) * phase ((k : ℝ) * t) := by
      push_cast
      simp_rw [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun n _ => sum_comm)
    _ = _ := by
      refine sum_congr rfl fun n hn => sum_congr rfl fun j hj => ?_
      have hj' : j ≤ H - 1 := by have := mem_range.mp hj; omega
      have hk : n + d * j ∈ range (N + d * (H - 1) + 1) := by
        apply mem_range.mpr
        exact Nat.lt_succ_of_le (add_le_add (mem_Icc.mp hn).2 (Nat.mul_le_mul_left _ hj'))
      rw [sum_eq_single_of_mem (n + d * j) hk (fun k _ hne => by simp [Ne.symm hne])]
      simp only [ite_true, Nat.cast_add, Nat.cast_mul]
      rw [show ((n : ℝ) + (d : ℝ) * (j : ℝ)) * t =
        (n : ℝ) * t + (j : ℝ) * ((d : ℝ) * t) by ring, phase_add]
      ring

lemma sample_step [NeZero X] (hp : 0 < d) (hh : 0 < H) (he : d*H ≤ X) (f : ℕ → ℝ) :
    (∑ y : ZMod X, ‖sharpSum X f (ang y) * B H (-(d:ℝ)*ang y)‖^2) ≤
      2*X*(∫ t in (0:ℝ)..1, ‖sharpSum X f t * B H (-(d:ℝ)*t)‖^2) := by
  have g (t : ℝ) : ‖sharpSum X f t * B H (-(d:ℝ)*t)‖ =
      ‖poly (X+d*(H-1)+1) (grain X d H f) t‖ := by
    rw [poly,grain_fourier,norm_mul,norm_mul,neg_mul,norm_B_neg]
  simp_rw [g]
  have hl : d*(H-1)+d=d*H := by rw [← Nat.mul_succ, show (H-1).succ = H by omega]
  exact sample (by omega) _


end
end Linnik2.Orbit

end

/- OrbitCell -/
section
namespace Linnik2.Orbit
open Finset ZMod Model Spectral Real Filter LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators Topology Interval
noncomputable section

variable {d q r a h j t i b m n N H X W D K s k z : ℕ} {A C c ε δ η θ : ℝ}

/- The two geometric estimates below follow LinnikK3GrhOutsideL2Mass.DyadicWindow. -/
private lemma pow_sub_one_le (t : ℝ) (j : ℕ) :
    ‖phase t ^ j - 1‖ ≤ (j : ℝ) * ‖phase t - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show phase t ^ j * phase t - 1 =
      phase t ^ j * (phase t - 1) + (phase t ^ j - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_phase, one_pow, one_mul, Nat.cast_succ]
    linarith

private lemma half_le_norm_B (H : ℕ) (t : ℝ) (ht : (H : ℝ) * ‖phase t - 1‖ ≤ 1 / 2) :
    (H : ℝ) / 2 ≤ ‖B H t‖ := by
  have hsum : ‖B H t - (H : ℂ)‖ ≤ (H : ℝ) / 2 := by
    unfold B
    rw [show (H : ℂ) = ∑ j ∈ range H, (1 : ℂ) by simp, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range H, (1 / 2 : ℝ) := by
        refine sum_le_sum fun j hj => (pow_sub_one_le t j).trans ?_
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _)).trans ht
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hh : ‖(H : ℂ)‖ ≤ ‖B H t‖ + ‖B H t - (H : ℂ)‖ := by
    convert norm_sub_le (B H t) (B H t - (H : ℂ)) using 1
    ring_nf
  simp at hh
  linarith

def near (d H : ℕ) [NeZero X] (y : ZMod X) :=
  (H:ℝ) * ‖phase (d*ang y) - 1‖ ≤ 1 / 2

def freq [NeZero X] (f : ℕ → ℝ) (y : ZMod X) : ℂ := sharpSum X f (ang y) / X

theorem cell_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X d H : ℕ, ∀ [NeZero X], 0 < d → 0 < H → d*H ≤ X →
      ∀ A : Finset (ZMod X), (∀ y ∈ A, near d H y) →
      ∑ y ∈ A, ‖freq (errorCoeff d) y‖^2 ≤ C * logScale X^5 / H := by
  obtain ⟨C,hC,h⟩ := stepped_variance LFunction_eq_zero_re
  refine ⟨8*C,by positivity,?_⟩
  intro X d H _ hd hH hx A ha
  have hi := sample_step hd hH hx (errorCoeff d)
  have hq := hi.trans (mul_le_mul_of_nonneg_left (h X d H hd hH hx) (by positivity))
  have hp : 0 < (X:ℝ) := Nat.cast_pos.mpr (NeZero.pos X)
  apply le_of_mul_le_mul_left _ (show 0 < ((X:ℝ) * (H/2:ℝ))^2 by positivity)
  rw [mul_sum]
  refine le_trans ?_ (hq.trans_eq (by field_simp; ring))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum (fun y hy => ?_)
  rw [freq,norm_div,Complex.norm_natCast,←mul_pow,show
    (X:ℝ)*(H/2:ℝ)*(‖sharpSum X (errorCoeff d) (ang y)‖ / X) =
      ‖E X d (ang y)‖ * (H/2:ℝ) by unfold E;field_simp]
  rw [norm_mul,neg_mul,norm_B_neg]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (half_le_norm_B _ _ (ha y hy)) (norm_nonneg _)) _


end
end Linnik2.Orbit

end

/- StepSharp -/
section
/-! A two-logarithm stepped variance estimate for tapered sums. -/
namespace Linnik2.Step
open Finset LinnikK3Outside.SteppedVariance MeasureTheory
open scoped Interval
noncomputable section

theorem cut_tile {X d H : ℕ} [NeZero d] (fit : 100*(d*H) ≤ X)
    {w : ℕ → ℝ} (hw : Taper X w) (f : ℕ → ℝ) :
    (∑ s ∈ range (2*X+d*H), ∑ r : ZMod d, window (2*X) d H (w*f) s r ^ 2) =
      tile X d H (w*f) := by
  symm
  unfold tile
  have a : Ico X (2*X) ⊆ range (2*X+d*H) := by
    intro s hs
    have z := mem_Ico.mp hs
    exact mem_range.mpr (by omega)
  refine sum_subset a ?_
  intro s _ hs
  refine sum_eq_zero fun r _ => ?_
  suffices h : window (2*X) d H (w*f) s r = 0 by rw [h, zero_pow (by decide : (2:ℕ)≠0)]
  apply sum_eq_zero
  intro n _
  split
  · next h =>
      have z : w n = 0 := by
        by_contra u
        obtain ⟨l,v⟩ := hw.2.1 n u
        apply hs
        rw [mem_Ico]
        omega
      rw [Pi.mul_apply,z,zero_mul]
  · rfl

theorem taper_pay {X d H : ℕ} [NeZero d] (p : 0 < H) (fit : 100*(d*H) ≤ X)
    {w : ℕ → ℝ} (hw : Taper X w) (f : ℕ → ℝ)
    {M : ℝ} (B : ∀ j ≤ H, tile X d j f ≤ M) :
    tile X d H (w*f) ≤ 4*M := by
  have a := sum_le_sum (s:=Ico X (2*X)) (fun s _ =>
    sum_le_sum (s:=(univ : Finset (ZMod d))) (fun r _ => window_sq p fit hw f s r))
  simp only [sum_add_distrib,← mul_sum] at a
  have hswap : (∑ s ∈ Ico X (2*X), ∑ r : ZMod d, ∑ j ∈ range H,
      window (2*X) d j f s r ^ 2) = ∑ j ∈ range H, tile X d j f := by
    unfold tile
    rw [sum_comm (s:=range H)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [hswap] at a
  refine a.trans ?_
  have b : ∑ j ∈ range H, tile X d j f ≤ H*M := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s:=range H) (fun j hj => B j (mem_range.mp hj).le))
  have u := B H le_rfl
  unfold tile at u
  have c : 2/(H:ℝ) * ∑ j ∈ range H, tile X d j f ≤ 2*M := by
    refine (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2/H)).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [u,c]

/-- On the central interval the cost has just two powers of log.
The lower length threshold absorbs the contribution of nonunit residues. -/
theorem smooth_stepped :
    ∃ C : ℝ, 0 < C ∧ ∀ X d H : ℕ, 1000 ≤ X → 0 < d → 0 < H →
      100*(d*H) ≤ X → logScale (2*X)^2 ≤ (d:ℝ)*H →
      ∀ w : ℕ → ℝ, Taper X w →
      (∫ t in (0:ℝ)..1, ‖sharpSum (2*X) (w*errorCoeff d) t * B H (-(d:ℝ)*t)‖^2) ≤
        C * X * H * logScale (2*X)^2 := by
  obtain ⟨C,c,M⟩ := tile_control LFunction_eq_zero_re
  refine ⟨4*C,by positivity,?_⟩
  intro X d H x hd p fit l w hw
  have : NeZero d := ⟨hd.ne'⟩
  have a := stepped_parseval_le (2*X) d H (w*errorCoeff d) p
  rw [cut_tile fit hw] at a
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ)<d)
  exact (a.trans (taper_pay p fit hw (errorCoeff d) (M X d H x p fit l))).trans_eq (by ring)

end
end Linnik2.Step

end

/- StepDiff -/
section
/-! Shift the Fourier coefficients before using Parseval.
This costs h/X in amplitude on multiples of h. -/
namespace Linnik2.Step
open Finset LinnikK3Outside.SteppedVariance MeasureTheory
open scoped Interval
noncomputable section

def mult (w : ℕ → ℝ) (h n : ℕ) := if h ∣ n then w n else 0
def diff (w : ℕ → ℝ) (h n : ℕ) := mult w h (n+h) - mult w h n

theorem parseval (N : ℕ) (f : ℕ → ℝ) :
    (∫ x in Set.Ioc (0:ℝ) 1, ‖sharpSum N f x‖^2) = ∑ n ∈ Icc 1 N, f n ^ 2 := by
  let g : ℕ → ℝ := fun k => if k=0 then 0 else f k
  have a := Conjectures.Goldbach.ContinuousParseval N g
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at a
  have t : range (N+1) = insert 0 (Icc 1 N) := by ext k; simp; omega
  have b : 0 ∉ Icc 1 N := by simp
  have e : ∀ n ∈ Icc 1 N, g n = f n :=
    fun n h => ite_eq_right (show n ≠ 0 by have := mem_Icc.mp h; omega)
  change (∫ x in Set.Ioc (0:ℝ) 1, ‖∑ i ∈ range (N+1), (g i:ℂ)*phase (i*x)‖^2) =
    ∑ i ∈ range (N+1), g i ^ 2 at a
  simp only [t,sum_insert b,show g 0 = 0 by simp [g],Complex.ofReal_zero,
    zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_add] at a
  have y (x : ℝ) : (∑ n ∈ Icc 1 N, (g n:ℂ) * phase (n*x)) = sharpSum N f x :=
    sum_congr rfl (fun n h => by rw [e n h])
  simp_rw [y] at a
  exact a.trans (sum_congr rfl (fun n h => by rw [e n h]))

theorem reindex {X h : ℕ} (l : h < X) {w : ℕ → ℝ} (hw : Taper X w) (x : ℝ) :
    (∑ n ∈ Icc 1 (2*X), (mult w h (n+h):ℂ) * phase (((n+h:ℕ):ℝ)*x)) =
    sharpSum (2*X) (mult w h) x := by
  let F (n : ℕ) := (mult w h n:ℂ) * phase (n*x)
  let A := (Icc 1 (2*X)).image (fun n => n+h)
  have a (n : ℕ) (v : F n ≠ 0) : X ≤ n ∧ 2*n ≤ 3*X := by
    apply hw.2.1
    intro z
    exact v (by simp [F,mult,z])
  have u : ∑ n ∈ A, F n = ∑ n ∈ Icc 1 (2*X), F n := by
    have a1 : ∑ n ∈ A ∩ Icc 1 (2*X), F n = ∑ n ∈ A, F n := by
      refine sum_subset inter_subset_left ?_
      intro n hn v
      by_contra q
      have t := a n q
      exact v (mem_inter.mpr ⟨hn,mem_Icc.mpr (by omega)⟩)
    refine a1.symm.trans (sum_subset inter_subset_right ?_)
    intro n hn v
    by_contra q
    have t := a n q
    apply v
    exact mem_inter.mpr ⟨mem_image.mpr ⟨n-h,mem_Icc.mpr (by omega),by omega⟩,hn⟩
  rw [show sharpSum (2*X) (mult w h) x = ∑ n ∈ Icc 1 (2*X), F n from rfl, ← u]
  unfold A
  rw [sum_image (by intro i _ j _ e; exact Nat.add_right_cancel e)]

theorem diff_id {X h : ℕ} (l : h < X) {w : ℕ → ℝ} (hw : Taper X w) (x : ℝ) :
    ‖sharpSum (2*X) (diff w h) x‖ = ‖sharpSum (2*X) (mult w h) x‖ *
      ‖phase (h*x) - 1‖ := by
  have a : sharpSum (2*X) (diff w h) x * phase (h*x) =
      sharpSum (2*X) (mult w h) x - sharpSum (2*X) (mult w h) x * phase (h*x) := by
    unfold sharpSum
    simp only [diff, Complex.ofReal_sub,sub_mul,sum_sub_distrib]
    congr 1
    rw [sum_mul]
    refine Eq.trans ?_ (reindex l hw x)
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.cast_add,add_mul,phase_add,mul_assoc]
  have z := congrArg norm a
  rw [norm_mul,norm_phase,mul_one,show sharpSum (2*X) (mult w h) x - sharpSum (2*X) (mult w h) x * phase (h*x) =
      sharpSum (2*X) (mult w h) x * (1-phase (h*x)) by ring, norm_mul,norm_sub_rev] at z
  exact z

end
end Linnik2.Step

end
