import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U45
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger046 for the common LinnikFiveUnconditional environment.

/- PecanFamily -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

def Near (d₀ k b₀ : ℕ) (a δ : ℝ) (f : ZMod N → ℝ) :=
  ∃ g, Blend (Base N d₀ k b₀) a g ∧ f-g ∈ Cube (ZMod N) δ

def Family (𝒱 : Ultrafilter Sample) (k : ℕ) (V₀ : FieldAt) :=
   ∀ᶠ r : ℕ in atTop, ∃ b₀ : ℕ, 0 < b₀ ∧ ∃ a : ℝ, 1 ≤ a ∧
     ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝒱, Near r.factorial k b₀ a δ (V₀ x)

lemma of_trained (hV : FromTrain 𝒱 g₀ k V₀) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    Family 𝒱 k V₀ := by
  obtain ⟨Q,i,D,hD,h⟩ := hV
  filter_upwards [eventually_ge_atTop Q.stage,eventually_ge_atTop i] with r hr hi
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
  refine ⟨c+1,by omega,Fintype.card J*Q.radius+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro η he
  filter_upwards [h,(o.space_tends.eventually (split_close a hd hb' hR he)).filter_mono hv]
    with x hx hX
  obtain ⟨_,z,⟨u,hu,rfl⟩,_,hz,hz'⟩ := hx
  let v := rowSum (d*b) (refineTag d b a) (share b k u)
  have hh : Blend (Base _ (d*b) k (c+1)) (Fintype.card J*Q.radius) v :=
    listed (fun i j => (ha i j).1) (fun i j => (ha i j).2.trans (Nat.le_succ _))
      hR (share_bound hu)
  rw [hb]
  have hw := wheel_chain hi
  rw [hb] at hw
  refine ⟨_,(shaded hh hz hw).weaken (le_add_of_nonneg_right zero_le_one),?_⟩
  rw [hz']
  refine Model.cube.mpr fun y => ?_
  rw [Pi.sub_apply,shadeOff,shadeOff,←sub_mul]
  exact hz.bound (f:=rowSum d a u - v) (fun t => hX u hu t) y

lemma Family.stable (h : Family 𝒱 k V₀) : StableBound 𝒱 k V₀ := by
  filter_upwards [h] with r hr
  obtain ⟨b,hb,a,ha,hh⟩ := hr
  refine ⟨a,zero_lt_one.trans_le ha,?_⟩
  filter_upwards [eventually_ge_atTop b] with m hm
  intro δ hδ
  filter_upwards [hh _ hδ] with x hx
  obtain ⟨g,hg,hg'⟩ := hx
  exact ⟨g,signed hg hm (hb.trans_le hm),hg'⟩

end
end Linnik2.Finch.Pecan

end

/- PecanNear -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

omit [NeZero N] in
lemma Near.plus (hf : Near d₀ k b₀ a δ f) (hg : Near d₀ k b₀ b ε g) :
    Near d₀ k b₀ (a+b) (δ+ε) (f+g) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,ht⟩ := hg
  refine ⟨_,hu.plus hv,?_⟩
  rw [show f+g-(u+v)=f-u+(g-v) by abel]
  exact cube_add he ht

omit [NeZero N] in
lemma Near.negative (hf : Near d₀ k b₀ a δ f) :
    Near d₀ k b₀ a δ (-f) := by
  obtain ⟨u,hu,he⟩ := hf
  have h := hu.scalar (-1)
  rw [neg_one_smul,abs_neg,abs_one,one_mul] at h
  refine ⟨_,h,cube.mpr fun y => ?_⟩
  rw [show -f - -u = -(f-u) by abel,Pi.neg_apply,abs_neg]
  exact cube.mp he y

omit [NeZero N] in
lemma Near.weaken (hf : Near d₀ k b₀ a δ f) (h : a ≤ b) (h' : δ ≤ ε) :
    Near d₀ k b₀ b ε f := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨u,hu.weaken h,cube_bigger he h'⟩

lemma Near.act (hf : Near d₀ k b₀ a δ f) (hF : Sym F) (h : Fare F b)
    (hb : 0 < b) (hδ : 0 < δ) :
    Near d₀ k b₀ (b*a) (b*δ) (Laurel.act F f) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨_,move hu hF h hb,?_⟩
  change linear hF f - linear hF u ∈ _
  rw [←map_sub]
  exact cap hF h he hδ

omit [NeZero N] in
lemma Near.shift {I : Type} [Fintype I] [Nonempty I]
    (hf : Near d₀ k b₀ a δ f) (v : I → ZMod N) :
    Near d₀ k b₀ a δ (Model.shift v f) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨_,?_,show Model.shift v f - Model.shift v u ∈ _ from by rw [←map_sub]; exact cube_shift v he⟩
  rw [←one_mul a]
  refine through hu _ zero_le_one ?_
  intro g hg
  obtain ⟨α,ha,hb,w,hw,rfl⟩ := read_unit hg
  rw [shift_cross]
  exact Blend.one (row_unit ha hb (cube_shift v hw))

lemma Family.act (h : Family 𝒱 k V₀) (hF : ∀ᶠ x in 𝒱, Sym (U₁ x) ∧ Fare (U₁ x) b)
    (hb : 1 ≤ b) : Family 𝒱 k (fun x => Laurel.act (U₁ x) (V₀ x)) := by
  have hp := zero_lt_one.trans_le hb
  filter_upwards [h] with r hr
  obtain ⟨b₀,hb₀,a,ha,hh⟩ := hr
  refine ⟨b₀,hb₀,b*a,one_le_mul_of_one_le_of_one_le hb ha,fun δ hδ => ?_⟩
  filter_upwards [hh _ (div_pos hδ hp),hF] with x hx hv
  exact (hx.act hv.1 hv.2 hp (div_pos hδ hp)).weaken le_rfl (mul_div_cancel₀ _ hp.ne').le

end
end Linnik2.Finch.Pecan

end

/- PecanProduct -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

lemma extend (hf : Blend U₀ a f) (hb : 0 ≤ b)
    (he : ∀ u ∈ U₀, |pair z u| ≤ b) : |pair z f| ≤ a*b := by
  simpa only [mul_one] using hf.linear (g:=1) hb (z:=z)
    (fun u hu => by simpa only [mul_one] using he u hu)

lemma expense (hF : Sym F) (hG : Sym G) (hδ : 0 ≤ δ)
    (hh : Check N d₀ k b₀ z F G δ)
    (hf : Blend (Base N d₀ k b₀) a f) (hg : Blend (Base N d₀ k b₀) b g) :
    |test z f g F G| ≤ a*(b*δ) := by
  rw [test_back hF]
  refine extend hf (mul_nonneg hg.nn hδ) ?_
  intro u hu
  rw [←test_back hF,Elm.swap,test_back hG]
  refine extend hg hδ ?_
  intro v hv
  rw [←test_back hG,Elm.swap]
  exact hh _ hu _ hv

omit [NeZero N] in
lemma full_cube [NeZero (span d₀ N)] (hf : Blend (Base N d₀ k b₀) a f) :
    f ∈ Cube (ZMod N) a := by
  induction hf with
  | one h => exact row_cap h
  | zero => exact cube_zero le_rfl
  | scalar c _ ih =>
    refine cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (cube.mp ih x) (abs_nonneg _)
  | plus _ _ ih jh => exact cube_add ih jh
  | weaken _ h ih => exact cube_bigger ih h

omit [NeZero N] in
lemma Near.cube [NeZero (span d₀ N)] (hf : Near d₀ k b₀ a δ f) :
    f ∈ Cube (ZMod N) (δ+a) := by
  obtain ⟨u,hu,he⟩ := hf
  simpa only [sub_add_cancel] using cube_add he (full_cube hu)

omit [NeZero N] in
lemma product_sup {u v : ZMod N → ℝ} (hf : f-u ∈ Cube (ZMod N) δ)
    (hg : g-v ∈ Cube (ZMod N) δ) (hu : u ∈ Cube (ZMod N) a) (hv : v ∈ Cube (ZMod N) a) :
    f*g-u*v ∈ Cube (ZMod N) (δ*(δ+a)+a*δ) := by
  have h : g ∈ Cube (ZMod N) (δ+a) := by simpa only [sub_add_cancel] using cube_add hg hv
  rw [show f*g-u*v = (f-u)*g+u*(g-v) by ring]
  exact cube_add (cube_mult hf h) (cube_mult hu hg)

end
end Linnik2.Finch.Pecan

end

/- PecanCost -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

def chargeError (a b δ : ℝ) := 3*((b*δ)*(b*δ+b*a)+b*a*(b*δ))

lemma pick (a b : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ chargeError a b δ ≤ ε := by
  obtain ⟨δ,hδ,_,h⟩ := tiny_continuous (f:=chargeError a b) (by unfold chargeError; fun_prop)
    (by simp [chargeError]) he
  exact ⟨_,hδ,h⟩

lemma Near.price [NeZero (span d₀ N)] (hf : Near d₀ k b₀ a δ f)
    (hg : Near d₀ k b₀ a δ g) (ha : 0 < a) (hδ : 0 < δ)
    (hF : Sym F) (hG : Sym G) (hp : Fare F b) (hq : Fare G b)
    (hz : Model.mass z ≤ 3) (hh : Check N d₀ k b₀ z F G c) (hc : 0 ≤ c) :
    |test z f g F G| ≤ a*(a*c)+chargeError a b δ := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨v,hv,hg⟩ := hg
  have hf' : Laurel.act F f - Laurel.act F u ∈ Cube (ZMod N) (b*δ) := by
    change linear hF f - linear hF u ∈ _
    rw [←map_sub]
    exact cap hF hp hf hδ
  have hg' : Laurel.act G g - Laurel.act G v ∈ Cube (ZMod N) (b*δ) := by
    change linear hG g - linear hG v ∈ _
    rw [←map_sub]
    exact cap hG hq hg hδ
  have h := product_sup hf' hg' (cap hF hp (full_cube hu) ha) (cap hG hq (full_cube hv) ha)
  exact (price_sup hz (Model.cube.mp h)).trans (add_le_add (expense hF hG hc hh hu hv) le_rfl)

def Plain (N d₀ k b₀ : ℕ) [NeZero N] (z : ZMod N → ℝ) (c : ℝ) :=
  ∀ f ∈ Base N d₀ k b₀, ∀ g ∈ Base N d₀ k b₀, |pair z (f*g)| ≤ c

lemma Near.plain [NeZero (span d₀ N)] (hf : Near d₀ k b₀ a δ f)
    (hg : Near d₀ k b₀ a δ g) (hz : Model.mass z ≤ 3)
    (hh : Plain N d₀ k b₀ z c) (hc : 0 ≤ c) :
    |pair z (f*g)| ≤ a*(a*c)+chargeError a 1 δ := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨v,hv,hg⟩ := hg
  rw [chargeError,one_mul,one_mul]
  have h := product_sup hf hg (full_cube hu) (full_cube hv)
  exact (price_sup hz (Model.cube.mp h)).trans (add_le_add (hu.bilinear hv hc hh) le_rfl)

end
end Linnik2.Finch.Pecan

end

/- PecanBack -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}

lemma mask_mass (hz : Model.mass z ≤ 3) (hχ : χ ∈ Cube (ZMod N) 1) :
    Model.mass (χ*z) ≤ 3 := (mass_product hχ hz).trans_eq (one_mul _)

lemma shift_mass [Nonempty I] (v : I → ZMod N) (z : ZMod N → ℝ) :
    Model.mass (shift v z) ≤ Model.mass z := by
  simp only [Model.mass,shift_at]
  refine (expect_le_expect fun x _ => abs_expect_le _ _).trans_eq ?_
  rw [expect_comm]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=I)) (𝔼 x, |z x|)]
  exact expect_congr rfl fun i _ => mean_shift (v i) (fun x => |z x|)

lemma flat (f : ZMod N → ℝ) : act 1 f = f := by
  apply Laurel.ext_coeff
  intro x
  rw [Laurel.coeff_act (show Sym (1 : ZMod N → ℝ) from fun _ => rfl),Pi.one_apply,
    Complex.ofReal_one,one_mul]

lemma flat_price : Mild 0 (1 : ZMod N → ℝ) := by
  refine ⟨fun _ => rfl,(Fare.rule N).mono ((Fare.rule N).nn zero_le_one) ?_,fun _ => abs_one.le⟩
  exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma plain_lift [NeZero (span d₀ N)] [NeZero (span r₀.factorial N)]
    (h : Finer N d₀ r₀ k b₀ 0 δ) (hz : Model.mass z ≤ 3)
    (hp : Plain N r₀.factorial k (b₀*2^r₀.factorial) z a) :
    Plain N d₀ k b₀ z (a+δ+δ) := by
  have ht : Check N r₀.factorial k (b₀*2^r₀.factorial) (1*z) 1 1 a := by
    simpa only [Check,Elm.test,one_mul,flat,Plain,Base] using hp
  have h' := h.both (χ:=1) hz (Model.cube.mpr fun _ => abs_one.le) flat_price flat_price ht
  simpa only [Check,Elm.test,one_mul,flat,Plain,Base] using h'

end
end Linnik2.Finch.Pecan

end

/- PecanExchange -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

omit [NeZero N] in
lemma ray_move (h₀ : ℕ) (hv : Invariant (wheel D) χ) (f : ZMod N → ℝ) :
    shift (ray N D h₀) (colorInput χ (fun _ : Fin 1 => h₀) f) =
      χ*shift (ray N D h₀) f := by
  funext x
  have h := multicolor (dvd_refl _) hv (fun _ : Fin 1 => h₀) f x
  change strideTest N D 1 h₀ _ x = χ x * strideTest N D 1 h₀ f x at h
  rw [ray_one,ray_one] at h
  exact h

lemma ray_rel (h₀ : ℕ) (hv : Invariant (wheel D) χ) (f : ZMod N → ℝ) :
    pair (χ*z) (shift (ray N D h₀) f) =
      pair z (shift (ray N D h₀) (colorInput χ (fun _ : Fin 1 => h₀) 1*f)) := by
  have he : colorInput χ (fun _ : Fin 1 => h₀) 1 * f =
      colorInput χ (fun _ : Fin 1 => h₀) f :=
    funext fun _ => by simp only [Pi.mul_apply,colorInput,Pi.one_apply,mul_one]
  rw [he,ray_move _ hv]
  exact expect_congr rfl fun _ _ => by simp only [Pi.mul_apply];ring

omit [NeZero N] in
lemma input_shift (h₀ : ℕ) (hv : Invariant (wheel D) χ) (hχ : χ ∈ Cube (ZMod N) 1) :
    colorInput χ (fun _ : Fin 1 => h₀) 1 ∈ Cube (ZMod N) 1 ∧
    Invariant (wheel D) (colorInput χ (fun _ : Fin 1 => h₀) 1) := by
  refine ⟨Model.cube.mpr (colorInput_bound _ (Model.cube.mp hχ) (fun _ => abs_one.le)),?_⟩
  intro x y
  simp only [colorInput,Pi.one_apply,add_sub_right_comm x,hv _ y]

theorem swap_outer [Nonempty I] [DecidableEq I] (P₀ : Acorn.Net)
    (hA : Serves (Bool × I) P₀.narrow) (r₀ : ℕ) (hh : 0 < h₀)
    (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hu : 2*exponent (Vertex Unit) < k) (b₀ : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel r₀.factorial) χ →
    ∀ f ∈ row I (wheel n.factorial*N) r₀.factorial k b₀,
      |pair (χ*(P₀.wide n N-omegaW n.factorial)) (shift (ray _ r₀.factorial h₀) f)| ≤ ε := by
  filter_upwards [P₀.exchange hA (Nat.factorial_pos r₀) hh hk hu he,
    eventually_ge_atTop b₀,eventually_ge_atTop r₀] with n hn hn' hm
  filter_upwards [hn] with N hN
  rintro _ χ hχ hv _ ⟨a,ha,hb,u,hu,rfl⟩
  rw [ray_rel h₀ hv]
  obtain ⟨hc,hi⟩ := input_shift h₀ hv hχ
  exact hN _ ha (fun i j => (hb i j).trans hn') _ hu _ hc (inv_widen (wheel_chain hm) hi)

end
end Linnik2.Finch.Pecan

end

/- PecanLine -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

def Simple (N d₀ k b₀ : ℕ) [NeZero N] (z : ZMod N → ℝ) (c : ℝ) :=
  ∀ f ∈ Base N d₀ k b₀, |pair z f| ≤ c

theorem line_price (P₀ : Acorn.Net) (hd : 0 < d₀) (hr : d₀ ∣ r₀.factorial)
    (hk : Depth k) (b₀ : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel r₀.factorial) χ →
      Simple (wheel n.factorial*N) d₀ (k+1) b₀ (χ*(P₀.wide n N-omegaW n.factorial)) ε := by
  let b := b₀*2^r₀.factorial
  have hm := (eventually_all_finset (Icc 1 b)).mpr fun h hh =>
    swap_outer P₀ P₀.two r₀ (mem_Icc.mp hh).1 hk.2.1 hk.2.2 b (half_pos he)
  filter_upwards [hm,P₀.budget] with n hn hb
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [(eventually_all_finset _).mpr hn,hb,hdil.eventually
    (finer_late hd hr (k+1) b₀ 0 (half_pos he))] with N hN hz hu
  intro _ χ hχ hv
  have ha := (mask_mass hz hχ).trans
    (show (3:ℝ) ≤ Elm.charge 0*(Elm.charge 0*3) by norm_num [Elm.charge,ScreenOp.height])
  rw [←add_halves ε]
  refine hu _ ha (ε/2) ?_
  intro f hf
  obtain ⟨a,h₁,h₂,g,hg,rfl⟩ := read_unit hf
  change |pair _ (fullTest _ _ a g)| ≤ _
  rw [full_head]
  exact hN _ (mem_Icc.mpr ⟨h₁ 0,h₂ 0⟩) χ hχ hv _
    (row_unit (fun j : Fin k => h₁ j.succ) (fun j => h₂ j.succ) hg)

lemma Near.simple (hf : Near d₀ k b₀ a δ f) (hz : Model.mass z ≤ 3)
    (hh : Simple N d₀ k b₀ z c) (hc : 0 ≤ c) :
    |pair z f| ≤ a*c+3*δ := by
  obtain ⟨u,hu,hf⟩ := hf
  exact (price_sup hz (Model.cube.mp hf)).trans (add_le_add (extend hu hc hh) le_rfl)

end
end Linnik2.Finch.Pecan

end

/- PecanLift -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

theorem outer_price (P₀ : Acorn.Net) (hd : 0 < d₀) (hr : d₀ ∣ r₀.factorial)
    (hh : 0 < h₀) (hk : Depth k) (b₀ : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel r₀.factorial) χ →
      Plain (wheel n.factorial*N) d₀ k b₀ (shift (-(ray _ r₀.factorial h₀))
        (χ*(P₀.wide n N-omegaW n.factorial))) ε := by
  have hp := Nat.factorial_pos r₀
  have hδ := half_pos (half_pos he)
  filter_upwards [swap_outer P₀ P₀.four r₀ hh hk.1 hk.2.2
    (b₀*2^r₀.factorial) (half_pos he),P₀.budget] with n hn hb
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hb,hdil.eventually ((span_grows hd).eventually_ge_atTop 1),
    hdil.eventually ((span_grows hp).eventually_ge_atTop 1),
    hdil.eventually (finer_late hd hr k b₀ 0 hδ)] with N hN hz hd' hp' hu
  intro _ χ hχ hv
  let : NeZero (span d₀ (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (span r₀.factorial (wheel n.factorial*N)) := ⟨by omega⟩
  have ha := (shift_mass (-(ray _ r₀.factorial h₀)) _).trans (mask_mass hz hχ)
  have heq : ε/2+ε/2/2+ε/2/2=ε := by ring
  rw [←heq]
  refine plain_lift hu ha ?_
  intro f hf g hg
  rw [pair_symm,←pair_adj]
  exact hN χ hχ hv _ (row_pair hf hg)

end
end Linnik2.Finch.Pecan

end

/- PecanWheel -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

lemma Plain.shifted [Nonempty I] (h : Plain N d₀ k b₀ z a) (v : I → ZMod N) :
    Plain N d₀ k b₀ (shift (-v) z) a := by
  intro f hf g hg
  rw [pair_symm,←pair_adj]
  simp only [Model.pair,shift_at,Pi.mul_apply,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun i _ => ?_)
  exact h _ (row_stable Unit _ _ _ _ _ hf (v i)) _ (row_stable Unit _ _ _ _ _ hg (v i))

lemma mirrored_plain (h : Mirrored (Bool × Unit) d₀ k m z a) (hb : b₀ ≤ m)
    (hχ : χ ∈ Cube (ZMod N) 1) (hv : Invariant (wheel m.factorial) χ) :
    Plain N d₀ k b₀ (χ*z) a := by
  intro f hf g hg
  rw [show pair (χ*z) (f*g) = pair z (χ*(f*g)) from
    expect_congr rfl fun _ _ => by simp only [Pi.mul_apply];ring]
  obtain ⟨α,h₁,h₂,u,hu,he⟩ := row_pair hf hg
  rw [he]
  exact h (fun _ => false) _ h₁ (fun i j => (h₂ i j).trans hb) _ hu _ hχ hv

lemma wheel_mass (hn : wheel n.factorial ∣ N) (hm : wheel m.factorial ∣ N) :
    Model.mass (wheelRaw n N - wheelRaw m N) ≤ 3 := by
  have h : (𝔼 x, (wheelRaw n N x+wheelRaw m N x)) ≤ 3 := by
    rw [expect_add_distrib,Half.raw_mean hn,Half.raw_mean hm]
    norm_num
  refine (expect_le_expect fun x _ => ?_).trans h
  rw [Pi.sub_apply]
  exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg (Half.raw_nn ..),abs_of_nonneg (Half.raw_nn ..)])

end
end Linnik2.Finch.Pecan

end

/- PecanRead -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

abbrev drum (N D : ℕ) (i : Fin D) := ray N D (1*2^i.val)

structure Read (d₀ k b₀ D i : ℕ) (z : ZMod N → ℝ) (s u a b : ℝ) : Prop where
  cost : Model.mass z ≤ 3
  single : Simple N d₀ k b₀ z b
  outer : ∀ j, Plain N d₀ k b₀ (shift (-(drum N D j)) z) b
  high : ∀ p q', Path D s i p → Path D u i q' → Check N d₀ k b₀ z (p i) (q' i) a

lemma depth_up (hk : Depth k) : Depth (k+1) :=
  ⟨Nat.lt_succ_of_lt hk.1,Nat.lt_succ_of_lt hk.2.1,Nat.lt_succ_of_lt hk.2.2⟩

theorem available (P₀ : Acorn.Net) (hd : 0 < d₀) (hk : Depth k) (b₀ : ℕ)
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : 1.350732 < s+u) (ha : 0 < a) :
    ∀ᶠ i : ℕ in atTop, ∀ b : ℝ, 0 < b → ∀ r₀ : ℕ, d₀ ∣ r₀.factorial →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel r₀.factorial) χ →
      Read d₀ (k+1) b₀ r₀.factorial i (χ*(P₀.wide n N-omegaW n.factorial)) s u a b := by
  filter_upwards [Elm.transfer P₀ hd (depth_up hk) b₀ hs hu hgap ha] with i hi
  intro b hb₁ r₀ hr
  have h₀ := eventually_all.mpr fun j : Fin r₀.factorial =>
    outer_price P₀ hd hr (by positivity : 0 < 1*2^j.val) (depth_up hk) b₀ hb₁
  filter_upwards [hi _ hr,P₀.budget,line_price P₀ hd hr hk b₀ hb₁,h₀]
    with n hn hb hl hm
  filter_upwards [hn,hb,hl,eventually_all.mpr hm] with N hN h₁ h₂ h₃
  intro _ χ hχ hv
  exact ⟨mask_mass h₁ hχ,h₂ _ hχ hv,fun j => h₃ j _ hχ hv,hN _ hχ hv⟩

end
end Linnik2.Finch.Pecan

end

/- PecanData -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

structure Review (d₀ k b₀ D i : ℕ) (P Y Ω W : ZMod N → ℝ) (s u a b : ℝ) : Prop where
  nn : ∀ x, 0 ≤ P x
  upper : ∀ x, P x ≤ 3.2043*Y x
  period : Invariant (wheel D) W
  live : Model.mass (Ω-W) ≤ 3
  read : Read d₀ k b₀ D i (Y-Ω) s u a b
  wheel : Plain N d₀ k b₀ (Ω-W) b

def wide (P₀ : Acorn.Net) : FieldAt := fun x => P₀.wide x.level x.period

theorem prepared (P₀ : Acorn.Net) (o : Run g₀ (t₀+1) neutral ε)
    (hd : 0 < d₀) (hk : Depth k) (b₀ : ℕ)
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : 1.350732 < s+u) (ha : 0 < a) :
    ∀ᶠ i : ℕ in atTop, ∀ b : ℝ, 0 < b → ∀ᶠ r₀ : ℕ in atTop, ∀ᶠ x : Sample in o.models,
    ∀ χ : x.Func, χ ∈ Cube x.Space 1 → Invariant (wheel r₀.factorial) χ → (∀ y, 0 ≤ χ y) →
      Review d₀ (k+1) b₀ r₀.factorial i (χ*primeField x) (χ*wide P₀ x)
        (χ*liveWeight x) (χ*fixedWeight r₀ x) s u a b := by
  filter_upwards [available P₀ hd hk b₀ hs hu hgap ha] with i hi
  intro b hb₁
  filter_upwards [o.change_at (I:=Bool × Unit) hd (Nat.succ_pos k) hb₁,
    eventually_ge_atTop d₀,eventually_ge_atTop b₀] with r₀ h₁ hd' hb
  have hr := Nat.dvd_factorial hd hd'
  have h₂ := o.sitewise (P:=fun n N [_] => ∀ χ ∈ Cube (Dom n N) 1,
    Invariant (wheel r₀.factorial) χ →
      Read d₀ (k+1) b₀ r₀.factorial i (χ*(P₀.wide n N-omegaW n.factorial)) s u a b) (hi _ hb₁ _ hr)
  have h₃ := o.sitewise (P:=fun n N [_] => ∀ x, Half.P (wheel n.factorial*N) x ≤
    3.2043*P₀.wide n N x) (Eventually.of_forall (fun n => P₀.prime_dom n))
  filter_upwards [h₁,h₂,h₃,o.tends.eventually_ge_atTop r₀] with x hx hy hp hn
  intro χ hχ hv hχ'
  have hn' := dvd_mul_right (wheel x.level.factorial) x.period
  have hw := (wheel_chain hn).trans hn'
  refine ⟨fun y => mul_nonneg (hχ' y) (prime_nn x y),?_,
    inv_times hv (raw_inv hw),?_,?_,?_⟩
  · intro y
    rw [Pi.mul_apply,Pi.mul_apply,mul_left_comm (3.2043:ℝ)]
    exact mul_le_mul_of_nonneg_left (hp y) (hχ' y)
  · rw [←mul_sub]
    exact mask_mass (wheel_mass hn' hw) hχ
  · rw [←mul_sub]
    have h : liveWeight x = omegaW x.level.factorial (N:=x.period) := funext wheelRaw_eq
    rw [h]
    exact hy _ hχ hv
  rw [←mul_sub]
  exact mirrored_plain hx hb hχ hv

end
end Linnik2.Finch.Pecan

end

/- PecanIntensity -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

abbrev variance (D N : ℕ) [NeZero N] := Orbit.intensity N D 1

lemma sym_var (D N : ℕ) [NeZero N] : Sym (variance D N) := by
  intro x
  refine expect_congr rfl fun i _ => ?_
  have he := congrArg (fun z : ℂ => ‖z‖) (Holly.pulse_neg x i)
  simp only [pulse,Complex.norm_conj] at he
  exact congrArg (fun z : ℝ => z^2) he

lemma fare_var (D N : ℕ) [NeZero N] [NeZero D] [NeZero (span D N)] :
    Fare (variance D N) 1 :=
  Orbit.Binary.Price.of_realizes (Orbit.intensity_realizes 1)

lemma var_ok [NeZero D] (y : ZMod N) : |variance D N y| ≤ 1 := by
  rw [abs_of_nonneg (Orbit.intensity_unit 1 y).1]
  exact (Orbit.intensity_unit 1 y).2

lemma var_path [NeZero D] [NeZero (span D N)] {p : ℕ → ZMod N → ℝ}
    (hp : Path D r i p) : Path D r i (fun j => variance D N*p j) :=
  hp.mul (sym_var _ _) (fare_var _ _) var_ok

lemma path_le {p : ℕ → ZMod N → ℝ} (hp : Path D s i p) (hu : u ≤ s) :
    Path D u i p := by
  refine ⟨fun j hj => ?_,hp.step⟩
  have h := hp.shape j hj
  exact ⟨h.symm,h.price,h.safe,fun x hx => h.low x (hx.trans hu)⟩

lemma act_mul (hF : Sym F) (hG : Sym G) (f : ZMod N → ℝ) :
    act (F*G) f = act F (act G f) := by
  have h : Sym (F*G) := fun x => by simp only [Pi.mul_apply,hF x,hG x]
  apply Laurel.ext_coeff
  intro x
  rw [Laurel.coeff_act h,Laurel.coeff_act hF,Laurel.coeff_act hG,Pi.mul_apply,
    Complex.ofReal_mul,mul_assoc]

lemma coeff_avg (w : I → ZMod N → ℝ) (d : ZMod N) :
    coeff (fun x => 𝔼 i, w i x) d = 𝔼 i, coeff (w i) d := by
  simp only [coeff,expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [sum_comm,div_right_comm]

lemma act_var (D : ℕ) (f : ZMod N → ℝ) :
    act (variance D N) f = fun x =>
      𝔼 j, shift (drum N D j) (shift (-(drum N D j)) f) x := by
  apply Laurel.ext_coeff
  intro x
  rw [Laurel.coeff_act (sym_var _ _), coeff_avg
    (fun j => shift (drum N D j) (shift (-(drum N D j)) f))]
  simp only [coeff_shift,symb_neg,←mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    variance,Orbit.intensity,drum,expect_eq_sum_div_card,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_natCast,div_mul_eq_mul_div,sum_mul]

end
end Linnik2.Finch.Pecan

end

/- PecanJensen -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W : ZMod N → ℝ}

lemma pair_avg (z : ZMod N → ℝ) (w : I → ZMod N → ℝ) :
    pair z (fun x => 𝔼 i, w i x) = 𝔼 i, pair z (w i) := by
  simp only [pair,mul_expect]
  rw [expect_comm]

lemma jensen_var (D : ℕ) (hY : ∀ x, 0 ≤ Y x) (G : ZMod N → ℝ) :
    pair Y (act (variance D N) G * act (variance D N) G) ≤
      𝔼 j, pair (shift (-(drum N D j)) Y)
        (shift (-(drum N D j)) G * shift (-(drum N D j)) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  rw [act_var]
  refine le_trans (b:=pair Y (fun x => 𝔼 j, shift (a j) (g j*g j) x)) ?_ ?_
  · apply expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hY x)
    rw [Pi.mul_apply,←sq]
    apply (sq_avg (fun j => shift (a j) (g j) x)).trans
    apply expect_le_expect
    intro j _
    simpa only [shift_at,Pi.mul_apply,sq] using sq_avg (fun i => g j (x+a j i))
  rw [pair_avg Y (fun j => shift (a j) (g j*g j))]
  apply le_of_eq
  refine expect_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm]


omit [NeZero N] in
lemma inv_back (hv : Invariant (wheel D) W) (h₀ : ℕ)
    (x : ZMod N) (j : Fin (span D N)) :
    W (x+(-ray N D h₀) j) = W (x-↑(h₀*2:ℕ)) := by
  have he : ray N D h₀ j = (wheel D:ZMod N)*↑(atom D (h₀*2) j.val) + ↑(h₀*2:ℕ) := by
    simp only [ray,←Nat.cast_mul,←Nat.cast_add,atom_eq D (dvd_mul_left 2 h₀),pow_succ]
    ring
  rw [Pi.neg_apply,he,show x+ -((wheel D:ZMod N)*↑(atom D (h₀*2) j.val) + ↑(h₀*2:ℕ)) =
      x-↑(h₀*2:ℕ)+(wheel D:ZMod N)*(-↑(atom D (h₀*2) j.val)) by ring]
  exact hv _ _

omit [NeZero N] in
lemma inv_product [NeZero (span D N)] (hv : Invariant (wheel D) W) (h₀ : ℕ)
    (G : ZMod N → ℝ) : shift (-ray N D h₀) (W*G) =
    shift (-ray N D h₀) W * shift (-ray N D h₀) G := by
  funext x
  simp only [Pi.mul_apply,shift_at,inv_back hv,expect_const univ_nonempty,mul_expect]

lemma collapse_var [NeZero (span D N)] (hv : Invariant (wheel D) W) (G : ZMod N → ℝ) :
    (𝔼 j, pair (shift (-(drum N D j)) W)
      (shift (-(drum N D j)) G * shift (-(drum N D j)) G)) =
      pair W (G*act (variance D N) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  have he : pair W (G*act (variance D N) G) = pair (W*G) (act (variance D N) G) := by
    simp only [pair,Pi.mul_apply,mul_assoc]
  rw [he,act_var,pair_avg (W*G) (fun j => shift (a j) (g j))]
  refine expect_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm (g j)]
  simp only [g,a,drum,inv_product hv,pair,Pi.mul_apply,mul_assoc]

end
end Linnik2.Finch.Pecan

end

/- PecanRate -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {R : ℝ}

def total (i : ℕ) (x : ℝ) := 3*(Elm.charge i*x)

lemma charge_min (i : ℕ) : 1 ≤ Elm.charge i :=
  one_le_pow₀ (by norm_num)

lemma total_le (i : ℕ) (hx : 0 ≤ x) : x ≤ total i x := by
  have h := le_mul_of_one_le_left hx (charge_min i)
  unfold total
  linarith

structure Budget (i : ℕ) (R a b δ ε : ℝ) : Prop where
  big : 1 ≤ R
  first : 0 < a
  second : 0 < b
  rad : 0 < δ
  high : R*(R*a)+chargeError R (Elm.charge i) δ ≤ ε
  low : total i R*(total i R*b)+chargeError (total i R) 1 (total i δ) ≤ ε
  one : total i R*b+3*total i δ ≤ ε

theorem budget (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, ∃ b δ : ℝ, Budget i R a b δ ε := by
  have half : 0 < ε/2 := by positivity
  obtain ⟨a,ha,_,ha'⟩ := tiny_continuous (f:=fun a => R*(R*a))
    (by fun_prop) (by simp) half
  refine ⟨a,ha,fun i => ?_⟩
  let U := total i R
  let g := fun x => max (chargeError R (Elm.charge i) x)
    (max (U*(U*x)+chargeError U 1 (total i x)) (U*x+3*total i x))
  have hg : Continuous g := by unfold g U chargeError total; fun_prop
  obtain ⟨b,hb,_,hb'⟩ := tiny_continuous hg (by simp [g,chargeError,total]) half
  simp only [g,max_le_iff] at hb'
  obtain ⟨hi,hj,hk⟩ := hb'
  exact ⟨b,b,hR,ha,hb,hb,by linarith only [ha',hi],hj.trans (half_le_self he.le),
    hk.trans (half_le_self he.le)⟩

omit [NeZero N] in
lemma unit_near [NeZero (span d₀ N)] (hb₀ : 0 < b₀) (hR : 1 ≤ R) (hδ : 0 ≤ δ) :
    Near d₀ k b₀ R δ (1 : ZMod N → ℝ) := by
  have h := row_unit (d:=d₀) (a:=fun _ : Fin k => 1) (fun _ => Nat.one_pos)
    (fun _ => hb₀) (f:=(1 : ZMod N → ℝ)) (Model.cube.mpr fun _ => by simp)
  change shift (multiSteps N d₀ _) 1 ∈ _ at h
  rw [shift_one] at h
  exact ⟨_,(Blend.one h).weaken hR,Model.cube.mpr (fun _ => by simpa using hδ)⟩

end
end Linnik2.Finch.Pecan

end

/- PecanQuadratic -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

lemma young (hh : 0 ≤ x) (hl : x ≤ 3.2043*y) (c : ℝ) :
    2*x*c ≤ 1.2043*x + y + 2*y*c + y*(c*c) := by
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (1+c)),
    mul_nonneg hh (sq_nonneg (2.2043-c))]

lemma charge_upper (hn : ∀ x, 0 ≤ P x) (hu : ∀ x, P x ≤ 3.2043*Y x)
    (F : ZMod N → ℝ) :
    2*pair (P-Ω) F ≤ 1.2043*pair P 1 + pair Y 1 + 2*pair (Y-Ω) F + pair Y (F*F) := by
  simp only [pair,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,mul_one,mul_expect,←expect_add_distrib]
  apply expect_le_expect
  intro x _
  linarith only [young (hn x) (hu x) (F x)]

lemma pair_expand (z H B₁ : ZMod N → ℝ) :
    pair z ((H+B₁)*(H+B₁)) = pair z (H*H) + 2*pair z (H*B₁) + pair z (B₁*B₁) := by
  simp only [pair,Pi.mul_apply,Pi.add_apply,mul_expect,←expect_add_distrib]
  refine expect_congr rfl fun _ _ => ?_
  ring

def defect (W H G B₁ : ZMod N → ℝ) :=
  pair W (H*H) + 2*pair W (H*B₁) + pair W (G*B₁)

lemma combine_price {B₁ : ZMod N → ℝ}
    (hn : ∀ x, 0 ≤ P x) (hu : ∀ x, P x ≤ 3.2043*Y x)
    (ho : pair (Y-Ω) 1 ≤ ε) (hf : pair (Y-Ω) (H+B₁) ≤ ε)
    (hh : pair (Y-Ω) (H*H) ≤ ε) (hc : pair (Y-Ω) (H*B₁) ≤ 2*ε)
    (hg : pair Y (B₁*B₁) ≤ pair W (G*B₁)+2*ε)
    (hh' : pair (Ω-W) (H*H) ≤ ε) (hc' : pair (Ω-W) (H*B₁) ≤ ε) :
    2*pair (P-Ω) (H+B₁) ≤ 1.2043*pair P 1 + pair Ω 1 + defect W H G B₁ + 13*ε := by
  have h := charge_upper (Ω:=Ω) hn hu (H+B₁)
  rw [pair_expand] at h
  rw [pair_sub] at ho hh hc hh' hc'
  unfold defect
  linarith only [h,ho,hf,hh,hc,hg,hh',hc']

end
end Linnik2.Finch.Pecan

end

/- PecanExchangeRate -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]

omit [NeZero D] [NeZero (span D N)] in
lemma Budget.control (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q')
    (hz : Read d₀ k b₀ D i z s u a b) :
    |pair z (act (p i) f * act (q' i) f)| ≤ ε :=
  (hf.price hf (zero_lt_one.trans_le ht.big) ht.rad
    (hp.shape _ le_rfl).symm (hq.shape _ le_rfl).symm
    (hp.shape _ le_rfl).price (hq.shape _ le_rfl).price
    hz.cost (hz.high p q' hp hq) ht.first.le).trans ht.high

lemma Budget.cross (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q') (hu : u ≤ s)
    (hz : Read d₀ k b₀ D i z s u a b) :
    |pair z (act (p i) f * act (variance D N) (act (q' i) f - act (p i) f))| ≤ 2*ε := by
  have h := ht.control hf hp (var_path hq) hz
  have h' := ht.control hf hp (var_path (path_le hp hu)) hz
  rw [act_mul (sym_var _ _) (hq.shape _ le_rfl).symm] at h
  rw [act_mul (sym_var _ _) (hp.shape _ le_rfl).symm] at h'
  have hd : act (variance D N) (act (q' i) f - act (p i) f) =
      act (variance D N) (act (q' i) f) - act (variance D N) (act (p i) f) :=
    map_sub (linear (sym_var _ _)) _ _
  rw [hd,mul_sub,pair_symm,pair_sub,pair_symm _ z,pair_symm _ z,two_mul]
  exact (abs_sub _ _).trans (add_le_add h h')

omit [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)] in
lemma Budget.single (ht : Budget i R a b δ ε)
    (hf : Near d₀ k b₀ (total i R) (total i δ) f) (hz : Read d₀ k b₀ D i z s u a b) :
    |pair z f| ≤ ε :=
  (hf.simple hz.cost hz.single ht.second.le).trans ht.one

lemma Budget.base (ht : Budget i R a b δ ε)
    (hf : Near d₀ k b₀ (total i R) (total i δ) f)
    (hg : Near d₀ k b₀ (total i R) (total i δ) g)
    (hz : Model.mass z ≤ 3) (hh : Plain N d₀ k b₀ z b) :
    |pair z (f*g)| ≤ ε :=
  (hf.plain hg hz hh ht.second.le).trans ht.low

lemma Budget.twin (ht : Budget i R a b δ ε)
    (hg : Near d₀ k b₀ (total i R) (total i δ) G)
    (hr : Review d₀ k b₀ D i P Y Ω W s u a b) :
    pair Y (act (variance D N) G * act (variance D N) G) ≤
      pair W (G*act (variance D N) G) + 2*ε := by
  have hY (x) : 0 ≤ Y x := by linarith only [hr.nn x,hr.upper x]
  refine (jensen_var D hY G).trans ?_
  rw [←collapse_var hr.period]
  conv_rhs => rhs; rw [←expect_const (univ_nonempty (α:=Fin D)) (2*ε)]
  rw [←expect_add_distrib]
  refine expect_le_expect fun j _ => ?_
  have h := hg.shift (-drum N D j)
  have h₁ := le_of_abs_le (ht.base h h ((shift_mass _ _).trans hr.read.cost) (hr.read.outer j))
  have h₂ := le_of_abs_le (ht.base h h ((shift_mass _ _).trans hr.live)
    (hr.wheel.shifted (drum N D j)))
  rw [map_sub,pair_sub] at h₁ h₂
  linarith only [h₁,h₂]

end
end Linnik2.Finch.Pecan

end

/- PecanReceipt -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

structure Report (P Ω W H G B₁ f : ZMod N → ℝ) (ε : ℝ) : Prop where
  price : 2*pair (P-Ω) (H+B₁) ≤ 1.2043*pair P 1 + pair Ω 1 + defect W H G B₁ + 13*ε
  mass : |pair (Ω-W) 1| ≤ ε
  signal : |pair (Ω-W) (f*(H+B₁))| ≤ ε
  size : |pair (Ω-W) ((H+B₁)*(H+B₁))| ≤ ε

variable [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]

theorem Budget.report (ht : Budget i R a b δ ε) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q') (hu : u ≤ s)
    (hr : Review d₀ k b₀ D i P Y Ω W s u a b) :
    Report P Ω W (act (p i) f) (act (q' i) f - act (p i) f)
      (act (variance D N) (act (q' i) f - act (p i) f)) f ε := by
  have hP := hp.shape i le_rfl
  have hQ := hq.shape i le_rfl
  have h := hf.act hP.symm hP.price (charge_pos i) ht.rad
  have j := hf.act hQ.symm hQ.price (charge_pos i) ht.rad
  have g := j.plus h.negative
  have c := g.act (sym_var _ _) (fare_var D N) zero_lt_one
    (add_pos (mul_pos (charge_pos _) ht.rad) (mul_pos (charge_pos _) ht.rad))
  rw [one_mul,one_mul] at c
  have hx (x : ℝ) (h : 0 ≤ x) : Elm.charge i*x ≤ total i x ∧
      Elm.charge i*x+Elm.charge i*x ≤ total i x ∧
      Elm.charge i*x+(Elm.charge i*x+Elm.charge i*x) ≤ total i x := by
    have hh := mul_nonneg (charge_pos i).le h
    unfold total
    constructor
    · linarith only [hh]
    exact ⟨by linarith only [hh],by linarith only [hh]⟩
  have hr' := zero_le_one.trans ht.big
  obtain ⟨l,m,n⟩ := hx _ hr'
  obtain ⟨l',m',n'⟩ := hx _ ht.rad.le
  have one := unit_near (N:=N) (k:=k) (d₀:=d₀) hb₀
    (ht.big.trans (total_le i hr')) (ht.rad.le.trans (total_le i ht.rad.le))
  have endp := (h.plus c).weaken n n'
  have hh := h.weaken l l'
  have hc := c.weaken m m'
  have he := ht.base one one hr.live hr.wheel
  rw [one_mul] at he
  exact ⟨combine_price hr.nn hr.upper
    (le_of_abs_le (ht.single one hr.read)) (le_of_abs_le (ht.single endp hr.read))
    (le_of_abs_le (ht.control hf hp (path_le hp hu) hr.read))
    (le_of_abs_le (ht.cross hf hp hq hu hr.read)) (ht.twin (g.weaken m m') hr)
    (le_of_abs_le (ht.base hh hh hr.live hr.wheel))
    (le_of_abs_le (ht.base hh hc hr.live hr.wheel)),he,
    ht.base (hf.weaken (total_le i hr') (total_le i ht.rad.le)) endp hr.live hr.wheel,
    ht.base endp endp hr.live hr.wheel⟩

end
end Linnik2.Finch.Pecan

end

/- PecanAction -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

structure Level (D : ℕ) (F : ZMod N → ℝ) : Prop where
  even : Sym F
  fixed : ∀ {v : ZMod N}, v ∈ Orbit.ann N (wheel D) → ∀ x, F (x-v) = F x

lemma Level.lens [NeZero D] (p : Lens r s ε) (i : ℕ) : Level D (p.form i D N) :=
  ⟨p.even i,fun hv => p.fixed hv i⟩

lemma Level.unit (D N : ℕ) [NeZero N] : Level D (1 : ZMod N → ℝ) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

lemma Level.var (D N : ℕ) [NeZero N] : Level D (variance D N) :=
  ⟨sym_var D N,fun hv x => by
    simp only [variance,Orbit.intensity,Orbit.symb_twist (dvd_refl (wheel D)) hv]⟩

lemma Level.plus (h : Level D F) (g : Level D G) : Level D (F+G) :=
  ⟨fun x => by simp only [Pi.add_apply,h.even x,g.even x],
    fun hv x => by simp only [Pi.add_apply,h.fixed hv,g.fixed hv]⟩

lemma Level.sub (h : Level D F) (g : Level D G) : Level D (F-G) :=
  ⟨fun x => by simp only [Pi.sub_apply,h.even x,g.even x],
    fun hv x => by simp only [Pi.sub_apply,h.fixed hv,g.fixed hv]⟩

lemma Level.times (h : Level D F) (g : Level D G) : Level D (F*G) :=
  ⟨fun x => by simp only [Pi.mul_apply,h.even x,g.even x],
    fun hv x => by simp only [Pi.mul_apply,h.fixed hv,g.fixed hv]⟩

lemma Level.push (h : Level D F) (hw : Invariant (wheel D) W) (f : ZMod N → ℝ) :
    act F (f*W) = act F f * W := by
  apply Laurel.ext_coeff
  intro x
  rw [Laurel.coeff_act h.even,Orbit.coeff_mul,Orbit.coeff_mul,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ Orbit.ann N (wheel D)
  · rw [Laurel.coeff_act h.even,h.fixed hy,mul_left_comm]
  rw [Orbit.vanish W (wheel D) (mt Orbit.mem_ann.mpr hy) (fun z => by simpa using hw z 1),
    zero_mul,zero_mul,mul_zero]

lemma one_apply (f : ZMod N → ℝ) : act 1 f = f := by
  apply Laurel.ext_coeff
  intro x
  rw [Laurel.coeff_act (Level.unit 1 N).even,Pi.one_apply,Complex.ofReal_one,one_mul]

lemma act_plus (h : Level D F) (g : Level D G) (f : ZMod N → ℝ) :
    act (F+G) f = act F f + act G f := by
  apply Laurel.ext_coeff
  intro x
  rw [Laurel.coeff_act (h.plus g).even,coeff_add,Laurel.coeff_act h.even,
    Laurel.coeff_act g.even,Pi.add_apply,Complex.ofReal_add,add_mul]

end
end Linnik2.Finch.Pecan

end

/- PecanSpectrum -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

def veil (W : ZMod N → ℝ) := fun x => √(W x)

def spectrum (W f : ZMod N → ℝ) (x : ZMod N) := ‖coeff (f*veil W) x‖^2

lemma spec_nn (W f : ZMod N → ℝ) (x : ZMod N) : 0 ≤ spectrum W f x := sq_nonneg _

lemma veil_pair (hw : ∀ x, 0 ≤ W x) (f g : ZMod N → ℝ) :
    pair W (f*g) = pair (f*veil W) (g*veil W) := by
  refine expect_congr rfl fun x _ => ?_
  simp only [veil,Pi.mul_apply]
  rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (hw x),mul_comm]

lemma spectral (h : Level D F) (j : Level D G) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    pair W (act F f * act G f) = ∑ x, F x * G x * spectrum W f x := by
  have hv : Invariant (wheel D) (veil W) := fun x y => congrArg Real.sqrt (hp x y)
  rw [veil_pair hw,←h.push hv,←j.push hv]
  apply Complex.ofReal_injective
  rw [parseval,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Laurel.coeff_act h.even,Laurel.coeff_act j.even,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,spectrum,←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  ring

lemma wsize_pair (W f : ZMod N → ℝ) : wsize W f = pair W (f*f) := by
  simp only [wsize,pair,Pi.mul_apply,sq]

lemma sum_spec (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    ∑ x, spectrum W f x = wsize W f := by
  rw [wsize_pair,veil_pair hw,pair_self,parseval_size]
  rfl

lemma Level.contract (h : Level D F) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (f : ZMod N → ℝ) :
    wsize W (act F f) ≤ wsize W f := by
  rw [wsize_pair,spectral h h hp hw,←sum_spec hw]
  refine sum_le_sum fun x _ => mul_le_of_le_one_left (spec_nn ..) ?_
  exact (mul_le_of_le_one_left (hf x).1 (hf x).2).trans (hf x).2

end
end Linnik2.Finch.Pecan

end

/- PecanFuse -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

def fuse (D : ℕ) (F G : ZMod N → ℝ) := F + variance D N * (G-F)

lemma Level.fuse (hf : Level D F) (hg : Level D G) : Level D (Pecan.fuse D F G) :=
  hf.plus ((Level.var D N).times (hg.sub hf))

lemma fuse_val [NeZero D] (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x, G x ∈ Set.Icc (0:ℝ) 1) (x : ZMod N) :
    fuse D F G x ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 ≤ variance D N x ∧ variance D N x ≤ 1 := Orbit.intensity_unit 1 x
  simp only [fuse,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h.2) (hf x).1,mul_nonneg h.1 (hg x).1]
  linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (hf x).2),
    mul_nonneg h.1 (sub_nonneg.mpr (hg x).2)]

lemma fuse_pay [NeZero D] [NeZero (span D N)] (hf : Fare F b) (hg : Fare G b) :
    Fare (fuse D F G) (b+1*(b+b)) :=
  (Fare.rule N).add hf ((Fare.rule N).mul (fare_var D N) ((Fare.rule N).sub hg hf))

lemma fuse_eq (hf : Level D F) (hg : Level D G) (f : ZMod N → ℝ) :
    act (fuse D F G) f = act F f + act (variance D N) (act G f - act F f) := by
  rw [fuse,act_plus hf ((Level.var D N).times (hg.sub hf)),
    act_mul (sym_var _ _) (hg.sub hf).even,act_sub hg.even hf.even]

def joint (D : ℕ) (F G : ZMod N → ℝ) (x : ZMod N) :=
  (1-variance D N x)*(2*F x-F x^2) + variance D N x*(2*G x-G x^2)

def trace (W f F : ZMod N → ℝ) := ∑ x, F x*spectrum W f x

lemma trace_eq (hf : Level D F) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    trace W f F = pair W (f * act F f) := by
  simpa only [one_apply,Pi.one_apply,one_mul,trace] using
    (spectral (Level.unit D N) hf hp hw f).symm

lemma joint_eq (hf : Level D F) (hg : Level D G) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    trace W f (joint D F G) =
      2*pair W (f * act (fuse D F G) f) -
        defect W (act F f) (act G f - act F f)
          (act (variance D N) (act G f - act F f)) := by
  let hV := Level.var D N
  have hU := hV.times (hg.sub hf)
  rw [←trace_eq (hf.fuse hg) hp hw,defect,←act_sub hg.even hf.even,
    ←act_mul hV.even (hg.sub hf).even,spectral hf hf hp hw,
    spectral hf hU hp hw,spectral (hg.sub hf) hU hp hw]
  simp only [trace,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [joint,fuse,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

end
end Linnik2.Finch.Pecan

end

/- PecanBound -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

lemma Report.bound {B₁ : ZMod N → ℝ} (h : Report P Ω W H G B₁ f ε)
    (hn : ∀ x, 0 ≤ Ω x) (hp : pair P 1 ≤ R+ε) (hΩ : pair Ω 1 ≤ R)
    (hr : |pair ((P-Ω)-Ω*z) (H+B₁)| ≤ ε)
    (hc : wsize Ω (z-f) ≤ δ) (hs : wsize W (H+B₁) ≤ 6)
    (he : ε ≤ 1) (hd : √(δ*7) ≤ ε) :
    2*pair W (f*(H+B₁)) - defect W H G B₁ ≤ 2.2043*R + 21*ε := by
  have ht := h.size
  rw [pair_sub,←wsize_pair,←wsize_pair] at ht
  have h₀ : wsize Ω (H+B₁) ≤ 7 := by linarith only [he,hs,le_of_abs_le ht]
  have h₁ := (weighted_cs hn hc h₀).trans hd
  rw [mul_sub,pair_sub] at h₁
  rw [pair_sub] at hr
  have hf := h.signal
  rw [pair_sub,show pair Ω (f*(H+B₁)) = pair (Ω*f) (H+B₁) by
    simp only [pair,Pi.mul_apply,mul_assoc] ] at hf
  have hε := (abs_nonneg _).trans hr
  linarith only [h.price,hp,hΩ,(abs_le.mp hr).1,(abs_le.mp h₁).1,(abs_le.mp hf).1,hε]

theorem charge_trace [NeZero D] (p : Level D F) (q' : Level D G)
    (hp : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (hq : ∀ x, G x ∈ Set.Icc (0:ℝ) 1)
    (hW : Invariant (wheel D) W) (hw : ∀ x, 0 ≤ W x)
    (h : Report P Ω W (act F f) (act G f - act F f)
      (act (variance D N) (act G f - act F f)) f ε)
    (hn : ∀ x, 0 ≤ Ω x) (hP : pair P 1 ≤ R+ε) (hΩ : pair Ω 1 ≤ R)
    (hr : |pair ((P-Ω)-Ω*z) (act (fuse D F G) f)| ≤ ε)
    (hc : wsize Ω (z-f) ≤ δ) (hs : wsize W f ≤ 6)
    (he : ε ≤ 1) (hd : √(δ*7) ≤ ε) :
    trace W f (joint D F G) ≤ 2.2043*R + 21*ε := by
  have ht := ((p.fuse q').contract hW hw (fuse_val hp hq) f).trans hs
  rw [joint_eq p q' hW hw]
  rw [fuse_eq p q'] at hr ht ⊢
  exact h.bound hn hP hΩ hr hc ht he hd

end
end Linnik2.Finch.Pecan

end

/- PecanColors -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}

omit [NeZero N] in
lemma array_nn (s : Finset (ZMod M₀)ˣ) (x : ZMod N) : 0 ≤ arrayPaint s x := by
  rcases arrayPaint_values s x with h|h <;> simp [h]

lemma sum_masks (s : Finset (ZMod M₀)ˣ) (W g : ZMod N → ℝ) :
    (∑ l ∈ s, pair (color l*W) g) = (M₀.totient:ℝ)*pair (arrayPaint s*W) g := by
  simp only [pair,←expect_sum_comm,mul_expect]
  refine expect_congr rfl fun y _ => ?_
  simp only [Pi.mul_apply,color,arrayPaint,←sum_mul,←mul_sum,mul_assoc]

lemma Level.joint (h : Level D F) (j : Level D G) :
    Level D (Pecan.joint D F G) := by
  have k := Level.var D N
  exact ⟨fun x => by simp only [Pecan.joint,h.even x,j.even x,k.even x],
    fun hv x => by simp only [Pecan.joint,h.fixed hv,j.fixed hv,k.fixed hv]⟩

lemma sum_trace (h : Level D F) (hw : M₀ ∣ wheel D)
    (hn : wheel D ∣ N) (hp : Invariant (wheel D) W)
    (hW : ∀ x, 0 ≤ W x) (s : Finset (ZMod M₀)ˣ) (f : ZMod N → ℝ) :
    (∑ l ∈ s, trace (color l*W) f F) =
      (M₀.totient:ℝ)*trace (arrayPaint s*W) f F := by
  have hi : Invariant (wheel D) (arrayPaint s : ZMod N → ℝ) :=
    inv_widen hw fun _ _ => sum_congr rfl (fun l _ => paint_inv l (hw.trans hn) _ _)
  rw [trace_eq h (inv_times hi hp) (fun x => mul_nonneg (array_nn s x) (hW x)),
    ←sum_masks]
  refine sum_congr rfl fun l _ => trace_eq h
    (inv_times (inv_widen hw (color_inv l (hw.trans hn))) hp)
      (fun x => mul_nonneg (color_nn l x) (hW x)) _

def portionSize [NeZero M₀] (s : Finset (ZMod M₀)ˣ) := (s.card:ℝ)/M₀.totient

lemma residue_take [NeZero M₀] (s : Finset (ZMod M₀)ˣ) :
    M₀.totient*portionSize s = (s.card:ℝ) :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M₀)).ne')

lemma partial_trace [NeZero M₀] (h : Level D F) (hw : M₀ ∣ wheel D)
    (hn : wheel D ∣ N) (hp : Invariant (wheel D) W)
    (hW : ∀ x, 0 ≤ W x)
    (hh : ∀ s : Finset (ZMod M₀)ˣ, trace (arrayPaint s*W) f F ≤ R*portionSize s + ε) :
    ∃ e : (ZMod M₀)ˣ → ℝ, SmallError ε e ∧
      ∀ l, trace (color l*W) f F ≤ R + e l := by
  let g := fun l : (ZMod M₀)ˣ => trace (color l*W) f F - R
  let s := univ.filter fun l => 0 < g l
  refine ⟨fun l => max (g l) 0,⟨fun l => le_max_right ..,?_⟩,
    fun l => by linarith only [show trace (color l*W) f F - R ≤ max (g l) 0 from le_max_left ..]⟩
  have he : ∑ l, max (g l) 0 = ∑ l ∈ s, g l := by
    unfold s
    rw [sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split
    · exact max_eq_left (by assumption : 0 < g l).le
    exact max_eq_right (le_of_not_gt (by assumption))
  rw [he]
  unfold g
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_trace h hw hn hp hW,←residue_take s]
  linarith only [mul_le_mul_of_nonneg_left (hh s) (Nat.cast_nonneg M₀.totient (α:=ℝ))]

end
end Linnik2.Finch.Pecan

end

/- PecanCount -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}

variable [NeZero M₀]

lemma live_portion {x : Sample} (hw : M₀ ∣ wheel x.level.factorial) (s : Finset (ZMod M₀)ˣ) :
    pair (arrayPaint s * liveWeight x) 1 = portionSize s := by
  have ht : 0 < (M₀.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  apply mul_left_cancel₀ ht.ne'
  rw [←sum_masks,residue_take]
  have h (l : (ZMod M₀)ˣ) : pair (color l*liveWeight x) 1 = 1 := by
    simp only [pair,Pi.mul_apply,Pi.one_apply,mul_one]
    rw [show liveWeight x = omegaW x.level.factorial (N:=x.period) from funext wheelRaw_eq]
    exact mass_unit hw l
  simp only [h,sum_const,nsmul_eq_mul,mul_one]

lemma portion_upper (o : Run g₀ (t₀+1) neutral ε) (hη : 0 < η) :
    ∀ᶠ x in o.models, ∀ s : Finset (ZMod M₀)ˣ,
      pair (arrayPaint s*primeField x) 1 ≤ portionSize s + η := by
  have ht : 0 < (M₀.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  filter_upwards [eventually_all.mpr (fun l : (ZMod M₀)ˣ =>
    o.space_tends.eventually (Half.colored_PNT l hη))] with x hx
  intro s
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,residue_take,←sum_masks]
  have h (l : (ZMod M₀)ˣ) : pair (color l*primeField x) 1 ≤ 1+η := by
    simp only [pair,Pi.mul_apply,Pi.one_apply,mul_one]
    exact sub_le_iff_le_add'.mp (le_of_abs_le (hx l))
  refine (sum_le_sum (s:=s) (fun l _ => h l)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_add,mul_one]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ hη.le
  exact Nat.cast_le.mpr (by simpa only [ZMod.card_units_eq_totient] using card_le_univ s)

lemma read_portion (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hs : Represents 𝒱 (k+1) (primeField-liveWeight) totalResidue)
    (hw : M₀ ∣ wheel r₀.factorial) (hV : StableBound 𝒱 (k+1) V₀) (hη : 0 < η) :
    ∀ᶠ x in 𝒱, ∀ s : Finset (ZMod M₀)ˣ,
      |pair (arrayPaint s*primeField x-arrayPaint s*liveWeight x -
        (arrayPaint s*liveWeight x)*totalResidue x) (V₀ x)| ≤ η := by
  apply eventually_all.mpr
  intro s
  let X : FieldAt := fun _ => arrayPaint s
  have hh : ∀ᶠ x in 𝒱, X x ∈ Cube x.Space 1 ∧ Invariant (wheel r₀.factorial) (X x) := by
    filter_upwards [(o.tends.eventually_ge_atTop r₀).filter_mono hv] with x hx
    have h := arrayPaint_sheet (x:=x) hw ((wheel_chain hx).trans (dvd_mul_right _ _)) s
    exact ⟨h.small,h.period⟩
  filter_upwards [hs.reads _ (hV.cover zero_lt_one hh) _ hη] with x hx
  refine le_trans (le_of_eq (congrArg abs ?_)) hx
  refine expect_congr rfl fun y _ => ?_
  simp only [X,Pi.mul_apply,Pi.sub_apply]
  ring

end
end Linnik2.Finch.Pecan

end

/- PecanArea -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}

lemma shave (s : Finset (ZMod M₀)ˣ) (f : ZMod N → ℝ) :
    wsize (arrayPaint s*W) f = wsize W (arrayPaint s*f) := by
  refine expect_congr rfl fun y _ => ?_
  rcases arrayPaint_values s y with e|e <;> simp [e]

lemma coat_size [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) :
    ∀ᶠ j in ℱ, ∀ᶠ r₀ : ℕ in atTop, ∀ᶠ x in 𝒱,
      ∀ χ, Sheet r₀ x χ → wsize (fixedWeight r₀ x) (χ*A₁ j x) ≤ 6 := by
  filter_upwards [(h.offset hv).sheets hv (Nat.succ_pos k) zero_lt_one] with j hj
  filter_upwards [hj] with r hr
  filter_upwards [hr,o₀.total_energy.filter_mono hv] with x hx he
  intro χ hχ
  exact sub_le_iff_le_add'.mp (le_of_abs_le (hx χ hχ)) |>.trans
    (by linarith only [(hχ.contract _).trans he])

structure Area (D M₀ : ℕ) [NeZero M₀] (P Ω W f z : ZMod N → ℝ) (δ η : ℝ) : Prop where
  hw : M₀ ∣ wheel D
  hn : wheel D ∣ N
  inv : Invariant (wheel D) W
  wpos : ∀ x, 0 ≤ W x
  opos : ∀ x, 0 ≤ Ω x
  cap : ∀ s : Finset (ZMod M₀)ˣ, pair (arrayPaint s*P) 1 ≤ portionSize s + η
  value : ∀ s : Finset (ZMod M₀)ˣ, pair (arrayPaint s*Ω) 1 ≤ portionSize s
  close : ∀ s : Finset (ZMod M₀)ˣ, wsize (arrayPaint s*Ω) (z-f) ≤ δ
  energy : ∀ s : Finset (ZMod M₀)ˣ, wsize (arrayPaint s*W) f ≤ 6

lemma area [NeZero M₀] (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hw : M₀ ∣ wheel r₀.factorial) (hη : 0 < η)
    (hc : ∀ᶠ x in 𝒱, wsize (liveWeight x) (totalResidue x-V₀ x) ≤ δ)
    (hs : ∀ᶠ x in 𝒱, ∀ χ, Sheet r₀ x χ → wsize (fixedWeight r₀ x) (χ*V₀ x) ≤ 6) :
    ∀ᶠ x in 𝒱, Area r₀.factorial M₀ (primeField x) (liveWeight x) (fixedWeight r₀ x)
      (V₀ x) (totalResidue x) δ η := by
  filter_upwards [hc,hs,(o.tends.eventually_ge_atTop r₀).filter_mono hv,
    (portion_upper (M₀:=M₀) o hη).filter_mono hv] with x hx hy hn hp
  have hz := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  refine ⟨hw,hz,raw_inv hz,fun y => raw_nn _ _ y,live_nn x,hp,
    fun s => (live_portion (hw.trans (wheel_chain hn)) s).le,fun s => ?_,fun s => ?_⟩
  · rw [shave]
    exact ((arrayPaint_sheet (x:=x) hw hz s).contract _).trans hx
  rw [shave]
  exact hy _ (arrayPaint_sheet (x:=x) hw hz s)

end
end Linnik2.Finch.Pecan

end

/- PecanSettle -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}

variable [NeZero M₀]

def Enough (M₀ : ℕ) [NeZero M₀] (W f F : ZMod N → ℝ) (R ε : ℝ) :=
  ∃ e : (ZMod M₀)ˣ → ℝ, SmallError ε e ∧
    ∀ l, trace (color l*W) f F ≤ R + e l

def Listens (M₀ : ℕ) [NeZero M₀] (P Ω z u : ZMod N → ℝ) (ε : ℝ) :=
  ∀ s : Finset (ZMod M₀)ˣ,
    |pair (arrayPaint s*P-arrayPaint s*Ω - (arrayPaint s*Ω)*z) u| ≤ ε

theorem settle [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]
    (hu : u ≤ s) (he : ε ≤ 1) (hd : √(δ*7) ≤ ε)
    (hb : Budget i R a b η ε) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R η f) (hp : Path D s i p) (hq : Path D u i q')
    (hF : Level D (p i)) (hG : Level D (q' i))
    (hp' : ∀ x, p i x ∈ Set.Icc (0:ℝ) 1) (hq' : ∀ x, q' i x ∈ Set.Icc (0:ℝ) 1)
    (hh : Area D M₀ P Ω W f z δ ε)
    (hr : ∀ χ : ZMod N → ℝ, χ ∈ Cube (ZMod N) 1 → Invariant (wheel D) χ → (∀ y, 0 ≤ χ y) →
      Review d₀ k b₀ D i (χ*P) (χ*Y) (χ*Ω) (χ*W) s u a b)
    (hl : Listens M₀ P Ω z (act (fuse D (p i) (q' i)) f) ε) :
    Enough M₀ W f (joint D (p i) (q' i)) 2.2043 (21*ε) := by
  refine partial_trace (hF.joint hG) hh.hw hh.hn hh.inv hh.wpos ?_
  intro S
  have hv : Invariant (wheel D) (arrayPaint S : ZMod N → ℝ) :=
    inv_widen hh.hw fun _ _ => sum_congr rfl (fun l _ => paint_inv l (hh.hw.trans hh.hn) _ _)
  have hc : (arrayPaint S : ZMod N → ℝ) ∈ Cube (ZMod N) 1 := by
    refine Model.cube.mpr fun x => ?_
    rcases arrayPaint_values S x with hx|hx <;> simp [hx]
  have ht := hb.report hb₀ hf hp hq hu (hr _ hc hv (array_nn S))
  exact charge_trace hF hG hp' hq' (inv_times hv hh.inv)
    (fun x => mul_nonneg (array_nn _ _) (hh.wpos x)) ht
    (fun x => mul_nonneg (array_nn _ _) (hh.opos x)) (hh.cap S) (hh.value S)
    (hl S) (hh.close S) (hh.energy S) he hd

end
end Linnik2.Finch.Pecan

end

/- PecanArmed -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}

def Ready (p₀ : Lens s r μ) (i : ℕ) :=
  ∀ D [NeZero D] N [NeZero N], Path D s i (fun j => p₀.form j D N)

def select (p₀ : Lens s r μ) (q₀ : Lens u t μ) (i D : ℕ) : FieldAt :=
  fun x => fuse D (p₀.form i D x.modulus) (q₀.form i D x.modulus)

def scoreAt (p₀ : Lens s r μ) (q₀ : Lens u t μ) (i D : ℕ) : FieldAt :=
  fun x => joint D (p₀.form i D x.modulus) (q₀.form i D x.modulus)

theorem stable_fuse [NeZero D] (h : Family 𝒱 k V₀) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hp : Ready p₀ i) (hq : Ready q₀ i) :
    StableBound 𝒱 k (fun x => act (select p₀ q₀ i D x) (V₀ x)) := by
  apply Family.stable
  refine h.act (b:=Elm.charge i + 1*(Elm.charge i + Elm.charge i)) ?_ ?_
  · filter_upwards [(o.span (NeZero.pos D)).filter_mono hv] with x hx
    let : NeZero (span D x.modulus) := ⟨hx.ne'⟩
    exact ⟨((Level.lens p₀ i).fuse (Level.lens q₀ i)).even,
      fuse_pay ((hp D x.modulus).shape i le_rfl).price ((hq D x.modulus).shape i le_rfl).price⟩
  linarith only [charge_min i]

theorem armed [NeZero M₀] (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : Depth k) (h : Family 𝒱 (k+1) V₀)
    (hp : Ready p₀ i) (hq : Ready q₀ i) (hw : M₀ ∣ wheel r₀.factorial)
    (hη : 0 < η) :
    ∀ᶠ x in 𝒱, Listens M₀ (primeField x) (liveWeight x) (totalResidue x)
      (act (select p₀ q₀ i r₀.factorial x) (V₀ x)) η :=
  read_portion hv (o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)) hw
    (stable_fuse h hv hp hq) hη

end
end Linnik2.Finch.Pecan

end

/- PecanStep -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}

def gate (r a : ℝ) := if r ≤ a then (1:ℝ) else 0

def sector (D : ℕ) (r t : ℝ) (x : ZMod N) :=
  (1-variance D N x)*gate r (mean D x) + variance D N x*gate t (mean D x)

lemma gate_nn (r a : ℝ) : 0 ≤ gate r a := by unfold gate; split <;> simp

lemma sector_nn [NeZero D] (r t : ℝ) (x : ZMod N) : 0 ≤ sector D r t x := by
  have h : 0 ≤ variance D N x ∧ variance D N x ≤ 1 := Orbit.intensity_unit 1 x
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (gate_nn ..)) (mul_nonneg h.1 (gate_nn ..))

lemma gate_le [NeZero D] (p₀ : Lens s r μ) (hi : ScreenOp.lowFee i ≤ μ/2) (x : ZMod N) :
    (1-μ)*gate r (mean D x) ≤ 2*p₀.form i D N x - p₀.form i D N x ^ 2 := by
  have h := p₀.bounds i (D:=D) x
  have h' := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  unfold gate
  split
  · next hx => linarith only [p₀.above hi x hx,h']
  linarith only [h.1,h']

lemma sector_le [NeZero D] (p₀ : Lens s r μ) (q₀ : Lens u t μ)
    (hi : ScreenOp.lowFee i ≤ μ/2) (x : ZMod N) :
    (1-μ)*sector D r t x ≤ joint D (p₀.form i D N) (q₀.form i D N) x := by
  have h : 0 ≤ variance D N x ∧ variance D N x ≤ 1 := Orbit.intensity_unit 1 x
  unfold sector joint
  rw [mul_add,mul_left_comm (1-μ),mul_left_comm (1-μ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (gate_le p₀ hi x) (sub_nonneg.mpr h.2))
    (mul_le_mul_of_nonneg_left (gate_le q₀ hi x) h.1)

end
end Linnik2.Finch.Pecan

end

/- PecanJoint -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}

theorem joint_limit [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (p₀ : Lens s r μ) (q₀ : Lens u t μ)
    (hs : s ≤ 1) (hu : u ≤ s) (hh : 1.350732 < s+u)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ j in ℱ, ∀ᶠ i : ℕ in atTop, ∀ᶠ r₀ : ℕ in atTop,
    ∀ M₀ [NeZero M₀], M₀ ∣ wheel r₀.factorial →
    ∀ᶠ x in 𝒱, Enough M₀ (fixedWeight r₀ x) (A₁ j x)
      (scoreAt p₀ q₀ i r₀.factorial x) 2.2043 (21*η) := by
  obtain ⟨P₀⟩ := Acorn.choose_net
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun t => √(t*7))
    (by fun_prop) (by simp) hη
  filter_upwards [coat_size h hv,(h.offset hv).near _ hδ,
    (h.tends g₀).eventually (trained ..)] with j hj hc hj'
  have hf := of_trained hj' hv
  obtain ⟨r₁,b₀,hb₀,R,hR,hr⟩ := hf.exists
  have h₁ := Nat.factorial_pos r₁
  obtain ⟨a,ha,ht⟩ := budget hR hη
  filter_upwards [p₀.path,q₀.path,prepared P₀ o₀ h₁ hk b₀ hs (hu.trans hs) hh ha]
    with i hp hq hi
  obtain ⟨b,τ,hb⟩ := ht i
  filter_upwards [hi b hb.second,hj] with r₀ hr₀ hs₀
  intro M₀ _ hw
  filter_upwards [hr₀.filter_mono hv,area hv hw hη hc hs₀,
    armed hv hk hf (p₀:=p₀) (q₀:=q₀) hp hq hw hη,hr τ hb.rad,
    (o₀.span h₁).filter_mono hv,(o₀.span (Nat.factorial_pos r₀)).filter_mono hv]
    with x hx hA hB hC hx₁ hx₂
  let : NeZero (span r₁.factorial x.modulus) := ⟨hx₁.ne'⟩
  let : NeZero (span r₀.factorial x.modulus) := ⟨hx₂.ne'⟩
  exact settle (p:=fun j => p₀.form j r₀.factorial x.modulus)
    (q':=fun j => q₀.form j r₀.factorial x.modulus) (M₀:=M₀) (P:=primeField x) (Ω:=liveWeight x) (Y:=wide P₀ x) (W:=fixedWeight r₀ x)
    (z:=totalResidue x) (f:=A₁ j x) (s:=s) (u:=u) (D:=r₀.factorial)
    (d₀:=r₁.factorial) (k:=k+1) (b₀:=b₀) (N:=x.modulus) hu hη' hd hb hb₀ hC (hp r₀.factorial x.modulus) (hq r₀.factorial x.modulus)
    (Level.lens p₀ i) (Level.lens q₀ i) (p₀.bounds (D:=r₀.factorial) (N:=x.modulus) i) (q₀.bounds (D:=r₀.factorial) (N:=x.modulus) i) hA hx hB

end
end Linnik2.Finch.Pecan

end

/- PecanExact -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}

variable [NeZero M₀]

lemma Enough.floor (h : Enough M₀ W f F 2.2043 (21*η))
    (hη : 0 < η) (hv : η ≤ 1/2) (he : 47*η ≤ ε)
    (hh : ∀ x, (1-η)*G x ≤ F x) :
    Enough M₀ W f G 2.2043 ε := by
  obtain ⟨e,⟨hn,hb⟩,hl⟩ := h
  refine ⟨fun l => 2*e l+5*η,⟨fun l => by have := hn l; positivity,?_⟩,fun l => ?_⟩
  · rw [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    linarith only [hb,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg M₀.totient (α:=ℝ))]
  have h₁ : (1-η)*trace (color l*W) f G ≤ trace (color l*W) f F := by
    rw [trace,trace,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh x) (spec_nn ..)
  apply le_of_mul_le_mul_left _ (show 0 < 1-η by linarith only [hv])
  linarith only [h₁,hl l,hη,mul_nonneg (sub_nonneg.mpr hv) (hn l),
    mul_nonneg (sub_nonneg.mpr hv) hη.le]

lemma choose_window (ht : 0.468 < t) (hr : t ≤ r) (hh : 1.350732 < r+t) :
    ∃ s u, 0.468 ≤ u ∧ u ≤ s ∧ s < r ∧ u < t ∧ 1.350732 < s+u := by
  let z := min ((t-0.468)/2) ((r+t-1.350732)/4)
  have hz : 0 < z := lt_min (by linarith only [ht]) (by linarith only [hh])
  have h₁ : z ≤ (t-0.468)/2 := min_le_left _ _
  have h₂ : z ≤ (r+t-1.350732)/4 := min_le_right _ _
  exact ⟨r-z,t-z,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem exact_sector [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : 1.350732 < r+t) (he : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ M [NeZero M], M ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough M (fixedWeight q x) (A₁ j x)
        (sector q.factorial r t) 2.2043 ν := by
  let η := min (ν/47) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  obtain ⟨s,u,h₁,hu,h₂,h₃,h₄⟩ := choose_window ht hr hh
  obtain ⟨p₀⟩ := lens_exists (h₁.trans hu) h₂ hs hη
  obtain ⟨q₀⟩ := lens_exists h₁ h₃ (hr.trans hs) hη
  filter_upwards [joint_limit h hv hk p₀ q₀ (h₂.le.trans hs) hu h₄ hη
    (hη'.trans (by norm_num))] with j hj
  obtain ⟨i,hi,hn⟩ := (hj.and (lowFee_tends.eventually (ge_mem_nhds (half_pos hη)))).exists
  filter_upwards [hi] with q hq
  intro M _ hw
  filter_upwards [hq M hw] with x hx
  exact hx.floor hη hη' hη'' (sector_le (D:=q.factorial) (N:=x.modulus) p₀ q₀ hn)

end
end Linnik2.Finch.Pecan

end

/- FigRough -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve Sieve.Shell
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open scoped Classical

def Clear (y m : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ m → y < p

def Rough (X m : ℕ) := ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
  0.214*log X < log p ∧ 0.5*log X < log q ∧ m = p*q

def shell (X : ℕ) (x : ZMod X) : ℝ := if Rough X x.val then log X/2 else 0

lemma Rough.above (h : Rough X m) (hy : log y₀ ≤ 0.214*log X) : Clear y₀ m := by
  obtain ⟨p,q,hp,hq,hp',hq',rfl⟩ := h
  intro r hr hx
  by_contra! hc
  have ht := (log_le_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_le.mpr hc)).trans hy
  rcases hr.dvd_mul.mp hx with hd|hd
  · exact hp'.not_ge (((Nat.dvd_prime hp).mp hd).resolve_left hr.ne_one ▸ ht)
  rw [((Nat.dvd_prime hq).mp hd).resolve_left hr.ne_one] at ht
  linarith only [ht,hq',log_natCast_nonneg X]

lemma Clear.free (h : Clear y₀ m) (hg : 0 < n) (hl : n ≤ y₀) : n.Coprime m := by
  by_contra hc
  obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact (h _ hp he).not_ge ((Nat.le_of_dvd hg hd).trans hl)

lemma shell_nn (X : ℕ) (x : ZMod X) : 0 ≤ shell X x := by
  unfold shell
  split
  · exact div_nonneg (log_natCast_nonneg _) zero_le_two
  exact le_rfl

open Skew.Band.Mean (wave_free worth)
open Skew.UnitHeight (wave_non)
open Skew.Band (mu)
open GBLin.ShiftDisp

lemma pulse_clear (hc : Clear y₀ m) {A : Finset ℕ} (ha : A ⊆ Icc 1 y₀) (f : ℕ → ℝ) :
    Skew.UnitHeight.pulse A f m = worth A f := by
  apply sum_congr rfl
  intro q hq
  have ht := mem_Icc.mp (ha hq)
  by_cases he : Squarefree q
  · have hn : Nat.Coprime q (m:ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      exact hc.free ht.1 ht.2
    rw [wave_free he hn,mul_comm]
  rw [wave_non he,Pi.zero_apply,mu,ite_eq_right he,mul_zero,zero_mul]

end
end Linnik2.Finch.Fig

end

/- FigThick -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve Sieve.Shell
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

omit [NeZero N] in
lemma clear_off {x : ZMod N} (hc : Clear y₀ (r₁+wheel B₀*x.val)) (p : (AP.band B₀ y₀).Idx) :
    sample (AP.band B₀ y₀).num x p ≠ target B₀ y₀ r₁ p := by
  let q := (AP.band B₀ y₀).num p
  have hq := (AP.band B₀ y₀).prime p
  have ha : Nat.Coprime (wheel B₀) q := (hq.coprime_iff_not_dvd.mpr (factor_clear p)).symm
  intro e
  change (x.val : ZMod q) = (wheel B₀ : ZMod q)⁻¹ * -(r₁:ZMod q) at e
  have d : q ∣ (r₁+wheel B₀*x.val) := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,e,←mul_assoc,
      ZMod.coe_mul_inv_eq_one _ ha,one_mul,add_neg_cancel]
  exact (hc _ hq d).not_ge (AP.top p)

omit [NeZero N] in
lemma thick_clear {x : ZMod N} (hc : Clear y₀ (r₁+wheel B₀*x.val)) :
    thick B₀ y₀ r₁ x = Shell.mass (Rings (AP.band B₀ y₀).num) (AP.band B₀ y₀).muler
      (Bins.cut (AP.band B₀ y₀) y₀) := by
  let S := AP.band B₀ y₀
  have t : poly S.muler (Bins.cut S y₀) (target B₀ y₀ r₁) (sample S.num x) =
      Shell.mass (Rings S.num) S.muler (Bins.cut S y₀) :=
    sum_congr rfl fun _ _ => prod_congr rfl fun p _ => col_off (S.muler p) (clear_off hc p)
  rw [thick,Bins.weight,Shell.squareWeight,t,sq,mul_self_div_self]

lemma cut_limits (g : Good B₀ y₀) (h : Strong.Bounds Unit B₀ M₁ m N y₀ C₀) :
    log y₀ ≤ 0.214*log (wheel B₀*N:ℕ) ∧
    log (wheel B₀*N:ℕ) ≤ (powerCap Unit:ℝ)*log y₀ := by
  have hw := wheel_pos g.1
  have hn := NeZero.pos N
  have hy := g.2.2.1
  have v : y₀+1 ≤ y₀^2 := by nlinarith
  have yk := h.upper.le.trans (Nat.pow_le_pow_left v (degree Unit))
  have h₀ : wheel B₀*N ≤ y₀^powerCap Unit := by
    rw [powerCap,pow_succ',pow_mul]
    exact Nat.mul_le_mul g.2.1 yk
  have ha : y₀^5 ≤ wheel B₀*N := by
    have he : 5 ≤ degree Unit := by unfold degree; omega
    exact (Nat.pow_le_pow_right (by omega) he).trans
      (h.lower.trans (Nat.le_mul_of_pos_left _ hw))
  have a := log_le_log (by positivity : (0:ℝ)<↑(y₀^5:ℕ)) (Nat.cast_le.mpr ha)
  have b := log_le_log (by positivity : (0:ℝ)<↑(wheel B₀*N:ℕ)) (Nat.cast_le.mpr h₀)
  rw [Nat.cast_pow,log_pow] at a b
  rw [show ((5:ℕ):ℝ) = 5 by norm_num] at a
  exact ⟨by linarith only [a,log_natCast_nonneg y₀],b⟩

end
end Linnik2.Finch.Fig

end

/- FigMajor -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve Sieve.Shell
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

lemma dominate (g : Good B₀ y₀) (h : Strong.Bounds Unit B₀ M₁ m N y₀ C₀)
    (x : ZMod (wheel B₀*N)) :
    shell _ x ≤ costFactor (powerCap Unit) * major B₀ y₀ x := by
  have : NeZero (wheel B₀) := ⟨(wheel_pos g.1).ne'⟩
  obtain ⟨⟨r,t⟩,rfl⟩ := (classes (wheel B₀) N).surjective x
  change shell _ (embed (wheel B₀) r.val t) ≤
    costFactor (powerCap Unit) * major B₀ y₀ (embed (wheel B₀) r.val t)
  rw [shell,embed_id r.isLt,Strong.major,lift_embed _ r.isLt]
  split
  · next hp =>
    obtain ⟨hy,hx⟩ := cut_limits g h
    have hc := hp.above hy
    have hr : (wheel B₀).Coprime r.val := by
      simpa using hc.free (wheel_pos g.1) g.2.1
    rw [Full.scale,ite_eq_left hr]
    have hw : exp (eulerMascheroniConstant-1)*log y₀/2 ≤ residueMass B₀ * thick B₀ y₀ r.val t := by
      rw [thick_clear hc]
      exact (div_le_div_of_nonneg_right g.2.2.2.2 (by norm_num)).trans (Strong.floor_bound g)
    apply (le_trans (half_le_self (log_natCast_nonneg _)) hx).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (factor_pos _))
    unfold costFactor
    exact le_of_eq (by field_simp)
  exact mul_nonneg (factor_pos _) (mul_nonneg (scale_nn _ _) (Strong.thick_nn _ _ _ _))

lemma amp_shell [NeZero (span D (wheel n.factorial*N))] (hd : 0 < D) (hh : 0 < h₀)
    (hg : Strong.Window (2*h₀) n₀ (D*span D (wheel n.factorial*N)) n.factorial (smallCut Unit N) N ampPrice)
    (hy : Good n.factorial (smallCut Unit N))
    (hN : Strong.Bounds Unit n.factorial M₁ m N (smallCut Unit N) C₀) :
    (𝔼 x, shift (-(ray _ D h₀)) (shell (wheel n.factorial*N)) x ^ 2) ≤
      D^2 * (toll Unit ^ 2 * marginalBound n₀.factorial 2 ampPrice) := by
  have : NeZero (wheel n.factorial) := ⟨(wheel_pos hy.1).ne'⟩
  let : NeZero (D*span D (wheel n.factorial*N)) := ⟨(Nat.mul_pos hd (NeZero.pos _)).ne'⟩
  have hz := hg.moment (Nat.mul_pos (by decide : 0 < 2) hh) le_rfl (by decide : 2 ≤ 8) true
  have hc := (Strong.moment_mono (shell_nn _) (dominate hy hN) (2*h₀)
    (D*span D (wheel n.factorial*N)) 2).trans
    (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  rw [mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (shift_positive _ (shell_nn _) _) (sparse_major hd (shell_nn _) h₀ x) _

end
end Linnik2.Finch.Fig

end

/- FigMoment -/
section
namespace Linnik2.Finch.Fig
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm Pecan
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
open Sieve Sieve.Shell
variable {X B₀ C₀ y₀ L₀ c₀ p₁ p₂ n₀ v₀ b₁ : ℕ}

open Strong (thick major powerCap degree marginalBound Window)
variable {r₁ M₁ : ℕ}

def outerShell (D h₀ : ℕ) : FieldAt :=
  fun x => shift (-(ray x.modulus D h₀)) (shell x.modulus)

lemma amp_budget (o : Run g₀ (t₀+1) neutral ε) (hd : 0 < D) (hh : 0 < h₀) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in o.models, Model.size (outerShell D h₀ x) ≤ L := by
  obtain ⟨q,hq⟩ := amp_window hd (2*h₀)
  let M := (D:ℝ)^2 * (Half.toll Unit ^ 2 * marginalBound q.factorial 2 ampPrice)
  refine ⟨|M|+1,by positivity,?_⟩
  refine o.sitewise (P:=fun n N [_] =>
    Model.size (shift (-(ray _ D h₀)) (shell (wheel n.factorial*N))) ≤ |M|+1)
    (Eventually.of_forall ?_)
  intro n
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [hq n,fit_strong Unit hw hb 1 1,(cut_grows Unit).eventually (good_eventually hb),
    (dilation hw).eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hy hY hl
  intro _
  let : NeZero (span D (wheel n.factorial*N)) := ⟨by omega⟩
  exact (amp_shell hd hh hN hY hy).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))

end
end Linnik2.Finch.Fig

end

/- ApricotSides -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

lemma edge_high (hj : j < 124) : edge j ≤ 0.49787 := by
  have h : Willow.b j ≤ 497870 := by unfold Willow.b; omega
  exact (Willow.size_mono h).trans (by norm_num [Willow.size])

lemma zone_low (hj : j < 124) (hz : zone j u) : 2 * edge j - 0.87327 ≤ u := by
  have hx : 2*edge j - 0.87327 ≤ Willow.size (Willow.x j) := by
    obtain ⟨_,_,_,_,_,h,_⟩ := Willow.row j hj
    unfold Willow.d Willow.a at h
    rify at h
    unfold edge Willow.size
    linarith only [h]
  have hc := Willow.constraints hj
  unfold zone Willow.inner edge at *
  rcases hz with (h|h)|(h|h) <;> linarith

lemma lev_le_of_dvd (hT : 0 < T) (hp : 0 < p) (hn : 0 < n) (hd : p ∣ n) :
    lev T p ≤ lev T n := by
  exact div_le_div_of_nonneg_right (log_le_log (by positivity)
    (by exact_mod_cast Nat.le_of_dvd hn hd)) hT.le

lemma region_extent (hj : j < 124) (hT : 0 < log X) (hp : p.Prime)
    (hn : n ∈ region j X) (hd : p ∣ n) :
    lev (log X) n ≤ 0.49787 ∧ lev (log X) p + lev (log X) n ≤ 0.87328 := by
  obtain ⟨A,_,ha⟩ := mem_biUnion.mp hn
  have h : lev (log X) n ≤ edge j := (div_le_iff₀ hT).mpr (scan_hi (block_sub hj hT ha))
  refine ⟨h.trans (edge_high hj),?_⟩
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := first_gives (mem_product.mp hab).1
  obtain ⟨m,hm,rfl⟩ := last_gives (mem_product.mp hab).2
  have hz : zone j (position j A) := (cluster.data hj hT hk).2.2.2.ok.2
  rcases hp.dvd_mul.mp hd with hl | hr
  · have he := (lev_le_of_dvd hT hp.pos (left_pos ..) hl).trans (left_bounds hj hT hk).2
    unfold pad at he
    linarith only [h,he,zone_low hj hz.flip]
  have he := (lev_le_of_dvd hT hp.pos (right_pos ..) hr).trans (right_bounds hj hT hm).2
  unfold pad at he
  linarith only [h,he,zone_low hj hz]

end
end Linnik2.Finch.Apricot

end

/- ApricotPack -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

lemma pack_extent (hj : j ≤ 124) (hT : 0 < log X) (hp : p.Prime)
    (hn : n ∈ pack j X) (hd : p ∣ n) :
    lev (log X) n ≤ 0.49787 ∧ lev (log X) p + lev (log X) n ≤ 0.87328 := by
  induction j with
  | zero =>
    rw [pack,Willow.firstLength] at hn
    obtain ⟨hn,he⟩ := mem_Icc.mp hn
    have hb : (n:ℝ) ≤ exp (0.43587*log X) := (Nat.cast_le.mpr he).trans
      (by simpa only [show Willow.size 435870 = 0.43587 by norm_num [Willow.size] ]
        using Willow.cutoff_le (log X) (Willow.size 435870))
    have hr : lev (log X) n ≤ 0.43587 := (div_le_iff₀ hT).mpr
      ((log_le_iff_le_exp (by exact Nat.cast_pos.mpr hn)).mpr hb)
    have ht := lev_le_of_dvd hT hp.pos hn hd
    constructor <;> linarith
  | succ j ih =>
    rw [pack] at hn
    exact (mem_union.mp hn).elim (ih (by omega)) (fun h => region_extent hj hT hp h hd)

def drop (x : ℝ) := max 0 (min (0.49787-x) (0.87328-2*x))

lemma pack_multiple (hj : j ≤ 124) (hT : 0 < log X) (hp : p.Prime) (hl : x ≤ lev (log X) p)
    (hn : n ∈ pack j X) (hd : p ∣ n) :
    log n ≤ log p + drop x * log X := by
  obtain ⟨h₁,h₂⟩ := pack_extent hj hT hp hn hd
  have hu : lev (log X) n - lev (log X) p ≤ drop x :=
    le_trans (le_min (by linarith) (by linarith) :
      lev (log X) n - lev (log X) p ≤ min (0.49787-x) (0.87328-2*x)) (le_max_right _ _)
  unfold lev at hu
  rw [←sub_div,div_le_iff₀ hT] at hu
  linarith only [hu]

end
end Linnik2.Finch.Apricot

end

/- ApricotWave -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean

lemma wave_free_any (hn : n.Coprime m) : wave n (m:ℤ) = mu n := by
  by_cases hs : Squarefree n
  · exact wave_free hs (by simpa using hn)
  rw [wave_non hs,Pi.zero_apply,mu,ite_eq_right hs]

lemma wave_error (hp : p.Prime) (hq : q.Prime) (h₀ : 0 < n) (hn : n < q) :
    mu n - wave n ((p*q:ℕ):ℤ) ≤ if p ∣ n then (p:ℝ)*mu n else 0 := by
  have hc : n.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun h => by
      exact (not_le_of_gt hn) (Nat.le_of_dvd (by omega) h))).symm
  by_cases hs : Squarefree n
  · split
    · next hd =>
      obtain ⟨k,rfl⟩ := hd
      have hf := Nat.coprime_of_squarefree_mul hs
      have ha := hc.coprime_dvd_left (dvd_mul_left k p)
      rw [wave_mul hf,Pi.mul_apply,wave_free_any (hf.symm.mul_right ha),mu_mul hf,mu_prime hp]
      have hP : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
      have hb := mul_le_mul_of_nonneg_right (abs_le.mp
        (wave_abs_one hp.squarefree ((p*q:ℕ):ℤ))).1 (mu_nonneg k)
      have he : (p:ℝ) * (1/((p:ℝ)-1) * mu k) = 1/((p:ℝ)-1)*mu k + mu k := by
        have : 0 < (p:ℝ)-1 := by linarith
        field_simp
        ring
      rw [he]
      linarith only [hb]
    · next hd =>
      rw [wave_free_any ((hp.coprime_iff_not_dvd.mpr hd).symm.mul_right hc),sub_self]
  simp [wave_non hs,mu,hs]

end
end Linnik2.Finch.Apricot

end

/- ApricotBulk -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean

lemma bulk_loss (H : Harmonic C) (hp : p.Prime) (hq : q.Prime)
    (ha : A ⊆ Ico 1 q) (hv : 0 ≤ v)
    (ht : ∀ n ∈ A, p ∣ n → log n ≤ log p + v) :
    worth A (fun _ => 1) - pulse A (fun _ => 1) ((p*q:ℕ):ℤ) ≤
    (p:ℝ) * (mu p * (v+1+2*C)) := by
  let l := exp (log p - 1)
  let r := exp (log p + v)
  have hl : 0 < l := exp_pos _
  have hr : l ≤ r := exp_monotone (by linarith)
  have ht' : {n ∈ A | p ∣ n} ⊆ multiples l r p := by
    intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    have he := mem_Ico.mp (ha hn)
    have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr he.1
    have hb : log p ≤ log n := log_le_log (Nat.cast_pos.mpr hp.pos)
      (by exact_mod_cast Nat.le_of_dvd he.1 hd)
    exact mem_filter.mpr ⟨(in_win hl.le).mpr ⟨(lt_log_iff_exp_lt h₀).mp (by linarith),
      (log_le_iff_le_exp h₀).mp (ht n hn hd)⟩,hd⟩
  have he := H.bulk_upper hl hr hp.pos
  rw [show log (r/l) = v+1 by unfold r l;rw [←exp_sub,log_exp];ring] at he
  have hi : (∑ n ∈ A with p ∣ n, mu n) ≤ bulk l r p :=
    sum_le_sum_of_subset_of_nonneg ht' fun _ _ _ => mu_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi.trans he) (Nat.cast_nonneg p))
  simp only [worth,pulse,mul_one,one_mul,←sum_sub_distrib,mul_sum,sum_filter,mul_ite,mul_zero]
  exact sum_le_sum fun n hn => wave_error hp hq (mem_Ico.mp (ha hn)).1 (mem_Ico.mp (ha hn)).2

lemma drop_bounds (hx : 0 ≤ x) : 0 ≤ drop x ∧ drop x ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one ((min_le_left ..).trans (by linarith))⟩

lemma bulk_cost (hc : 1 ≤ C) (ht : 10000000*(C+1) ≤ T)
    (hp : 0.286*T ≤ log p) (hx : 0 ≤ x) (h : p.Prime) :
    (p:ℝ) * (mu p * (drop x*T+1+2*C)) ≤ (drop x + 0.000001)*T := by
  obtain ⟨h₁,h₂⟩ := drop_bounds hx
  have hm : 0 < T := by linarith
  have hv : 1 < (p:ℝ) := by exact_mod_cast h.one_lt
  have ht' := hp.trans (log_le_sub_one_of_pos (by linarith))
  rw [mu_prime h,←mul_assoc,←mul_div_assoc,mul_one,div_mul_eq_mul_div,
    div_le_iff₀ (by linarith)]
  have h₃ : 0 ≤ (p:ℝ) * (T*0.000001 - (1+2*C)) := mul_nonneg (by positivity) (by linarith)
  have h₄ := mul_le_mul_of_nonneg_right ht' (by linarith : 0 ≤ T*0.000001 - (1+2*C))
  have h₅ := mul_le_mul_of_nonneg_right (by linarith : 5 ≤ T*0.000001 - (1+2*C)) hm.le
  nlinarith only [h₄,h₅,h₃,mul_le_mul_of_nonneg_right h₂ hm.le,hm,ht,hc]

end
end Linnik2.Finch.Apricot

end

/- ApricotMiddle -/
section
namespace Linnik2.Finch.Apricot
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean

lemma bulk_middle (hc : 1 ≤ C) (ht : 10000000*(C+1) ≤ T)
    (hp : 0.214*T ≤ log p) (hx : 0 ≤ x) (h : p.Prime) :
    (p:ℝ) * (mu p * (drop x*T+1+2*C)) ≤ (drop x + 0.000001)*T := by
  obtain ⟨h₁,h₂⟩ := drop_bounds hx
  have hm : 0 < T := by linarith
  have hv : 1 < (p:ℝ) := by exact_mod_cast h.one_lt
  have ht' := hp.trans (log_le_sub_one_of_pos (by linarith))
  rw [mu_prime h,←mul_assoc,←mul_div_assoc,mul_one,div_mul_eq_mul_div,
    div_le_iff₀ (by linarith)]
  have h₃ : 0 ≤ (p:ℝ) * (T*0.000001 - (1+2*C)) := mul_nonneg (by positivity) (by linarith)
  have h₄ := mul_le_mul_of_nonneg_right ht' (by linarith : 0 ≤ T*0.000001 - (1+2*C))
  have h₅ := mul_le_mul_of_nonneg_right (by linarith : 5 ≤ T*0.000001 - (1+2*C)) hm.le
  nlinarith only [h₄,h₅,h₃,mul_le_mul_of_nonneg_right h₂ hm.le,hm,ht,hc]

end
end Linnik2.Finch.Apricot

end

/- FenNet -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Words Model

lemma dominated (p₀ : Setting) (j n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      broad p₀ j n N x ≤ Setting.fee j * slim p₀ j n N x := by
  let B := n.factorial
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  let : NeZero (wheel B) := ⟨hw.ne'⟩
  filter_upwards [fitted hb] with N hf
  intro _ x
  obtain ⟨⟨r,t⟩,rfl⟩ := (classes (wheel B) N).surjective x
  let y := depthY N
  change rich B N y p₀.width j (embed (wheel B) r.val t) ≤
    Setting.fee j * rebase B (lattice B y (Hybrid.rest _ y p₀.width j) N) (embed (wheel B) r.val t)
  rw [rich_class hb r.isLt,rebase,lift_embed _ r.isLt,mul_left_comm (Setting.fee j)]
  by_cases h₀ : 0 < r.val+wheel B*t.val
  · have e := (embed (wheel B) r.val t).val_lt
    rw [embed_id r.isLt] at e
    exact mul_le_mul_of_nonneg_left (raw_cost hf.low h₀ (e.le.trans hf.cap) _ _) (scale_nn _ _)
  have hr : r.val = 0 := by omega
  have hu : ¬(wheel B).Coprime r.val := by
    rw [hr,Nat.coprime_zero_right]
    have := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ) < 2) hb.ne')
    unfold wheel B
    omega
  rw [Full.scale,ite_eq_right hu,zero_mul,zero_mul]

structure Net where
  seed : Setting
  idx : ℕ
  cheap : (seed.width:ℝ)*carry idx ≤ 0.00001
  two : Serves (Bool × Unit) (slim seed idx)
  four : Serves (Bool × (Bool × Unit)) (slim seed idx)

lemma choose_net : Nonempty Net := by
  obtain ⟨p⟩ := choose_setting
  have ha := (Hybrid.carry_limit p.width).eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 0.00001))
  obtain ⟨j,he,⟨_,h₂⟩,_,h₄⟩ := (ha.and ((ready_tail p (Bool × Unit)).and
    (ready_tail p (Bool × (Bool × Unit))))).exists
  exact ⟨p,j,he,h₂,h₄⟩

namespace Net
variable (p : Net)

abbrev wide := broad p.seed p.idx
abbrev narrow := slim p.seed p.idx

theorem prime_dom (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      Half.P (wheel n.factorial*N) x ≤ 3.501 * p.wide n N x :=
  Fen.prime_dom _ p.cheap n

theorem budget :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Model.mass (p.wide n N-omegaW n.factorial) ≤ 3 :=
  Eventually.of_forall (mass_bound _ p.cheap)

theorem ample :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x : Dom n N,
      |p.wide n N x-omegaW n.factorial x| ≤
        (1+Setting.fee p.idx)*(p.narrow n N x+omegaW n.factorial x) := by
  filter_upwards [p.two.nn] with n hn
  filter_upwards [hn,dominated p.seed p.idx n] with N h₁ h₂
  intro _ x
  have hp : 0 ≤ omegaW n.factorial x := scale_nn ..
  have hw : 0 ≤ p.wide n N x := rich_nn (Nat.factorial_pos _) _ _ _ _ _
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hw,abs_of_nonneg hp]
  unfold wide narrow
  linarith only [h₂ x,h₁ x,mul_nonneg (Setting.fee_pos p.idx).le hp]

end Net

end
end Linnik2.Fen

end

/- FenExchange -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Linnik2.Model
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem Net.exchange (p : Net) [Nonempty I] (hA : Serves (Bool × I) p.narrow) (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × I)) < k)
    (hu : 2*exponent (Vertex Unit) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) χ →
      |Model.pair (p.wide n N-omegaW n.factorial) (shift (ray _ d h) (χ*weave d a u))| ≤ ε := by
  obtain ⟨δ,hδ,_,hprice⟩ := tiny_continuous
    (f:=fun t => Real.sqrt (4*(Setting.fee p.idx*(t+t))) + Real.sqrt (4*t))
    (by fun_prop) (by simp) (half_pos he)
  obtain ⟨D,hD,h₀⟩ := project_mask hd hk hd hh hδ k
  obtain ⟨r,hr⟩ := h₀.exists
  have hR : 0 < max 1 D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [hr,p.budget,hA.error hd hk hδ hR h,
    Fen.shifted p.seed p.cheap hd hh (twenty hu) (wheel_pos (Nat.factorial_pos r)) hD (half_pos he),eventually_ge_atTop h,eventually_ge_atTop r]
      with n hn hm ha hb hl hrn
  filter_upwards [hn,hm,ha,hb,dominated p.seed p.idx n,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN hM hQ hT hW hS
  intro _ a ha' hc u hc' χ hχ hi
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  obtain ⟨g,hg,v,hv,hv',he'⟩ := hN a ha' hc u hc' χ hχ hi
  have hf : Layered I d k n 1 (χ*weave d a u) := ⟨_,ha',hc,_,hc',_,hχ,hi,rfl⟩
  have hi' := inv_widen (wheel_chain hrn) hv'
  have hv₀ := hT g hg v hv hv'
  have hv₁ := hQ _ _ (hf.grow (le_max_left _ _))
    ((layered_stride hh hl hD k hg hv hi').grow (le_max_right _ _))
  have hP (x : Dom n N) : 0 ≤ p.wide n N x := rich_nn (Nat.factorial_pos n) _ _ _ _ x
  have hx := estimate_cost _ _ _ hP hM (Setting.fee_pos p.idx).le hW he' hv₁
  rw [←pair_undo] at hx
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (hx.trans hprice))).trans
    ((add_le_add le_rfl hv₀).trans_eq (add_halves ε))

end
end Linnik2.Fen

end

/- FjordNet -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k K n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y V : FieldAt} {p : Setting}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {x : Sample}

lemma available_net (I : Type) [Fintype I] [DecidableEq I] :
    ∃ p : Fen.Net, Serves I p.narrow := by
  obtain ⟨p⟩ := choose_setting
  have ha := (Hybrid.carry_limit p.width).eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 0.00001))
  obtain ⟨j,he,⟨_,h₂⟩,⟨_,h₄⟩,_,hi⟩ := (ha.and ((Fen.ready_tail p (Bool × Unit)).and
    ((Fen.ready_tail p (Bool × (Bool × Unit))).and (Fen.ready_tail p I)))).exists
  exact ⟨⟨p,j,he,h₂,h₄⟩,hi⟩

theorem net_bill (p : Fen.Net) (o : Run s (k+1) l η) [NeZero j]
    (ht : Serves (Bool × (Bool × Fin j)) p.narrow) (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × (Bool × Fin j))) < K)
    (hu : 2*exponent (Vertex Unit) < K) (he : 0 < ε) :
    ∀ᶠ x in o.models, Bill x.level d h K j
      (atRay d h p.wide x - terrain x.level x.modulus d h) ε := by
  refine o.sitewise (P:=fun n N [_] => Bill n d h K j
      (shift (-(ray _ d h)) (p.wide n N) - terrain n (wheel n.factorial*N) d h) ε) ?_
  filter_upwards [p.exchange ht hd hh hk hu he,eventually_ge_atTop h] with n hn hhn
  filter_upwards [hn] with N hN
  intro _ χ hχ hi u hb
  have heq : wheelRaw n (wheel n.factorial*N) = omegaW n.factorial := funext wheelRaw_eq
  rw [terrain,heq,←map_sub,pair_symm,←pair_adj]
  exact hN (fun _ _ => h) (fun _ _ => hh) (fun _ _ => hhn) u (fun i => cube.mp (hb i)) χ hχ hi

end
end Linnik2.Cubes.Full.Half

end

/- FigFen -/
section
namespace Linnik2.Finch.Fig
open Finset Real Filter Skew.Band Skew.UnitHeight GBLin.ShiftDisp
open Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}
open Fen (sizeOfSet depthY)

lemma square_gain (ha : 0 < a) (hb : 0 ≤ T) (h : T ≤ 3.501*a)
    (hc : a-b ≤ 0.073281*T) :
    T/2 ≤ 3.2043*(b^2 / a) := by
  rw [←mul_div_assoc,le_div_iff₀ ha]
  linarith only [sq_nonneg (b-0.74*a),mul_le_mul_of_nonneg_right h ha.le,
    mul_le_mul_of_nonneg_right hc ha.le,mul_nonneg hb ha.le]

lemma mid_weight (hC : Harmonic C) (ht : 10000000*(C+1) ≤ log X)
    (hA : 0 < sizeOfSet A) (he : log X ≤ 3.501 * sizeOfSet A)
    (hS : ∀ n ∈ A, 1 ≤ n ∧ log n ≤ 0.28568*log X) (x : ZMod X) :
    shell X x ≤ 3.2043 * Fen.weight X A x := by
  have hx := log_natCast_nonneg X
  rw [shell,Fen.weight]
  split
  next h =>
    obtain ⟨p,q,hp,hq,hl,hr,hpq⟩ := h
    rw [hpq]
    apply square_gain hA hx he
    have hs : A ⊆ Ico 1 q := by
      intro m hm
      obtain ⟨h₁,h₂⟩ := hS m hm
      refine mem_Ico.mpr ⟨h₁,?_⟩
      by_contra! hu
      have h₃ := log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr hu)
      linarith only [h₂,h₃,hx,hr]
    have hi := Apricot.bulk_loss hC hp hq hs
      (mul_nonneg (Apricot.drop_bounds (by norm_num : (0:ℝ) ≤ 0.4)).1 hx)
    have hd : Apricot.drop 0.4 = 0.07328 := by norm_num [Apricot.drop]
    refine le_trans (hi ?_) ?_
    · intro m hm _
      rw [hd]
      linarith only [(hS m hm).2,hx,hl]
    have hy := Apricot.bulk_middle hC.pos ht hl.le (by norm_num : (0:ℝ) ≤ 0.4) hp
    rw [hd] at hy ⊢
    linarith only [hy]
  exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hA.le)

end
end Linnik2.Finch.Fig

end

/- FigOrchard -/
section
namespace Linnik2.Finch.Fig
open Finset Real Filter Skew.Band Skew.UnitHeight GBLin.ShiftDisp
open Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}
open Fen (sizeOfSet depthY)

lemma full_lev (g : Fen.Net) (hb : 0 < B) (h : Fen.Fits B N (depthY N)) :
    ∀ n ∈ Fen.full B (depthY N) g.seed.width g.idx,
      1 ≤ n ∧ log n ≤ 0.28568*log (wheel B*N:ℕ) := by
  have h₁ := Fen.joined_range (Fen.base_range hb h.low g.cheap h.bottom)
    (Fen.right_range (B:=B) (j:=g.idx) h.low h.top)
  intro m hm
  have he := mem_Ico.mp (h₁ hm)
  have hs := (Nat.cast_le.mpr he.2.le).trans (Fen.room h.large).level
  have ht := log_le_log (Nat.cast_pos.mpr he.1) hs
  rw [Real.log_rpow (Nat.cast_pos.mpr h.large.pos)] at ht
  exact ⟨he.1,ht⟩

lemma rich_late (p : Fen.Net) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ [NeZero N], ∀ x : Dom n N,
      shell _ x ≤ 3.2043*p.wide n N x := by
  obtain ⟨C,hC⟩ := harmonic_exists
  have hb := Nat.factorial_pos n
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Fen.fitted hb,Fen.value p.seed p.idx hb,
    (dilation (wheel_pos hb)).eventually (ht.eventually_ge_atTop (10000000*(C+1)))]
    with N hf hp he
  intro _ x
  exact mid_weight hC he (zero_lt_one.trans_le (Fen.size_min hb ..)) hp.2.2.2.2.2
    (full_lev p hb hf) x

end
end Linnik2.Finch.Fig

end
