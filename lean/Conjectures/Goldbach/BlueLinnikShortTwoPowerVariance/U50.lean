import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U49
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger050 for the common LinnikFiveUnconditional environment.

/- GarnetAmount -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}

omit [NeZero N] in
lemma listed {u : J → ZMod N → ℝ} {α : J → Fin k → ℕ}
    (ha : ∀ i j, 0 < α i j) (hb : ∀ i j, α i j ≤ b₀)
    (hp : 0 < a) (hu : ∀ i x, |u i x| ≤ a) :
    Blend (Base N d₀ k b₀) (Fintype.card J*a) (rowSum d₀ α u) := by
  have h (i : J) : Blend (Base N d₀ k b₀) a (fullTest N d₀ (α i) (u i)) := by
    refine scaled_blend ⟨_,row_unit (ha i) (hb i) (cube_recip hp (cube.mpr (hu i))),?_⟩ hp.le
    change shift (multiSteps N d₀ (α i)) (u i) =
      a • shift (multiSteps N d₀ (α i)) (a⁻¹ • u i)
    rw [Linnik2.linear_smul,smul_inv_smul₀ hp.ne']
  have hh := Blend.sum h
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  convert hh using 1
  funext x
  rw [rowSum,Finset.sum_apply]

omit [NeZero N] in
lemma shaded (hf : Blend (Base N d₀ k b₀) a f) (hz : Shade i z) (hi : wheel i.factorial ∣ wheel d₀) :
    Blend (Base N d₀ k b₀) a (shadeOff f z) := by
  have hv : Invariant (wheel i.factorial) (1-z) := by
    intro x y
    simp only [Pi.sub_apply,Pi.one_apply,hz.1 x y]
  have hu : 1-z ∈ Cube (ZMod N) 1 := by
    refine cube.mpr fun x => ?_
    simp only [Pi.sub_apply,Pi.one_apply,abs_of_nonneg (sub_nonneg.mpr (hz.2 x).2)]
    exact sub_le_self _ (hz.2 x).1
  let L : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) := LinearMap.mul ℝ (ZMod N → ℝ) (1-z)
  have h : shadeOff f z = L f := mul_comm f (1-z)
  rw [h,←one_mul a]
  refine through hf L zero_le_one ?_
  intro g hg
  have h' : Scaled N d₀ k b₀ 1 g := ⟨_,hg,(one_smul ℝ g).symm⟩
  exact scaled_blend (h'.mask hi hv hu) zero_le_one

omit [NeZero N] in
lemma signed (hf : Blend (Base N d₀ k b₀) a f) (hb : b₀ ≤ m) (hm : 1 ≤ m) :
    signedBound Unit d₀ k m a f := by
  induction hf with
  | one hx =>
    obtain ⟨u,ha,hb',g,hg,rfl⟩ := read_unit hx
    exact signed_probe ha (fun j => (hb' j).trans hb) zero_lt_one hg
  | zero => exact signed_zero hm
  | scalar c _ ih => exact ih.scale _
  | plus _ _ ih jh => exact ih.plus jh
  | weaken _ h ih => exact ih.weaken h

end
end Linnik2.Finch.Garnet

end

/- GarnetFamily -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetNear -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
    Near d₀ k b₀ (b*a) (b*δ) (Seam.act F f) := by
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
    (hb : 1 ≤ b) : Family 𝒱 k (fun x => Seam.act (U₁ x) (V₀ x)) := by
  have hp := zero_lt_one.trans_le hb
  filter_upwards [h] with r hr
  obtain ⟨b₀,hb₀,a,ha,hh⟩ := hr
  refine ⟨b₀,hb₀,b*a,one_le_mul_of_one_le_of_one_le hb ha,fun δ hδ => ?_⟩
  filter_upwards [hh _ (div_pos hδ hp),hF] with x hx hv
  exact (hx.act hv.1 hv.2 hp (div_pos hδ hp)).weaken le_rfl (mul_div_cancel₀ _ hp.ne').le

end
end Linnik2.Finch.Garnet

end

/- GarnetProduct -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  rw [←test_back hF,Geode.swap,test_back hG]
  refine extend hg hδ ?_
  intro v hv
  rw [←test_back hG,Geode.swap]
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
end Linnik2.Finch.Garnet

end

/- GarnetCost -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  have hf' : Seam.act F f - Seam.act F u ∈ Cube (ZMod N) (b*δ) := by
    change linear hF f - linear hF u ∈ _
    rw [←map_sub]
    exact cap hF hp hf hδ
  have hg' : Seam.act G g - Seam.act G v ∈ Cube (ZMod N) (b*δ) := by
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
end Linnik2.Finch.Garnet

end

/- GarnetBack -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  apply Seam.ext_coeff
  intro x
  rw [Seam.coeff_act (show Sym (1 : ZMod N → ℝ) from fun _ => rfl),Pi.one_apply,
    Complex.ofReal_one,one_mul]

lemma flat_price : Mild 0 (1 : ZMod N → ℝ) := by
  refine ⟨fun _ => rfl,(Fare.rule N).mono ((Fare.rule N).nn zero_le_one) ?_,fun _ => abs_one.le⟩
  exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma plain_lift [NeZero (span d₀ N)] [NeZero (span r₀.factorial N)]
    (h : Finer N d₀ r₀ k b₀ 0 δ) (hz : Model.mass z ≤ 3)
    (hp : Plain N r₀.factorial k (b₀*2^r₀.factorial) z a) :
    Plain N d₀ k b₀ z (a+δ+δ) := by
  have ht : Check N r₀.factorial k (b₀*2^r₀.factorial) (1*z) 1 1 a := by
    simpa only [Check,Geode.test,one_mul,flat,Plain,Base] using hp
  have h' := h.both (χ:=1) hz (Model.cube.mpr fun _ => abs_one.le) flat_price flat_price ht
  simpa only [Check,Geode.test,one_mul,flat,Plain,Base] using h'

end
end Linnik2.Finch.Garnet

end

/- GarnetExchange -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetLine -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
    (show (3:ℝ) ≤ Geode.charge 0*(Geode.charge 0*3) by norm_num [Geode.charge,ScreenOp.height])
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
end Linnik2.Finch.Garnet

end

/- GarnetLift -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetWheel -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetRead -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : 1.401 < s+u) (ha : 0 < a) :
    ∀ᶠ i : ℕ in atTop, ∀ b : ℝ, 0 < b → ∀ r₀ : ℕ, d₀ ∣ r₀.factorial →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel r₀.factorial) χ →
      Read d₀ (k+1) b₀ r₀.factorial i (χ*(P₀.wide n N-omegaW n.factorial)) s u a b := by
  filter_upwards [Geode.transfer P₀ hd (depth_up hk) b₀ hs hu hgap ha] with i hi
  intro b hb₁ r₀ hr
  have h₀ := eventually_all.mpr fun j : Fin r₀.factorial =>
    outer_price P₀ hd hr (by positivity : 0 < 1*2^j.val) (depth_up hk) b₀ hb₁
  filter_upwards [hi _ hr,P₀.budget,line_price P₀ hd hr hk b₀ hb₁,h₀]
    with n hn hb hl hm
  filter_upwards [hn,hb,hl,eventually_all.mpr hm] with N hN h₁ h₂ h₃
  intro _ χ hχ hv
  exact ⟨mask_mass h₁ hχ,h₂ _ hχ hv,fun j => h₃ j _ hχ hv,hN _ hχ hv⟩

end
end Linnik2.Finch.Garnet

end

/- GarnetData -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : 1.401 < s+u) (ha : 0 < a) :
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
end Linnik2.Finch.Garnet

end

/- GarnetIntensity -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  have he := congrArg (fun z : ℂ => ‖z‖) (Gem.pulse_neg x i)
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
  apply Seam.ext_coeff
  intro x
  rw [Seam.coeff_act h,Seam.coeff_act hF,Seam.coeff_act hG,Pi.mul_apply,
    Complex.ofReal_mul,mul_assoc]

lemma coeff_avg (w : I → ZMod N → ℝ) (d : ZMod N) :
    coeff (fun x => 𝔼 i, w i x) d = 𝔼 i, coeff (w i) d := by
  simp only [coeff,expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [sum_comm,div_right_comm]

lemma act_var (D : ℕ) (f : ZMod N → ℝ) :
    act (variance D N) f = fun x =>
      𝔼 j, shift (drum N D j) (shift (-(drum N D j)) f) x := by
  apply Seam.ext_coeff
  intro x
  rw [Seam.coeff_act (sym_var _ _), coeff_avg
    (fun j => shift (drum N D j) (shift (-(drum N D j)) f))]
  simp only [coeff_shift,symb_neg,←mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    variance,Orbit.intensity,drum,expect_eq_sum_div_card,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_natCast,div_mul_eq_mul_div,sum_mul]

end
end Linnik2.Finch.Garnet

end

/- GarnetJensen -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetRate -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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

def total (i : ℕ) (x : ℝ) := 3*(Geode.charge i*x)

lemma charge_min (i : ℕ) : 1 ≤ Geode.charge i :=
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
  high : R*(R*a)+chargeError R (Geode.charge i) δ ≤ ε
  low : total i R*(total i R*b)+chargeError (total i R) 1 (total i δ) ≤ ε
  one : total i R*b+3*total i δ ≤ ε

theorem budget (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, ∃ b δ : ℝ, Budget i R a b δ ε := by
  have half : 0 < ε/2 := by positivity
  obtain ⟨a,ha,_,ha'⟩ := tiny_continuous (f:=fun a => R*(R*a))
    (by fun_prop) (by simp) half
  refine ⟨a,ha,fun i => ?_⟩
  let U := total i R
  let g := fun x => max (chargeError R (Geode.charge i) x)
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
end Linnik2.Finch.Garnet

end

/- GarnetQuadratic -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetExchangeRate -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetReceipt -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  have hx (x : ℝ) (h : 0 ≤ x) : Geode.charge i*x ≤ total i x ∧
      Geode.charge i*x+Geode.charge i*x ≤ total i x ∧
      Geode.charge i*x+(Geode.charge i*x+Geode.charge i*x) ≤ total i x := by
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
end Linnik2.Finch.Garnet

end

/- GarnetAction -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  apply Seam.ext_coeff
  intro x
  rw [Seam.coeff_act h.even,Orbit.coeff_mul,Orbit.coeff_mul,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ Orbit.ann N (wheel D)
  · rw [Seam.coeff_act h.even,h.fixed hy,mul_left_comm]
  rw [Orbit.vanish W (wheel D) (mt Orbit.mem_ann.mpr hy) (fun z => by simpa using hw z 1),
    zero_mul,zero_mul,mul_zero]

lemma one_apply (f : ZMod N → ℝ) : act 1 f = f := by
  apply Seam.ext_coeff
  intro x
  rw [Seam.coeff_act (Level.unit 1 N).even,Pi.one_apply,Complex.ofReal_one,one_mul]

lemma act_plus (h : Level D F) (g : Level D G) (f : ZMod N → ℝ) :
    act (F+G) f = act F f + act G f := by
  apply Seam.ext_coeff
  intro x
  rw [Seam.coeff_act (h.plus g).even,coeff_add,Seam.coeff_act h.even,
    Seam.coeff_act g.even,Pi.add_apply,Complex.ofReal_add,add_mul]

end
end Linnik2.Finch.Garnet

end

/- GarnetSpectrum -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  simp only [Seam.coeff_act h.even,Seam.coeff_act j.even,map_mul,Complex.conj_ofReal,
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
end Linnik2.Finch.Garnet

end

/- GarnetFuse -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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

lemma Level.fuse (hf : Level D F) (hg : Level D G) : Level D (Garnet.fuse D F G) :=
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
end Linnik2.Finch.Garnet

end

/- GarnetBound -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetColors -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
    Level D (Garnet.joint D F G) := by
  have k := Level.var D N
  exact ⟨fun x => by simp only [Garnet.joint,h.even x,j.even x,k.even x],
    fun hv x => by simp only [Garnet.joint,h.fixed hv,j.fixed hv,k.fixed hv]⟩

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
end Linnik2.Finch.Garnet

end

/- GarnetCount -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetArea -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetSettle -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetArmed -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  refine h.act (b:=Geode.charge i + 1*(Geode.charge i + Geode.charge i)) ?_ ?_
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
end Linnik2.Finch.Garnet

end

/- GarnetStep -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

end

/- GarnetJoint -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
    (hs : s ≤ 1) (hu : u ≤ s) (hh : 1.401 < s+u)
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
end Linnik2.Finch.Garnet

end

/- GarnetExact -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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

lemma choose_window (ht : 0.468 < t) (hr : t ≤ r) (hh : 1.401 < r+t) :
    ∃ s u, 0.468 ≤ u ∧ u ≤ s ∧ s < r ∧ u < t ∧ 1.401 < s+u := by
  let z := min ((t-0.468)/2) ((r+t-1.401)/4)
  have hz : 0 < z := lt_min (by linarith only [ht]) (by linarith only [hh])
  have h₁ : z ≤ (t-0.468)/2 := min_le_left _ _
  have h₂ : z ≤ (r+t-1.401)/4 := min_le_right _ _
  exact ⟨r-z,t-z,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem exact_sector [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : 1.401 < r+t) (he : 0 < ν) :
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
end Linnik2.Finch.Garnet

end

/- BlueDigit -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Half (ray wheelRaw wheelWeight)
open Skew.Band.Mean (span)
open Finch.Pecan (veil spectrum)
open Spectral
open scoped ComplexConjugate
variable {p u : Slot d} {l' : (ZMod w)ˣ} {x y : ZMod X}

lemma digit_mod (hw : w ∣ wheel d) (i : Fin d) (j : ℕ) :
    ((2^(i.val+d*j+1):ℕ):ZMod w) = ((2^(i.val+1):ℕ):ZMod w) := by
  have hp : 2 ∣ (2:ℕ)^(i.val+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  have ha : (wheel d:ZMod w) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hw
  rw [show i.val+d*j+1 = i.val+1+d*j by omega,pow_add,←atom_eq d hp,Nat.cast_add,
    Nat.cast_mul,ha,zero_mul,zero_add]

lemma slot_mod (hw : w ∣ wheel d) (r : Slot m) (p : Slot d) :
    (amount (weave m d (r,p)) : ZMod w) = (amount p : ZMod w) := by
  rw [amount,amount,Nat.cast_add,Nat.cast_add]
  exact congrArg₂ (· + ·) (digit_mod hw p.1 r.1.val) (digit_mod hw p.2 r.2.val)

variable [NeZero X] [NeZero w]

omit [NeZero w] in
lemma moved_class (hw : w ∣ wheel d) (hx : w ∣ X) (x : ZMod X) (r : Slot m) (p : Slot d) :
    (((x-(amount (weave m d (r,p)):ZMod X)).val:ℕ):ZMod w) = (x.val:ZMod w)-amount p := by
  let a := amount (weave m d (r,p))
  have hg := congrArg (ZMod.castHom hx (ZMod w)) (ZMod.natCast_zmod_val x)
  have he := congrArg (ZMod.castHom hx (ZMod w)) (ZMod.natCast_zmod_val (x-(a:ZMod X)))
  simp only [map_natCast,map_sub] at hg he
  exact he.trans (congrArg₂ (· - ·) hg.symm (slot_mod hw r p))

omit [NeZero w] in
lemma echo_cell (hw : w ∣ wheel d) (hx : w ∣ X) (l : (ZMod w)ˣ)
    (f : ZMod X → ℝ) (p : Slot d) (x : ZMod X) :
    echoTwo (cell l*f) p x = if (x.val:ZMod w) = ↑l + amount p
      then (w:ℝ)*echoTwo f p x else 0 := by
  simp only [echo_at,displace,Pi.mul_apply,cell,moved_class hw hx,sub_eq_iff_eq_add]
  by_cases he : (x.val:ZMod w) = ↑l + amount p <;>
    simp only [he,↓reduceIte,zero_mul,←mul_expect]
  simp

omit [NeZero X] [NeZero w] in
lemma cell_veil (l : (ZMod w)ˣ) (f : ZMod X → ℝ) :
    cell l*f = √(w:ℝ) • (f*veil (cell l)) := by
  funext x
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,veil,cell]
  split
  · rw [mul_comm (f x),←mul_assoc,mul_self_sqrt (Nat.cast_nonneg _)]
  simp

end
end Linnik2.Blue

end

/- BlueLink -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Half (ray wheelRaw wheelWeight)
open Skew.Band.Mean (span)
open Finch.Pecan (veil spectrum)
open Spectral
open scoped ComplexConjugate
variable {p u : Slot d} {l' : (ZMod w)ˣ} {x y : ZMod X}

def joins (p u : Slot d) (b c : (ZMod w)ˣ) := (b : ZMod w)+amount p = ↑c+amount u

def edge (p u : Slot d) (b c : (ZMod w)ˣ) :=
  if fromThree (amount p) (amount u) ∧ joins p u b c then (w:ℝ) else 0

lemma edge_nn (p u : Slot d) (b c : (ZMod w)ˣ) : 0 ≤ edge p u b c := by
  unfold edge
  split <;> positivity

lemma edge_symm (p u : Slot d) (b c : (ZMod w)ˣ) : edge p u b c = edge u p c b := by
  have he : fromThree (amount p) (amount u) ∧ joins p u b c ↔
      fromThree (amount u) (amount p) ∧ joins u p c b := by
    rw [fromThree_iff,fromThree_iff,joins,joins]
    exact and_congr ne_comm eq_comm
  simp only [edge,he]

variable [NeZero X]

omit [NeZero X] in
lemma echo_avg (w : ℕ) [NeZero w] (f : ZMod X → ℝ) (p : Slot d) :
    echoTwo (wheelWeight w X*f) p = fun x => 𝔼 l : (ZMod w)ˣ, echoTwo (cell l*f) p x := by
  have h : (wheelWeight w X)*f = fun x => 𝔼 l : (ZMod w)ˣ, (cell l*f : ZMod X → ℝ) x := by
    funext x
    simp only [Pi.mul_apply,←expect_mul,cell_mean]
  rw [h]
  simp only [echoTwo,pulse,transport_avg]

lemma edge_term (hw : w ∣ wheel d) (hx : w ∣ X) (f : ZMod X → ℝ)
    (p u : Slot d) (b c : (ZMod w)ˣ) :
    (if fromThree (amount p) (amount u) then
      pair (echoTwo (cell b*f) p) (echoTwo (cell c*f) u) else 0) =
    edge p u b c * pair (echoTwo (f*veil (cell b)) p) (echoTwo (f*veil (cell c)) u) := by
  by_cases h : fromThree (amount p) (amount u)
  · rw [ite_eq_left h]
    by_cases he : joins p u b c
    · rw [edge,ite_eq_left ⟨h,he⟩,cell_veil,cell_veil,pair,pair,mul_expect]
      refine expect_congr rfl fun x _ => ?_
      simp only [echoTwo,pulse,map_smul,Pi.smul_apply,smul_eq_mul]
      rw [mul_mul_mul_comm,mul_self_sqrt (Nat.cast_nonneg _)]
    rw [edge,ite_eq_right (fun h' => he h'.2),zero_mul,pair]
    apply expect_eq_zero
    intro x _
    rw [echo_cell hw hx,echo_cell hw hx]
    split_ifs with h₁ h₂
    · exact False.elim (he (h₁.symm.trans h₂))
    all_goals simp
  simp [edge,h]

lemma join_avg [NeZero w] (hw : w ∣ wheel d) (hx : w ∣ X)
    (f : ZMod X → ℝ) (p u : Slot d) :
    (if fromThree (amount p) (amount u) then
      pair (echoTwo (wheelWeight w X*f) p) (echoTwo (wheelWeight w X*f) u) else 0) =
    𝔼 b : (ZMod w)ˣ, 𝔼 c : (ZMod w)ˣ, edge p u b c *
      pair (echoTwo (f*veil (cell b)) p) (echoTwo (f*veil (cell c)) u) := by
  simp_rw [←edge_term hw hx]
  split
  · rw [echo_avg,echo_avg,←pair_means (fun b : (ZMod w)ˣ => echoTwo (cell b*f) p)
      (fun c : (ZMod w)ˣ => echoTwo (cell c*f) u)]
  simp

end
end Linnik2.Blue

end

/- BluePacket -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Half (ray wheelRaw wheelWeight)
open Skew.Band.Mean (span)
open Finch.Pecan (veil spectrum)
open Spectral
open scoped ComplexConjugate
variable {p u : Slot d} {l' : (ZMod w)ˣ} {x y : ZMod X}

variable [NeZero X]

def envelope (d : ℕ) (y : ZMod X) (i : Fin d) := ‖symb (ray X d (1*2^i.val)) y‖
def packet (l : (ZMod w)ˣ) (f : ZMod X → ℝ) (y : ZMod X) := ‖coeff (f * veil (cell l)) y‖
def twoMag (a : Fin d → ℝ) (p : Slot d) := a p.1 * a p.2
def fourMag (a : Fin d → ℝ) (p u : Slot d) := twoMag a p * twoMag a u

lemma envelope_mem (d : ℕ) (y : ZMod X) (i : Fin d) :
    envelope d y i ∈ Set.Icc (0:ℝ) 1 := ⟨norm_nonneg _,symb_bound ..⟩

lemma packet_sq (l : (ZMod w)ˣ) (f : ZMod X → ℝ) (y : ZMod X) :
    packet l f y ^ 2 = spectrum (cell l) f y := rfl

lemma echo_mag (p : Slot d) (f : ZMod X → ℝ) (y : ZMod X) :
    ‖coeff (echoTwo f p) y‖ = twoMag (envelope d y) p * ‖coeff f y‖ := by
  simp only [echoTwo,pulse,coeff_shift,symb_neg,norm_mul,Complex.norm_conj,twoMag,envelope,mul_assoc]

lemma pair_mag (f g : ZMod X → ℝ) :
    pair f g ≤ ∑ y, ‖coeff f y‖ * ‖coeff g y‖ := by
  calc
    _ ≤ |pair f g| := le_abs_self _
    _ = ‖∑ y, coeff f y * conj (coeff g y)‖ := by
      rw [←parseval,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ _ := (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => by
      rw [norm_mul,Complex.norm_conj])

lemma pair_packet (p u : Slot d) (l r : (ZMod w)ˣ) (f : ZMod X → ℝ) :
    pair (echoTwo (f*veil (cell l)) p) (echoTwo (f*veil (cell r)) u) ≤
      ∑ y, fourMag (envelope d y) p u * (packet l f y * packet r f y) :=
  (pair_mag _ _).trans_eq (sum_congr rfl fun _ _ => by
    rw [echo_mag,echo_mag,mul_mul_mul_comm];rfl)

variable [NeZero w]

def board (w : ℕ) [NeZero w] (a : Fin d → ℝ) (g : (ZMod w)ˣ → ℝ) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 b : (ZMod w)ˣ, 𝔼 c : (ZMod w)ˣ,
    edge p u b c * (fourMag a p u * (g b * g c))

theorem spectral_board (hw : w ∣ wheel d) (hx : w ∣ X) (f : ZMod X → ℝ) :
    runCost d (wheelWeight w X*f) ≤ ∑ y, board w (envelope d y) (fun l => packet l f y) := by
  simp only [runCost,cost,join_avg hw hx,board,←expect_sum_comm]
  refine expect_le_expect fun p _ => expect_le_expect fun u _ =>
    expect_le_expect fun b _ => expect_le_expect fun c _ => ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (pair_packet p u b c f) (edge_nn ..)

end
end Linnik2.Blue

end

/- BlueBoard -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Half (ray wheelRaw wheelWeight)
open Skew.Band.Mean (span)
open Finch.Pecan (veil spectrum)
open Spectral
open scoped ComplexConjugate
variable {p u : Slot d} {l' : (ZMod w)ˣ} {x y : ZMod X}

variable [NeZero X] [NeZero w] [NeZero (span d X)]

lemma pair_joined (hw : w ∣ wheel d) (hx : w ∣ X) (b c : (ZMod w)ˣ)
    (he : joins p u b c) :
    pair (echoTwo (cell b * (1 : ZMod X → ℝ)) p) (echoTwo (cell c*1) u) = (w:ℝ) := by
  have ha : (𝔼 x, echoTwo (cell b * (1 : ZMod X → ℝ)) p x) = 1 := by
    rw [mul_one]
    simp only [echoTwo,pulse,shift_avg]
    exact cell_mass hx _
  refine Eq.trans ?_ (show (w:ℝ)*(𝔼 x, echoTwo (cell b*(1 : ZMod X → ℝ)) p x) =
    (w:ℝ) by rw [ha,mul_one])
  rw [pair,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [echo_cell hw hx,echo_cell hw hx]
  unfold joins at he
  simp only [he,echoTwo,pulse,shift_one,Pi.one_apply,mul_one]
  split <;> simp

theorem board_base (hw : w ∣ wheel d) (hx : w ∣ X) :
    runCost d (wheelWeight w X) = board w (1 : Fin d → ℝ) 1 := by
  rw [←mul_one (wheelWeight w X),runCost,cost,board]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  rw [join_avg hw hx]
  refine expect_congr rfl fun b _ => expect_congr rfl fun c _ => ?_
  rw [←edge_term hw hx]
  by_cases h : fromThree (amount p) (amount u) ∧ joins p u b c
  · rw [ite_eq_left h.1,pair_joined hw hx _ _ h.2,edge,ite_eq_left h]
    simp [fourMag,twoMag]
  rw [edge_term hw hx,edge,ite_eq_right h,zero_mul,zero_mul]

omit [NeZero X] [NeZero (span d X)] in
def rowWeight (d : ℕ) (b : (ZMod w)ˣ) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 c : (ZMod w)ˣ, edge p u b c

omit [NeZero X] [NeZero (span d X)] in
lemma row_nonneg (d : ℕ) (b : (ZMod w)ˣ) : 0 ≤ rowWeight d b :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => edge_nn ..

omit [NeZero X] [NeZero (span d X)] in
lemma rows_total (w : ℕ) [NeZero w] (d : ℕ) :
    (𝔼 b : (ZMod w)ˣ, rowWeight d b) = board w (1 : Fin d → ℝ) 1 := by
  simp only [rowWeight,board,fourMag,twoMag,Pi.one_apply,mul_one]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => by rw [expect_comm]

end
end Linnik2.Blue

end

/- BlueAnn -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Spectral ZMod
open Half (Invariant P wheelWeight uniform_inv weight_inv)
open Orbit (ann mem_ann ann_card energy vanish outer)
variable [NeZero X] {y : ZMod X}

lemma ann_control [NeZero w] (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], w ∣ X →
      ∀ y ∈ ann X w, ‖coeff (Half.P X - wheelWeight w X) y‖ ≤ ε := by
  filter_upwards [uniform_inv (T:=w) 1 zero_le_one (half_pos he)] with X h
  intro _ hw y hy
  have hz (x z : ZMod X) : y*(x+w*z) = y*x := by
    rw [mul_add,←mul_assoc,mul_comm y (w:ZMod X),mem_ann.mp hy,zero_mul,add_zero]
  have ha := h hw (fun x => (stdAddChar (y*x)).re)
    (fun x z => by simp only [hz]) (fun x => (Complex.abs_re_le_norm _).trans_eq (by
      simp [stdAddChar_apply]))
  have hb := h hw (fun x => (stdAddChar (y*x)).im)
    (fun x z => by simp only [hz]) (fun x => (Complex.abs_im_le_norm _).trans_eq (by
      simp [stdAddChar_apply]))
  have hc (f : ZMod X → ℝ) : coeff f y = 𝔼 x, (f x:ℂ)*stdAddChar (y*x) := by
    rw [coeff,expect_eq_sum_div_card,card_univ,ZMod.card]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [hc,Complex.re_expect,Complex.im_expect,Pi.sub_apply,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  exact (add_le_add ha hb).trans_eq (add_halves ε)

lemma ann_energy [NeZero w] (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], w ∣ X →
      Orbit.energy (ann X w) (Half.P X - wheelWeight w X) ≤ ε := by
  have hp := NeZero.pos w
  have hδ : 0 < √(ε/w) := by positivity
  filter_upwards [ann_control (w:=w) hδ] with X hx
  intro _ hw
  calc
    _ ≤ ∑ _y ∈ ann X w, √(ε/w)^2 :=
      sum_le_sum fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hx hw y hy) _
    _ ≤ ε := by
      rw [Real.sq_sqrt (by positivity),sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ann_card hp))
        (by positivity : (0:ℝ) ≤ ε/w)).trans_eq (mul_div_cancel₀ _ (by positivity))

lemma removed (hw : w ∣ X) (hy : (w:ZMod X)*y ≠ 0) :
    coeff (Half.P X - wheelWeight w X) y = coeff (Half.P X) y := by
  rw [coeff_sub,vanish (wheelWeight w X) _ hy (fun x => by simpa using weight_inv hw x 1),sub_zero]

end
end Linnik2.Blue

end

/- BlueAllowance -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Spectral ZMod
open Half (Invariant P wheelWeight uniform_inv weight_inv)
open Orbit (ann mem_ann ann_card energy vanish outer)
variable [NeZero X] {y : ZMod X}

open Finch.Pecan (variance)
open Finch.Laurel (act Sym)

lemma tail_allowance [NeZero d] {T : ZMod X → Prop} [DecidablePred T] (hw : w ∣ X) (hf : ∀ y, |f y| ≤ 1)
    (hl : ∀ y, ¬ T y → |f y| ≤ δ*variance d X y) (hs : Sym f) :
    Model.size (act f (Half.P X - wheelWeight w X)) ≤
      Orbit.energy (ann X w) (Half.P X - wheelWeight w X) +
      Orbit.energy (Orbit.outer w (univ.filter T)) (Half.P X) +
      δ^2 * Model.size (act (variance d X) (Half.P X)) := by
  simp only [parseval_size,Orbit.energy,Orbit.outer,ann,filter_filter]
  rw [sum_filter,sum_filter,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  simp only [Finch.Laurel.coeff_act hs,Finch.Laurel.coeff_act (Finch.Pecan.sym_var d X),
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ha : (|f y| * ‖coeff (Half.P X-wheelWeight w X) y‖)^2 ≤
      ‖coeff (Half.P X-wheelWeight w X) y‖^2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (hf y)) 2
  by_cases hy : (w:ZMod X)*y = 0
  · simp [hy]
    exact ha.trans (le_add_of_nonneg_right (by positivity))
  rw [removed hw hy] at ha ⊢
  by_cases ht : T y
  · simp [ht,hy]
    exact ha.trans (le_add_of_nonneg_right (by positivity))
  simp only [ht,hy,false_and,ite_false,zero_add]
  rw [abs_of_nonneg (show 0 ≤ variance d X y from (Orbit.intensity_unit 1 y).1)]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hl y ht) (norm_nonneg _)) 2).trans_eq
      (by rw [mul_assoc,mul_pow])

end
end Linnik2.Blue

end

/- BlueReservoir -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

lemma reservoir (o : Run s (k+1) neutral η) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x in o.models,
      Model.size (act (variance d x.modulus) (Half.P x.modulus)) ≤ A := by
  let : NeZero d := ⟨hd.ne'⟩
  have h (u : Fin d) := o.raw_moment hd (show 0 < 1*2^u.val by positivity) (by decide : 2 ≤ 8)
  unfold HasMoment at h
  choose a ha hu using h
  refine ⟨𝔼 u, a u,expect_pos (fun u _ => ha u) univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr hu,o.span hd] with x hx hm
  let : NeZero (span d x.modulus) := ⟨hm.ne'⟩
  rw [Finch.Pecan.act_var,Model.size]
  refine (expect_le_expect fun _ _ => sq_avg _).trans ?_
  rw [expect_comm]
  refine expect_le_expect fun u _ => (shift_short _ _).trans ?_
  have hh := hx u
  simp only [rawPrime,primeRay,color_trivial,mul_one] at hh
  exact hh

end
end Linnik2.Blue

end

/- BlueShield -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

abbrev Chart := (d X : ℕ) → [NeZero X] → ZMod X → ℝ

abbrev Screen := (d X : ℕ) → [NeZero X] → ℕ → ZMod X → ℝ

structure Shield (u : Chart) (A C : ℝ) where
  p : Screen
  rare : ∀ {d : ℕ}, 0 < d → ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
      Orbit.energy (Orbit.outer (wheel n.factorial) (univ.filter fun y => A < u d X y))
        (Half.P X) ≤ ε
  paid : ∀ᶠ i : ℕ in atTop, ∀ (d X : ℕ) [NeZero X] [NeZero d] [NeZero (span d X)],
    Path d (-1) i (p d X)
  period : ∀ (d X : ℕ) [NeZero X] [NeZero d] (i : ℕ), Level d (p d X i)
  nn : ∀ (d X : ℕ) [NeZero X] [NeZero d] (i : ℕ) (y : ZMod X), 0 ≤ p d X i y
  below : ∀ (d X : ℕ) [NeZero X] [NeZero d] (i : ℕ) (y : ZMod X),
    u d X y ≤ A → |p d X i y| ≤ lowFee i * variance d X y
  above : ∀ᶠ i : ℕ in atTop, ∀ (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X),
    C ≤ u d X y → 0.1 ≤ p d X i y

variable {u : Chart}

lemma Shield.small (H : Shield u A C) (o : Run s (k+1) neutral η)
    (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ x : Sample in o.models,
      Model.size (act (H.p d x.modulus i) (primeField x - fixedWeight n x)) ≤ ε := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨a,_,ha⟩ := reservoir o hd
  have ht : Tendsto (fun j => lowFee j^2 * a) atTop (𝓝 0) := by
    simpa using (lowFee_tends.pow 2).mul_const a
  have hδ : 0 < ε/3 := by positivity
  filter_upwards [ht.eventually (ge_mem_nhds hδ),H.paid] with i hi hp
  filter_upwards [H.rare hd hδ] with n hn
  filter_upwards [o.space_tends.eventually hn,o.tends.eventually_ge_atTop n,
    o.space_tends.eventually (ann_energy (w:=wheel n.factorial) hδ),
    o.span hd,ha] with x hx hm hw hs h₁
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  have h₂ := (hp d x.modulus).shape i le_rfl
  have h₃ : wheel n.factorial ∣ x.modulus := (wheel_chain hm).trans (dvd_mul_right _ _)
  have h₄ := tail_allowance (T:=fun y => A < u d x.modulus y) h₃ h₂.safe
    (fun y hy => H.below _ _ _ y (not_lt.mp hy)) h₂.symm
  change Model.size (act _ (Half.P x.modulus - wheelRaw n x.modulus)) ≤ ε
  rw [Strong.Origin.raw_eq_weight]
  exact h₄.trans (by linarith only [hx h₃,hw h₃,
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans hi])

end
end Linnik2.Blue

end

/- BlueMeanCap -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

def firstMoment : Chart := fun d X [_] => Rowan.spread X d 1

lemma first_eq [NeZero X] (d : ℕ) (y : ZMod X) : firstMoment d X y = mean d y := by
  simp only [firstMoment,Rowan.spread,mean,Finch.Lilt.pulse,Complex.norm_conj]

lemma first_sq [NeZero X] (d : ℕ) (y : ZMod X) : firstMoment d X y ^ 2 ≤ variance d X y :=
  sq_avg (envelope d y)

lemma var_lower [NeZero X] [NeZero d] {y : ZMod X}
    (hy : 0.5 ≤ variance d X y) (hf : 1-f y ≤ 0.5) :
    0.1 ≤ (variance d X * f) y := by
  have hu : (0.5:ℝ) ≤ f y := by linarith only [hf]
  exact le_trans (by norm_num : (0.1:ℝ) ≤ 0.5*0.5)
    (mul_le_mul hy hu (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.5).trans hy))

lemma var_upper [NeZero X] [NeZero d] {y : ZMod X}
    (hf : 0 ≤ f y) (hl : f y ≤ lowFee i) :
    |(variance d X * f) y| ≤ lowFee i * variance d X y := by
  have hv : 0 ≤ variance d X y := (Orbit.intensity_unit 1 y).1
  rw [Pi.mul_apply,abs_of_nonneg (mul_nonneg hv hf),mul_comm]
  exact mul_le_mul_of_nonneg_right hl hv

theorem first_shield : Nonempty (Shield firstMoment (71651/100000) 0.71652) := by
  obtain ⟨p⟩ := lens_exists (r:=71651/100000) (s:=0.71652) (ε:=0.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun d X [_] i => variance d X * p.form i d X,?_,?_,?_,?_,?_,?_⟩
  · intro d hd ε he
    exact Rowan.mass_limit hd (by decide : 0 < 1) he
  · filter_upwards [p.path] with i hi
    intro d X _ _ _
    exact Finch.Pecan.var_path (Finch.Pecan.path_le (hi d X) (by norm_num))
  · intro d X _ _ i
    exact (Level.var d X).times (Level.lens p i)
  · intro d X _ _ i y
    exact mul_nonneg (Orbit.intensity_unit 1 y).1 (p.bounds i y).1
  · intro d X _ _ i y hy
    rw [first_eq] at hy
    exact var_upper (p.bounds i y).1 (p.below i y hy)
  filter_upwards [lowFee_tends.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<0.5/2))]
    with i hi
  intro d X _ _ y hy
  have hv := first_sq d y
  exact var_lower (by nlinarith only [hy,hv]) (p.above hi y ((first_eq d y) ▸ hy))

end
end Linnik2.Blue

end

/- BlueVarCap -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Holly (Fare)

def secondMoment : Chart := fun d X [_] => variance d X

theorem second_shield : Nonempty (Shield secondMoment (52205/100000) 0.52206) := by
  obtain ⟨p⟩ := lens_exists (r:=52205/100000) (s:=0.52206) (ε:=0.5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let B := max 1 (p.op.expense 1)
  have hB : 1 ≤ B := le_max_left ..
  let F : Chart := fun d X [_] => Finch.Laurel.applyPoly p.op (variance d X)
  have ha (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      variance d X y ∈ Set.Icc (0:ℝ) 1 := Orbit.intensity_unit 1 y
  have hf (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      F d X y ∈ Set.Icc (0:ℝ) 1 := p.safe _ (ha d X y)
  have hl (d X : ℕ) [NeZero X] (i : ℕ) : Level d (coat i (F d X)) := by
    have hh := Level.var d X
    exact ⟨fun x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.even x],
      fun hv x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.fixed hv]⟩
  refine ⟨fun d X [_] i => variance d X * coat i (F d X),?_,?_,?_,?_,?_,?_⟩
  · intro d hd ε he
    exact Orbit.prime_mass hd (by decide : 0 < 1) he
  · obtain ⟨m,hm⟩ := eventually_atTop.mp (charge_late hB)
    filter_upwards [eventually_ge_atTop m] with i hi
    intro d X _ _ _
    have hw : Fare (F d X) B := (Fare.rule X).mono
      (Finch.Laurel.run (Fare.rule X) (Finch.Pecan.fare_var d X) p.op) (le_max_right ..)
    refine Finch.Pecan.var_path (p:=fun j => coat j (F d X))
      ⟨fun j hj => ⟨(hl d X j).even,hm _ (hi.trans hj) _ _ hw,?_,?_⟩,
        fun j _ y => tint_step (hf _ _ y) j⟩
    · intro y
      have h := tint_safe (hf d X y) j
      exact (abs_of_nonneg h.1).le.trans h.2
    intro y hy
    have hy' : 0 ≤ mean d y := expect_nonneg fun _ _ => norm_nonneg _
    linarith only [hy,hy']
  · intro d X _ _ i
    exact (Level.var d X).times (hl _ _ _)
  · intro d X _ _ i y
    exact mul_nonneg (ha d X y).1 (tint_safe (hf d X y) i).1
  · intro d X _ _ i y hy
    exact var_upper (tint_safe (hf d X y) i).1
      (tint_low (hf d X y) (p.low _ (ha d X y) hy) i)
  filter_upwards [lowFee_tends.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<0.5/2))]
    with i hi
  intro d X _ _ y hy
  have h := p.high _ (ha d X y) _ hy (by change variance d X y - variance d X y ≤ _
                                         rw [sub_self]; norm_num)
  exact var_lower ((by norm_num : (0.5:ℝ) ≤ 0.52206).trans hy)
    ((tint_high (hf d X y) h.1 i).trans ((add_le_add h.2 hi).trans_eq (add_halves _)))

end
end Linnik2.Blue

end

/- JettyWrap -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

def fan (c : J → G) (t : J → G → ℝ) (u : G → ℝ) : G → ℝ :=
  fun x => 𝔼 j, t j x * u (x+c j)

def multiInner (a : I → G) (c : J → G) (T₀ : J → G → ℝ) (u : G → ℝ) (i : I) (x : G) :=
  𝔼 j, T₀ j (x-a i-c j)*u (x-c j)

def multiWrap (a : I → G) (c : J → G) (T₀ : J → G → ℝ) (W₀ u v : G → ℝ) :=
  𝔼 i, 𝔼 x, W₀ (x-a i) * v (x-a i) * multiInner a c T₀ u i x

lemma multiWrap_sq (hw : ∀ x, 0 ≤ W₀ x) (hm : (𝔼 x, W₀ x) = 1)
    (hv : ∀ x, |v x| ≤ 1) (a : I → G) (c : J → G) (T₀ : J → G → ℝ) (u : G → ℝ) :
    multiWrap a c T₀ W₀ u v ^ 2 ≤ 𝔼 i, 𝔼 x, W₀ (x-a i) * multiInner a c T₀ u i x ^ 2 := by
  refine (Model.sq_avg _).trans (expect_le_expect fun i _ => ?_)
  have he : (𝔼 x, W₀ (x-a i)) = 1 := by
    simp only [sub_eq_add_neg,mean_shift,hm]
  exact pair_cut (fun x => hw (x-a i)) he (fun x => hv (x-a i))

end
end Linnik2.Pier

end

/- JettyOpen -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

def multiColumn (a : I → G) (c : J → G) (T₀ : J → G → ℝ) (W₀ : G → ℝ) (x : G)
    (t : Bool → J) (i : I) :=
  W₀ (x-a i) * ∏ j, T₀ (t j) (x-a i-c (t j))

lemma multiUnfold (a : I → G) (c : J → G) (T₀ : J → G → ℝ) (W₀ u : G → ℝ) :
    (𝔼 i, 𝔼 x, W₀ (x-a i) * multiInner a c T₀ u i x ^ 2) =
      𝔼 x, 𝔼 t, topRow c u x t * 𝔼 i, multiColumn a c T₀ W₀ x t i := by
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  simp only [multiInner,square_bool,prod_mul_distrib,mul_expect,topRow,multiColumn]
  rw [expect_comm]
  exact expect_congr rfl fun t _ => expect_congr rfl fun i _ => by ring

lemma multiWrap_eq (a : I → G) (c : J → G) (T₀ : J → G → ℝ) (W₀ u v : G → ℝ) :
    Model.pair (shift a u) (fan c T₀ (W₀*v)) = multiWrap a c T₀ W₀ u v := by
  simp only [Model.pair,fan,Pi.mul_apply,shift_at,expect_mul_expect,multiWrap,multiInner]
  simp only [mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm,expect_comm (f:=fun x j => W₀ (x-a i)*v (x-a i)*
    (T₀ j (x-a i-c j)*u (x-c j)))]
  refine expect_congr rfl fun j _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (a i + c j)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [show x+(a i+c j)-a i = x+c j by abel,
    show x+(a i+c j)-c j = x+a i by abel,add_sub_cancel_right]
  ring

end
end Linnik2.Pier

end

/- JettyColumns -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

omit [Fintype J] [Fintype G] in
lemma multiColumn_sq (hu : ∀ x, |u x| ≤ 1) (a : I → G) (c : J → G)
    (T₀ : J → G → ℝ) (W₀ : G → ℝ) (x : G) (t : Bool → J) :
    (topRow c u x t * (𝔼 i, multiColumn a c T₀ W₀ x t i)) ^ 2 ≤
      𝔼 r : Bool → I, ∏ k, multiColumn a c T₀ W₀ x t (r k) := by
  rw [mul_pow,←square_bool (multiColumn a c T₀ W₀ x t)]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (topRow_bound hu c x t) 2

def multiPlanks (a : I → G) (c : J → G) (T₀ : J → G → ℝ) (W₀ : G → ℝ)
    (r : Bool → I) (t : Bool → J) (x : G) :=
  ∏ k, multiColumn a c T₀ W₀ x t (r k)

lemma multiWrap_four (hw : ∀ x, 0 ≤ W₀ x) (hm : (𝔼 x, W₀ x) = 1)
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ x, |v x| ≤ 1) (a : I → G) (c : J → G)
    (T₀ : J → G → ℝ) :
    Model.pair (shift a u) (fan c T₀ (W₀*v)) ^ 4 ≤
      𝔼 r, 𝔼 t, 𝔼 x, multiPlanks a c T₀ W₀ r t x := by
  have he := multiWrap_sq hw hm hv a c T₀ u
  rw [multiUnfold] at he
  rw [multiWrap_eq,show 4=2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) he 2).trans ?_
  have hi (x : G) : (𝔼 t, topRow c u x t * 𝔼 i, multiColumn a c T₀ W₀ x t i) ^ 2 ≤
      𝔼 t, 𝔼 r, multiPlanks a c T₀ W₀ r t x :=
    (Model.sq_avg _).trans (expect_le_expect fun t _ => multiColumn_sq hu a c T₀ W₀ x t)
  refine (Model.sq_avg _).trans ((expect_le_expect fun x _ => hi x).trans ?_)
  rw [expect_comm,expect_comm (f:=fun r t => 𝔼 x, multiPlanks a c T₀ W₀ r t x)]
  exact expect_le_expect fun t _ => (expect_comm ..).le

end
end Linnik2.Pier

end
