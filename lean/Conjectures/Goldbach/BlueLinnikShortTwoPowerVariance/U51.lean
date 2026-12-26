import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U50
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger051 for the common LinnikFiveUnconditional environment.

/- JettyVeil -/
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

omit [Fintype J]

def multiVeil (g : J → ZMod X → ℝ) (t : Bool → J) (s : Node → ℤ) (x : ℤ) :=
  ∏ e : Pair, g (t e.2) (((x+s (e.1,some e.2)):ℤ):ZMod X)

lemma multiVeil_cycle {g : J → ZMod X → ℝ} (hg : ∀ j, Invariant W (g j))
    (t : Bool → J) (s : Node → ℤ) : Ram.Cycle W (multiVeil g t s) := by
  intro x y h
  refine prod_congr rfl fun i _ => int_inv (hg (t i.2)) (x:=x+s (i.1,some i.2))
    (y:=y+s (i.1,some i.2)) ?_
  rw [Int.cast_add,Int.cast_add,h]

lemma multiVeil_norm {g : J → ZMod X → ℝ} (hg : ∀ j x, |g j x| ≤ 1)
    (t : Bool → J) (s : Node → ℤ) (x : ℤ) : |multiVeil g t s x| ≤ 1 := by
  rw [multiVeil,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hg _ _)

def multiWindow (w : ZMod X → ℝ) (f : J → ZMod X → ℝ)
    (t : Bool → J) (s : Node → ℤ) (x : ZMod X) :=
  (∏ i, w (x+ ↑(s (i,none)))) * ∏ e : Pair, f (t e.2) (x+ ↑(s (e.1,some e.2)))

lemma multiWindow_eq [NeZero X] (hw : wheel q.factorial ∣ X) (hm : wheel m.factorial ∣ X)
    (hn : wheel n.factorial ∣ X) (g : J → ZMod X → ℝ) (t : Bool → J)
    (s : Node → ℤ) (x : ZMod X) :
    multiWindow (wheelRaw m X) (fun j => g j * (wheelRaw n X-wheelRaw q X)) t s x =
      multiVeil g t s x.val * multiple (wheel q.factorial) (wheel m.factorial)
        (wheel n.factorial) s x.val := by
  simp only [multiWindow,Pi.mul_apply,Pi.sub_apply,multiVeil,multiple,Int.cast_add,Int.cast_natCast,
    ZMod.natCast_zmod_val,reduce_stamp hw,reduce_stamp hm,reduce_stamp hn,prod_mul_distrib]
  ring

end
end Linnik2.Pier

end

/- JettyWindow -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

omit [Fintype J] in
lemma multiWindow_le [NeZero X] {g : J → ZMod X → ℝ} (h₀ : q ≤ m) (h₁ : m ≤ n) (hn : wheel n.factorial ∣ X)
    (hg : ∀ j, Invariant (wheel q.factorial) (g j)) (hg' : ∀ j x, |g j x| ≤ 1)
    (t : Bool → J) (s : Node → ℤ) :
    (𝔼 x, multiWindow (wheelRaw m X) (fun j => g j*(wheelRaw n X-wheelRaw q X)) t s x) ≤
      (Fintype.card Form:ℝ) * fee (wheel q.factorial) (wheel n.factorial) s := by
  let : NeZero (wheel q.factorial) := ⟨(wheel_pos (Nat.factorial_pos q)).ne'⟩
  have hm := (wheel_chain h₁).trans hn
  simp_rw [multiWindow_eq ((wheel_chain h₀).trans hm) hm hn g]
  have he := multiple_bound (multiVeil_cycle hg t s) (multiVeil_norm hg' t s)
    (wheel_chain h₀) (wheel_chain h₁) hn s
  rw [to_expect] at he
  exact (le_abs_self _).trans he

lemma multiPlanks_drift (d h b j X : ℕ) (κ : ℤ) (g : Fin (span b X) → ZMod X → ℝ) (z : ZMod X → ℝ)
    (r : Bool → Fin (span d X)) (t : Bool → Fin (span b X)) (x : ZMod X) :
    multiPlanks (ray X d h) (fun i => ray X b j i - (κ:ZMod X)) g z r t x =
      multiWindow z g t (points (rays d h X) (fun i => rays b j X i - κ) r t) x := by
  simp only [multiPlanks,multiColumn,multiWindow,points,branch,sub_zero,Int.cast_neg,Int.cast_sub,
    rays,beam,Int.cast_natCast,ray,prod_mul_distrib,Fintype.prod_prod_type]
  simp only [sub_eq_add_neg,add_assoc]

end
end Linnik2.Pier

end

/- JettySmall -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

theorem fan_small (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ κ : ℤ, ∀ χ : Fin (span b X) → ZMod X → ℝ,
      (∀ r, Invariant (wheel q.factorial) (χ r)) → (∀ r x, |χ r x| ≤ 1) →
      ∀ f g : ZMod X → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |Model.pair (shift (ray X d h) f)
        (fan (fun i => ray X b j i - (κ:ZMod X))
          (fun r => χ r*(wheelRaw n X-wheelRaw q X)) (wheelRaw m X*g))| ≤ ε := by
  have hD : 0 < (Fintype.card Form:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  filter_upwards [drift_fee hd hh hb hj (div_pos (pow_pos he 4) hD)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq (wheel n.factorial)] with X hx
  intro _ hn κ χ hi hχ f g hf hg
  have hw := (wheel_chain h₁).trans hn
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) he.le
  rw [Even.pow_abs (by decide : Even 4)]
  refine (multiWrap_four (raw_nn m X) (raw_mean hw) hf hg _ _ _).trans
    (le_trans ?_ ((le_div_iff₀' hD).mp (hx κ)))
  simp only [drift,mul_expect,multiPlanks_drift]
  exact expect_le_expect fun _ _ => expect_le_expect fun t _ =>
    multiWindow_le h₀ h₁ hn hi hχ t _

end
end Linnik2.Pier

end

/- JettyBack -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

def fanBack (c : J → G) (χ : J → G → ℝ) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun f x := 𝔼 j, χ j (x-c j) * f (x-c j)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply,mul_add,expect_add_distrib]
  map_smul' a f := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ a,mul_expect]

omit [Fintype G] in
lemma fanBack_apply (c : J → G) (χ : J → G → ℝ) (f : G → ℝ) (x : G) :
    fanBack c χ f x = 𝔼 j, χ j (x-c j)*f (x-c j) := rfl

lemma fan_pair (c : J → G) (χ : J → G → ℝ) (u v w z : G → ℝ) :
    Model.pair v (w*fanBack c χ (z*u)) =
      Model.pair u (fan c (fun i => χ i*z) (w*v)) := by
  simp only [Model.pair,fanBack_apply,Pi.mul_apply,fan,mul_expect]
  rw [expect_comm,expect_comm (f:=fun x i => u x*(χ i x*z x*(w (x+c i)*v (x+c i))))]
  refine expect_congr rfl fun i _ => ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (c i)) _ _ fun x => by
    simp only [Equiv.coe_addRight,add_sub_cancel_right]
    ring

lemma fan_move [NeZero X] (hw : wheel m.factorial ∣ X)
    (g : ZMod X → ℝ) (a : J → ZMod X) (χ : J → ZMod X → ℝ) (κ : ℤ) :
    fan a χ (returnTo (wheelRaw m X) (κ:ZMod X)*g) =
      fan (fun i => a i - (κ:ZMod X)) χ (wheelRaw m X * fun x => g (x+κ)) := by
  funext x
  refine expect_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply,returnTo]
  rw [←raw_neg hw (κ-(x+a i)),neg_sub,add_sub_assoc,add_assoc x (a i-κ),
    sub_add_cancel]

end
end Linnik2.Pier

end

/- JettyMass -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

theorem fan_mass (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ c : ZMod X, ∀ χ : Fin (span d X) → ZMod X → ℝ,
      (∀ i, Invariant (wheel q.factorial) (χ i)) → (∀ i x, |χ i x| ≤ 1) →
      ∀ f ∈ Cube (ZMod X) D,
      Model.mass (returnTo (wheelRaw m X) c * fanBack (ray X d h) χ
        ((wheelRaw n X-wheelRaw q X) * shift (ray X b j) f)) ≤ ε := by
  filter_upwards [fan_small hb hj hd hh (div_pos he hD)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq m n h₀ h₁] with X hx
  intro _ hn c χ hi hχ f hf
  rw [←one_mul (Model.mass _)]
  refine l1 zero_le_one fun g hg => ?_
  have hf' : ∀ x, |(D⁻¹ • f) x| ≤ 1 := by
    intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hD)]
    exact (inv_mul_le_iff₀ hD).mpr (by rw [mul_one];exact cube.mp hf _)
  have hw := (wheel_chain h₁).trans hn
  have he' := hx hn (c.val:ℤ) χ hi hχ _ (fun x => g (x+((c.val:ℤ):ZMod X))) hf'
    (fun x => cube.mp hg _)
  rw [←fan_move hw g (ray X d h) (fun i => χ i * (wheelRaw n X-wheelRaw q X)) (c.val:ℤ),
    Int.cast_natCast,ZMod.natCast_zmod_val,map_smul] at he'
  simp only [Model.pair,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_expect,abs_mul,
    abs_of_pos (inv_pos.mpr hD)] at he'
  have hd' := (inv_mul_le_iff₀ hD).mp he'
  rw [mul_div_cancel₀ _ hD.ne'] at hd'
  rw [fan_pair]
  exact hd'

end
end Linnik2.Pier

end

/- JettySeries -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

omit [Fintype G] in
lemma fanBack_weight (c : J → G) (t : J → G → ℝ) (f g h : G → ℝ) :
    fanBack c t (f*(g*h)) = fanBack c (fun j => t j*g) (f*h) := by
  funext x
  simp only [fanBack_apply,Pi.mul_apply]
  exact expect_congr rfl fun _ _ => by ring

theorem series_fan (hd : 0 < d) (hh : 0 < h) (hb : 0 < b)
    {α : J → ℕ} (hα : ∀ i, 0 < α i) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ c : ZMod X, ∀ t : Fin (span d X) → ZMod X → ℝ,
      (∀ i, Invariant (wheel q.factorial) (t i)) → (∀ i x, |t i x| ≤ 1) →
      ∀ χ y : J → ZMod X → ℝ,
      (∀ i, Invariant (wheel q.factorial) (χ i)) → (∀ i x, |χ i x| ≤ 1) →
      (∀ i, y i ∈ Cube (ZMod X) D) →
      Model.mass (returnTo (wheelRaw m X) c * fanBack (ray X d h) t
        ((wheelRaw n X-wheelRaw q X) * series b α χ y)) ≤ ε := by
  let δ := ε/((Fintype.card J:ℝ)+1)
  have hp : 0 < δ := by unfold δ;positivity
  filter_upwards [eventually_all.mpr (fun i => fan_mass hd hh hb (hα i) hD hp)] with q hq
  intro m n h₀ h₁
  filter_upwards [eventually_all.mpr (fun i => hq i m n h₀ h₁)] with X hx
  intro _ hn c t ht ht' χ y hi hχ hy
  have H (i : J) : Model.mass (returnTo (wheelRaw m X) c * fanBack (ray X d h) t
      ((wheelRaw n X-wheelRaw q X) * (χ i * shift (ray X b (α i)) (y i)))) ≤ δ := by
    rw [fanBack_weight]
    apply hx i hn c _ _ _ _ (hy i)
    · intro r x y
      simp only [Pi.mul_apply,ht r x y,hi i x y]
    exact fun r x => (abs_mul ..).trans_le
      ((mul_le_mul (ht' r x) (hχ i x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine le_trans (b:=∑ i, Model.mass (returnTo (wheelRaw m X) c * fanBack (ray X d h) t
      ((wheelRaw n X-wheelRaw q X) * (χ i * shift (ray X b (α i)) (y i))))) ?_
    ((sum_le_sum fun i _ => H i).trans ?_)
  · simp only [Model.mass,series,mul_sum,map_sum,Finset.sum_apply,←expect_sum_comm]
    exact expect_le_expect fun _ _ => abs_sum_le_sum_abs ..
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end
end Linnik2.Pier

end

/- CableFreeze -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

abbrev ColorAt (d : ℕ) (x : Sample) := Fin (span d x.modulus) → x.Func

def PeriodicRow {x : Sample} (q : ℕ) (t : ColorAt d x) :=
  (∀ i, Invariant (wheel q.factorial) (t i)) ∧ ∀ i z, |t i z| ≤ 1

def shiftTrace (d H : ℕ) (x : Sample) (t : ColorAt d x) (z u : x.Func) :=
  fanBack (ray x.modulus d H) t (z * (1+u))

lemma shiftTrace_sub (d H : ℕ) (x : Sample) (t : ColorAt d x) (y z u : x.Func) :
    shiftTrace d H x t z u - shiftTrace d H x t y u =
      fanBack (ray x.modulus d H) t ((z-y) * (1+u)) := by
  rw [shiftTrace,shiftTrace,sub_mul,map_sub]

theorem FromTrain.freeze_row (hV : FromTrain 𝒱 s (k+1) V) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < H) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ᶠ x in 𝒱,
    ∀ c : x.Space, ∀ t : ColorAt d x, PeriodicRow q t →
    Model.mass (returnTo (wheelRaw m x.modulus) c * (shiftTrace d H x t (liveWeight x) (V x) -
      shiftTrace d H x t (fixedWeight q x) (V x))) ≤ ε := by
  obtain ⟨Q,i,D,_,hf⟩ := hV
  have hb := Nat.factorial_pos Q.stage
  have hu : 0 < 1+Q.radius := add_pos zero_lt_one Q.pos
  have hl := series_fan hd hh hb (fun j => (Q.direction_bounds k j).1) hu he
  filter_upwards [hl,eventually_ge_atTop i] with q hq hi
  intro m hm
  have h₀ := o.on_ring (P₀:=fun n X [_] => ∀ c : ZMod X,
      ∀ t : Fin (span d X) → ZMod X → ℝ, (∀ i, Invariant (wheel q.factorial) (t i)) →
      (∀ i z, |t i z| ≤ 1) → ∀ χ y :
      Option (Table (k+1) Q.count) → ZMod X → ℝ,
      (∀ j, Invariant (wheel q.factorial) (χ j)) → (∀ j z, |χ j z| ≤ 1) →
      (∀ j, y j ∈ Cube (ZMod X) (1+Q.radius)) →
      Model.mass (returnTo (wheelRaw m X) c * fanBack (ray X d H) t
        ((wheelRaw n X-wheelRaw q X) * series Q.stage.factorial (Q.directions k) χ y)) ≤ ε)
      ((eventually_ge_atTop m).mono fun n hn => hq m n hm hn)
  filter_upwards [h₀.filter_mono hv,hf,(o.span hb).filter_mono hv] with x hx hy hs
  obtain ⟨u,z,hu,_,hz,heq⟩ := hy
  let : NeZero (span Q.stage.factorial x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,y,h₁,h₂,h₃,h₄⟩ := pack_shade hu hz hi
  intro c t ht
  rw [shiftTrace_sub,heq,h₄]
  exact hx c t ht.1 ht.2 f y h₁ h₂ h₃

end
end Linnik2.Cubes.Full.Half

end

/- CableBound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

lemma fan_le {G : Type*} [AddCommGroup G] [Fintype G] (a : I → G)
    {t : I → G → ℝ} (ht : ∀ i x, |t i x| ≤ 1) {v u : G → ℝ}
    (hv : ∀ x, 0 ≤ v x) (hu : u ∈ Cube G D) (x : G) :
    |fanBack a t (v*u) x| ≤ shift (-a) v x * D := by
  rw [fanBack_apply,shift_at,expect_mul]
  refine (abs_expect_le _ _).trans (expect_le_expect fun i _ => ?_)
  rw [Pi.mul_apply,abs_mul,Pi.neg_apply,←sub_eq_add_neg]
  refine (mul_le_of_le_one_left (abs_nonneg _) (ht i _)).trans ?_
  rw [abs_mul,abs_of_nonneg (hv _)]
  exact mul_le_mul_of_nonneg_left (cube.mp hu _) (hv _)

lemma shiftTrace_compare (d H : ℕ) (x : Sample) (hV : ∀ y, |V x y| ≤ D)
    {u : ColorAt d x} (hu : PeriodicRow q u) (z : x.Space) :
    |(shiftTrace d H x u (liveWeight x) (V x) - shiftTrace d H x u (fixedWeight q x) (V x)) z| ≤
      (1+D)*(ground d H x z + terrain q x.modulus d H z) := by
  have hf : (1+V x) ∈ Cube x.Space (1+D) := by
    refine cube.mpr fun y => ?_
    rw [Pi.add_apply,Pi.one_apply]
    exact (abs_add_le ..).trans (by rw [abs_one];exact add_le_add_right (hV _) _)
  rw [Pi.sub_apply,shiftTrace,shiftTrace]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (fan_le _ hu.2 (raw_nn _ _) hf z) (fan_le _ hu.2 (raw_nn _ _) hf z)).trans_eq
    (by rw [←add_mul,mul_comm];rfl)

end
end Linnik2.Cubes.Full.Half

end

/- CableRows -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {F Z : Dom n N → ℝ}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

theorem FromTrain.square_row (hV : FromTrain 𝒱 s (k+1) V)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < H) (ht : 0 < t) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i : ℕ, ∀ᶠ x in 𝒱,
      ∀ c : x.Space, ∀ u : ColorAt d x, PeriodicRow q u →
        wsize (returnTo (wPair m i t j x) c) (shiftTrace d H x u (liveWeight x) (V x) -
          shiftTrace d H x u (fixedWeight q x) (V x)) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o.find_refRates hd hh ht hj
  obtain ⟨D,hD,hu⟩ := hV.cube
  let R := 2*(C+(2*(1+D))^5*(C+C))/ε
  have hr : 0 < R := by unfold R;positivity
  have hR : C+(2*(1+D))^5*(C+C) ≤ R*ε/2 := by
    unfold R
    rw [div_mul_cancel₀ _ he.ne',mul_div_cancel_left₀ _ (by norm_num)]
  filter_upwards [hV.freeze_row hv hd hh (show 0 < R*ε/(2*R^4) by positivity)] with q hq
  intro m hm i
  filter_upwards [hu,hq m hm,(hc m i q).filter_mono hv] with x hx hy hz
  intro c u hu
  exact dock_average (hz c) (by positivity) hr hR (shiftTrace_compare d H x hx hu) (hy c u hu)

end
end Linnik2.Cubes.Full.Half

end

/- BuoyMixin -/
section
namespace Linnik2.Sail
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w y f g : G → ℝ} {M t q r s C D ε δ : ℝ}

variable {u v G₀ z h : G → ℝ} {L B R η K x y₀ u₀ z₀ : ℝ}

variable [Fintype G]

lemma rate_column (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x) (hy : ∀ x, 0 ≤ y x)
    (hv : ∀ x, 0 ≤ v x) (hl : 0 < L) (hr : 0 < R) (hb' : ∀ x, b x ≤ B)
    (a : ι → G) (f : G → ℝ)
    (hcol : ∀ x, u x^2 ≤ shift (-a) w x * shift (-a) (w*f^2) x)
    (hg : ∀ x, |g x| ≤ L * shift (-a) w x) :
    wsize (b*y^2) g ≤ pair (fun z => b z * rate R (y z) (v z)) (shift (-a) (w*f^2)) +
      2*L*R^3*B * Model.mass (g - u) +
      2*L^2*R^3*B * Model.mass (shift (-a) w - v) +
      L^2/R * (pair b (y^5) + pair b ((shift (-a) w)^5)) := by
  simp only [wsize,Model.pair,Model.mass,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,
    ←expect_add_distrib,mul_expect]
  refine expect_le_expect fun x _ => ?_
  have ht := shift_positive (-a) hw x
  have hz : ∀ z, 0 ≤ (w*f^2) z := fun z => mul_nonneg (hw z) (sq_nonneg _)
  have hs := rate_scalar hl hr ht (hy x) (hv x) (shift_positive (-a) hz x)
    (hg x) (hcol x)
  have h₀ : 0 ≤ 2*L*R^3*|g x-u x| +
      2*L^2*R^3*|shift (-a) w x-v x| := by positivity
  linarith only [mul_le_mul_of_nonneg_left hs (hb x),mul_le_mul_of_nonneg_right (hb' x) h₀]

end
end Linnik2.Sail

end

/- PoolColumn -/
section
namespace Linnik2.Sail
open Finset Real Filter Model Cubes Cubes.AP Cubes.Full Cubes.Full.Half Wheel Cubes.Full.Strong.Origin
open scoped BigOperators Classical
noncomputable section

variable {X n m q d h t j k r : ℕ} {C D ε η L : ℝ}

variable {s p i : ℕ} {B R M K δ A : ℝ} {w b y z f v u g : ZMod X → ℝ}
variable {ι : Type*} [Fintype ι] {a : ι → ZMod X}

variable [NeZero X]

theorem Rated.column (hi : Rated a w b y v C) (hp : AlignedAt q b y v)
    (ht : Terms C ε M δ D L R η B K) (hl : 0 < L)
    (hb : 0 < B) (hb' : ∀ x, b x ≤ B)
    (hz : Budget (wheel q.factorial) w z 5)
    (ha : Allowance q w (z-f) η) (hf : ∀ x, |f x| ≤ D)
    (hδ : wsize w (z-f) ≤ δ)
    (hg : ∀ x, |g x| ≤ L * shift (-a) w x)
    (hcol : ∀ x, u x^2 ≤ shift (-a) w x * shift (-a) (w*(z-f)^2) x)
    (he : Model.mass (g - u) ≤ K)
    (hc : Model.mass (shift (-a) w - v) ≤ K) :
    wsize (b*y^2) g ≤ ε := by
  have hr := ht.large
  have hm := ht.main
  have ht₁ := hi.bound hp hr hm hz ha hf hδ
  have ht₂ := rate_column hi.left hi.right hi.first hi.comp hl hr hb' a (z-f) hcol hg
  have hlow : 2*L*R^3*B * Model.mass (g - u) +
      2*L^2*R^3*B * Model.mass (shift (-a) w - v) ≤ ε/3 :=
    le_trans (by gcongr) ht.flat
  have hhigh := mul_le_mul_of_nonneg_left (add_le_add hi.terrain hi.opposed)
    (show 0 ≤ L^2/R by positivity)
  apply le_of_mul_le_mul_left _ hm
  linarith only [ht₁,ht.extra,ht.initial,ht.trim,ht.high,
    mul_le_mul_of_nonneg_left ht₂ hm.le,mul_le_mul_of_nonneg_left hlow hm.le,
    mul_le_mul_of_nonneg_left hhigh hm.le]

end
end Linnik2.Sail

end

/- RopeBlock -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def shareBlock (n m b : ℕ) := ((m:ℝ)*b / n)

lemma shareBlock_nn (n m b : ℕ) : 0 ≤ shareBlock n m b := by unfold shareBlock;positivity

lemma shareBlock_le [NeZero n] (h : m*b ≤ n) : shareBlock n m b ≤ 1 := by
  have h₀ := NeZero.pos n
  rw [shareBlock,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

lemma block_sum (h : m*b ≤ n) (u : Fin n → ℝ) (hu : ∀ i : Fin n, m*b ≤ i.val → u i = 0) :
    (∑ i, u i) = ∑ i : Fin m, ∑ r : Fin b, u ((finProdFinEquiv (i,r)).castLE h) := by
  have hf : (∑ i : Fin n, u i) = ∑ i : Fin n with i.val < m*b, u i :=
    (sum_subset (filter_subset ..) (by
      intro i hi hi'
      exact hu i (le_of_not_gt fun h' => hi' (mem_filter.mpr ⟨hi,h'⟩)))).symm
  rw [hf,←Fintype.sum_prod_type (fun e : Fin m × Fin b => u ((finProdFinEquiv e).castLE h))]
  symm
  refine sum_bij (fun e _ => (finProdFinEquiv e).castLE h)
    (fun e _ => mem_filter.mpr ⟨mem_univ _,(finProdFinEquiv e).isLt⟩) ?_ ?_ (fun _ _ => rfl)
  · intro a _ c _ he
    exact finProdFinEquiv.injective (Fin.ext (congrArg (@Fin.val n) he))
  · intro i hi
    let v : Fin (m*b) := ⟨i.val,(mem_filter.mp hi).2⟩
    exact ⟨finProdFinEquiv.symm v,mem_univ _,by rw [Equiv.apply_symm_apply];rfl⟩

lemma block_expect [NeZero m] [NeZero b] [NeZero n] (h : m*b ≤ n) (u : Fin n → ℝ)
    (hu : ∀ i : Fin n, m*b ≤ i.val → u i = 0) :
    (𝔼 i, u i) = shareBlock n m b *
      (𝔼 r : Fin b, 𝔼 i : Fin m, u ((finProdFinEquiv (i,r)).castLE h)) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,←sum_div]
  rw [block_sum h u hu,sum_comm,shareBlock]
  have hn := NeZero.pos n
  have hm := NeZero.pos m
  have hb := NeZero.pos b
  field_simp

end
end Linnik2.Cubes.Full.Half

end

/- RopeLane -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def stagger (d H : ℕ) (r : Fin b) := H * 2^(d*r.val)

lemma stagger_pos (d : ℕ) (hh : 0 < H) (r : Fin b) : 0 < stagger d H r := by
  unfold stagger; positivity

def splitRow (d H : ℕ) (x : Sample) [NeZero b] (u : Fin b → x.Func) : ColorAt d x :=
  fun i y => if i.val < span (d*b) x.modulus*b
    then u ⟨i.val % b,Nat.mod_lt _ (NeZero.pos b)⟩ (y+ray x.modulus d H i)
    else 0

def BoundedRows (u : Fin b → x.Func) := ∀ i y, |u i y| ≤ 1

def GoodRows (q : ℕ) (u : Fin b → x.Func) :=
  (∀ i, Invariant (wheel q.factorial) (u i)) ∧ BoundedRows u

lemma splitRow_periodic (d H : ℕ) [NeZero b] {u : Fin b → x.Func}
    (hu : GoodRows q u) : PeriodicRow q (splitRow d H x u) := by
  constructor
  · intro i y z
    simp only [splitRow]
    split
    · rw [add_right_comm]
      exact hu.1 _ _ _
    · rfl
  · intro i y
    rw [splitRow]
    split
    · exact hu.2 _ _
    · norm_num

lemma ray_stagger (hd : 0 < d) (hb : 0 < b) (i : Fin (span (d*b) X)) (r : Fin b) :
    ray X d H ((finProdFinEquiv (i,r)).castLE (stride_compare hd hb X).1) =
      ray X (d*b) (stagger d H r) i := by
  change (↑(H*2^(d*(r.val+b*i.val)+1) : ℕ) : ZMod X) = _
  rw [mul_add,←mul_assoc d b,add_assoc,pow_add,←mul_assoc]
  rfl


end
end Linnik2.Cubes.Full.Half

end

/- RopeBack -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def mixScale (x : Sample) (d b : ℕ) :=
  shareBlock (span d x.modulus) (span (d*b) x.modulus) b

def mixRows (d : ℕ) (x : Sample) (u v : Fin b → x.Func) : x.Func :=
  fun y => mixScale x d b * (𝔼 i, u i y * v i y)

def laneBack (x : Sample) (d H : ℕ) (w : x.Func) (i : Fin b) :=
  shift (-(ray x.modulus (d*b) (stagger d H i))) w

lemma splitRow_item [NeZero b] (hd : 0 < d) (u : Fin b → x.Func)
    (i : Fin (span (d*b) x.modulus)) (r : Fin b) (y : x.Space) :
    let l := (finProdFinEquiv (i,r)).castLE (stride_compare hd (NeZero.pos b) x.modulus).1
    splitRow d H x u l (y-ray x.modulus d H l) = u r y := by
  intro l
  have hl : l.val < span (d*b) x.modulus*b := (finProdFinEquiv (i,r)).isLt
  have he : (⟨l.val % b,Nat.mod_lt _ (NeZero.pos b)⟩ : Fin b) = r := by
    apply Fin.ext
    change (r.val+b*i.val) % b = r.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]
  rw [splitRow,ite_eq_left hl,he,sub_add_cancel]

variable [NeZero b] [NeZero (span d x.modulus)] [NeZero (span (d*b) x.modulus)]

lemma splitRow_back (hd : 0 < d) (u : Fin b → x.Func) (w : x.Func) (H : ℕ) :
    fanBack (ray x.modulus d H) (splitRow d H x u) w =
      mixRows d x u (laneBack x d H w) := by
  funext y
  rw [fanBack_apply,block_expect (stride_compare hd (NeZero.pos b) x.modulus).1]
  · unfold mixRows mixScale
    congr 1
    refine expect_congr rfl fun r _ => ?_
    rw [laneBack,shift_at,mul_expect]
    refine expect_congr rfl fun i _ => ?_
    rw [splitRow_item hd,ray_stagger hd (NeZero.pos b),Pi.neg_apply,sub_eq_add_neg]
  · intro i hi
    rw [splitRow,ite_eq_right (not_lt_of_ge hi),zero_mul]

end
end Linnik2.Cubes.Full.Half

end

/- RopeLimit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

lemma fan_cost {G : Type*} [AddCommGroup G] (a : I → G) {t : I → G → ℝ}
    (ht : ∀ i x, |t i x| ≤ 1) {w : G → ℝ} (hw : ∀ x, 0 ≤ w x) (v : G → ℝ) (x : G) :
    fanBack a t (w*v) x ^ 2 ≤ shift (-a) w x * shift (-a) (w*v^2) x := by
  have hh : |fanBack a t (w*v) x| ≤ shift (-a) (w * fun y => |v y|) x := by
    rw [fanBack_apply,shift_at]
    refine (abs_expect_le _ _).trans (expect_le_expect fun i _ => ?_)
    rw [abs_mul,Pi.neg_apply,←sub_eq_add_neg]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ht i _)).trans ?_
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hw _),Pi.mul_apply]
  have h₀ := shift_cost (-a) hw (fun y => |v y|) x
  have he : (fun y => |v y|)^2 = v^2 := by funext y;exact sq_abs (v y)
  rw [he] at h₀
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans h₀

lemma mix_sub (d : ℕ) (x : Sample) (t u v : Fin b → x.Func) :
    mixRows d x t u - mixRows d x t v = mixRows d x t (u-v) := by
  funext y
  simp only [Pi.sub_apply,mixRows,←mul_sub,←expect_sub_distrib]

end
end Linnik2.Cubes.Full.Half

end

/- RopeMass -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

lemma mix_abs (u v : Fin b → x.Func) (hu : BoundedRows u) (d : ℕ) (y : x.Space) :
    |mixRows d x u v y| ≤ mixScale x d b * (𝔼 i, |v i y|) := by
  have ht : 0 ≤ mixScale x d b := shareBlock_nn _ _ _
  rw [mixRows,abs_mul,abs_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ((abs_expect_le _ _).trans (expect_le_expect ?_)) ht
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu _ _)

lemma mix_mass [NeZero b] [NeZero (span d x.modulus)]
    (hd : 0 < d) (u v : Fin b → x.Func) (hu : BoundedRows u)
    (hv : ∀ i, Model.mass (v i) ≤ K) (hK : 0 < K) :
    Model.mass (mixRows d x u v) ≤ K := by
  have ht : 0 ≤ mixScale x d b := shareBlock_nn _ _ _
  have ht' : mixScale x d b ≤ 1 := shareBlock_le (stride_compare hd (NeZero.pos b) _).1
  refine (expect_le_expect (s:=univ) (fun y _ => mix_abs u v hu d y)).trans ?_
  rw [←mul_expect,expect_comm]
  exact (mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ => hv i) ht).trans
    (mul_le_of_le_one_left hK.le ht')

end
end Linnik2.Cubes.Full.Half

end

/- RopeCover -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable [NeZero b] [NeZero (span d x.modulus)] [NeZero (span (d*b) x.modulus)]

lemma mix_bound (hd : 0 < d) (H : ℕ) (u v : Fin b → x.Func) (hu : BoundedRows u)
    (hL : 0 ≤ L) (hv : ∀ i y, |v i y| ≤ L * ground (d*b) (stagger d H i) x y)
    (y : x.Space) : |mixRows d x u v y| ≤ L * ground d H x y := by
  let t : Fin b → x.Func := fun _ _ => 1
  have ht : GoodRows 0 t := ⟨fun _ _ _ => rfl,fun _ _ => abs_one.le⟩
  have h₀ := fan_le (ray x.modulus d H) (splitRow_periodic d H ht).2 (live_nn x)
    (show (1 : x.Func) ∈ Cube x.Space 1 from cube.mpr (fun _ => abs_one.le)) y
  rw [mul_one,mul_one,splitRow_back hd] at h₀
  have h₁ := (le_abs_self _).trans h₀
  change mixScale x d b * (𝔼 i : Fin b, 1 * ground (d*b) (stagger d H i) x y) ≤
    ground d H x y at h₁
  simp only [one_mul] at h₁
  refine (mix_abs u v hu d y).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hL))
  rw [mul_left_comm L]
  apply mul_le_mul_of_nonneg_left _ (shareBlock_nn _ _ _)
  rw [mul_expect]
  exact expect_le_expect fun i _ => hv i y

end
end Linnik2.Cubes.Full.Half

end

/- RopeLine -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def sliceLine (𝒴 : ℕ → Screen) (Z : FieldAt) (d H : ℕ) (x : Sample)
    (i : Fin b) : x.Func :=
  sliceAt (d*b) (stagger d H i) Z (𝒴 (d*b) (d*b) (stagger d H i)) x

def liveLine (V : FieldAt) (d H : ℕ) (x : Sample) (i : Fin b) : x.Func :=
  traceAt (d*b) (stagger d H i) V x

def modelLine (q : ℕ) (V : FieldAt) (d H : ℕ) (x : Sample) (i : Fin b) : x.Func :=
  fixedTrace q (d*b) (stagger d H i) V x

variable [NeZero b] [NeZero (span d x.modulus)] [NeZero (span (d*b) x.modulus)]

lemma row_live (hd : 0 < d) (H : ℕ) (V : FieldAt) (g : Fin b → x.Func) :
    shiftTrace d H x (splitRow d H x g) (liveWeight x) (V x) =
      mixRows d x g (liveLine V d H x) := by
  rw [shiftTrace,splitRow_back hd]
  congr 1
  funext i
  exact (trace_at _ _ _ _).symm

lemma row_fixed (hd : 0 < d) (H q : ℕ) (V : FieldAt) (g : Fin b → x.Func) :
    shiftTrace d H x (splitRow d H x g) (fixedWeight q x) (V x) =
      mixRows d x g (modelLine q V d H x) := by
  rw [shiftTrace,splitRow_back hd]
  congr 1
  funext i
  rw [modelLine,fixedTrace,traceRay,density,color_trivial,one_mul]
  rfl

end
end Linnik2.Cubes.Full.Half

end

/- RopeFee -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {𝒴 : ℕ → Screen} {ρ σ : ℝ} {u : ℕ}

lemma ManyMisses.sliceLine_bound (hm : ManyMisses o 𝒴) (Z : FieldAt) (hd : 0 < d)
    (hh : 0 < H) [NeZero b] (hv : ∀ z, |V x z| ≤ D) (i : Fin b) (y : x.Space) :
    |(sliceLine 𝒴 Z d H x i - liveLine V d H x i) y| ≤
      (D+6) * ground (d*b) (stagger d H i) x y :=
  ((hm (d*b)).forms (d*b) (Nat.mul_pos hd (NeZero.pos b)) le_rfl _
    (stagger_pos d hh i)).slice_bound Z x hv y

lemma ManyMisses.sliceLine_mass (hm : ManyMisses o 𝒴) (hv : RefinesAll o 𝒱)
    (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hd : 0 < d) (hh : 0 < H) (hb : 0 < b) (V : FieldAt) (hK : 0 < K) :
    ∀ᶠ x in 𝒱, ∀ i : Fin b,
      Model.mass (sliceLine 𝒴 Z d H x i - liveLine V d H x i -
        laneBack x d H (primeBase x * ((Z-1) x - V x)) i) ≤ K := by
  refine eventually_all.mpr fun i => ?_
  have h := Nat.mul_pos hd hb
  exact hZ.slice_trace (hv (d*b)) hk h (stagger_pos d hh i)
    ((hm (d*b)).forms (d*b) h le_rfl _ (stagger_pos d hh i)) V hK

end
end Linnik2.Cubes.Full.Half

end

/- RopeTurn -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {𝒴 : ℕ → Screen} {ρ σ : ℝ} {u : ℕ}

open Linnik2.Cubes.Full.Strong.Origin

lemma PieceFit.mix_preserve (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : ManyMisses o 𝒴) (hd : 0 < d) (hh : 0 < H)
    (hv' : RefinesAll o 𝒱)
    (hV : PieceFit 𝒱 Z U V i D δ σ) (hD : 0 < D) (hc : RefRates o d H u j C)
    (hp : ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ Terms C ε M δ D (D+6) R σ B K)
    (m q n b : ℕ) (hb' : 0 < b) :
    ∀ᶠ x in 𝒱, ∀ c : x.Space, ∀ g : Fin b → x.Func, GoodRows n g →
      wsize (returnTo (wPair m q u j x) c) (mixRows d x g (sliceLine 𝒴 Z d H x - liveLine V d H x)) ≤ ε := by
  have hv : (𝒱 : Filter Sample) ≤ o.models := hv' s
  have hb := zero_lt_one.trans_le (residue_ge m.factorial)
  obtain ⟨K,hK,hp'⟩ := hp _ hb
  obtain ⟨r,hr⟩ := (o.ground_approx hd hh hK).exists
  let p := m+q+r
  filter_upwards [hV.fit,hV.fee p,hZ.base_budget hv hk p,hr.filter_mono hv,
    hY.sliceLine_mass hv' hZ hk hd hh hb' V hK,(hc m q r).filter_mono hv,
    (o.tends.eventually_ge_atTop p).filter_mono hv,
    (o.span hd).filter_mono hv,(o.span (Nat.mul_pos hd hb')).filter_mono hv] with x hfit ha hz hground hm hx hn h₁ h₂
  let : NeZero b := ⟨hb'.ne'⟩
  let : NeZero (span d x.modulus) := ⟨h₁.ne'⟩
  let : NeZero (span (d*b) x.modulus) := ⟨h₂.ne'⟩
  intro c g hg
  have hw := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  have h₀ := aligned_reflect (m:=m) (q:=q) (r:=r) (by unfold p;omega)
    (by unfold p;omega) (by unfold p;omega) hw c d H u j
  refine (hx c).column (u:=fanBack (ray x.modulus d H) (splitRow d H x g)
      (primeBase x * ((Z-1) x - V x))) h₀ hp' (by positivity) hb
    (fun z => (le_abs_self _).trans (cube.mp (raw_cap m _) (c-z))) hz ha hfit.2.1 hfit.2.2
    (mix_bound hd H _ _ hg.2 (by positivity) (hY.sliceLine_bound Z hd hh hfit.2.1))
    (fan_cost _ (splitRow_periodic d H hg).2 (live_nn x) _) ?_ hground
  rw [splitRow_back hd,mix_sub]
  exact mix_mass hd _ _ hg.2 hm hK

end
end Linnik2.Cubes.Full.Half

end

/- RopeFixed -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {𝒴 : ℕ → Screen} {ρ σ : ℝ} {u : ℕ}

theorem Represents.mix_traces (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : RefinesAll o 𝒱)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : ManyMisses o 𝒴) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) Z,
      ∀ m i q b : ℕ, 0 < b → ∀ᶠ x in 𝒱,
        ∀ c : x.Space, ∀ g : Fin b → x.Func, GoodRows q g →
          wsize (returnTo (wPair m i u j x) c) (mixRows d x g (sliceLine 𝒴 Z d H x - liveLine V d H x)) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o.find_refRates hd hh ht hj
  obtain ⟨M,δ,hδ,hp⟩ := terms_choice hC he
  refine ⟨δ,hδ,fun D hD => ?_⟩
  obtain ⟨R,σ,hσ,hp'⟩ := hp D (D+6) hD (by positivity)
  exact ⟨σ,hσ,fun _ _ _ _ hV => hV.mix_preserve hZ hk hY hd hh hv hD hc hp'⟩

theorem Represents.mix_fixed (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hv : RefinesAll o 𝒱)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hY : ManyMisses o 𝒴) (hd : 0 < d) (hh : 0 < H)
    (ht : 0 < u) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ V in trains 𝒱 s (k+1) Z,
      ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ i b : ℕ, 0 < b → ∀ᶠ x in 𝒱,
        ∀ c : x.Space, ∀ g : Fin b → x.Func, GoodRows q g →
          wsize (returnTo (wPair m i u j x) c) (mixRows d x g (sliceLine 𝒴 Z d H x - modelLine q V d H x)) ≤ ε := by
  have hd' : 0 < ε/4 := by positivity
  filter_upwards [trained 𝒱 s (k+1) Z,hZ.mix_traces hv hk hY hd hh ht hj hd'] with V hV hv'
  filter_upwards [hV.square_row (hv s) hd hh ht hj hd'] with q hq
  intro m hm i b hb
  filter_upwards [hv' m i q b hb,hq m hm i,(o.span hd).filter_mono (hv s),
    (o.span (Nat.mul_pos hd hb)).filter_mono (hv s)] with x hx hx' h₁ h₂
  let : NeZero b := ⟨hb.ne'⟩
  let : NeZero (span d x.modulus) := ⟨h₁.ne'⟩
  let : NeZero (span (d*b) x.modulus) := ⟨h₂.ne'⟩
  intro c g hg
  have hy := hx c g hg
  have hy' := hx' c _ (splitRow_periodic d H hg)
  rw [row_live hd,row_fixed hd] at hy'
  rw [←mix_sub] at hy ⊢
  have hz : ∀ z, 0 ≤ returnTo (wPair m i u j x) c z := fun z =>
    mul_nonneg (raw_nn m x.modulus (c-z)) (sq_nonneg _)
  exact (dock_add hz).trans ((add_le_add (mul_le_mul_of_nonneg_left hy zero_le_two)
    (mul_le_mul_of_nonneg_left hy' zero_le_two)).trans_eq (by ring))

end
end Linnik2.Cubes.Full.Half

end

/- HullReverse -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

omit [Fintype I] [Fintype J] in
lemma multiPlanks_flip (a : I → G) (c : J → G) (t : J → G → ℝ) (v : G → ℝ)
    (r : Bool → I) (s : Bool → J) :
    (𝔼 x, multiPlanks a (-c) t v r s x) =
      𝔼 x, multiPlanks a c (fun j z => t j (-z)) (fun z => v (-z)) r s x := by
  refine Fintype.expect_equiv (Equiv.subLeft (a (r true)+a (r false))) _ _ ?_
  intro x
  have h₁ : -(a (r true)+a (r false)-x-a (r true)) = x-a (r false) := by abel
  have h₂ : -(a (r true)+a (r false)-x-a (r false)) = x-a (r true) := by abel
  unfold multiPlanks
  rw [Fintype.prod_bool,Fintype.prod_bool,mul_comm]
  simp only [multiColumn,Pi.neg_apply,Equiv.subLeft_apply,neg_sub',h₁,h₂]

end
end Linnik2.Pier

end

/- HullSmall -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

theorem fan_small_neg (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ κ : ℤ, ∀ χ : Fin (span b X) → ZMod X → ℝ,
      (∀ r, Invariant (wheel q.factorial) (χ r)) → (∀ r x, |χ r x| ≤ 1) →
      ∀ f g : ZMod X → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |Model.pair (shift (ray X d h) f)
        (fan (fun i => (-ray X b j) i - (κ:ZMod X))
          (fun r => χ r*(wheelRaw n X-wheelRaw q X)) (wheelRaw m X*g))| ≤ ε := by
  have hD : 0 < (Fintype.card Form:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  filter_upwards [drift_fee hd hh hb hj (div_pos (pow_pos he 4) hD)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq (wheel n.factorial)] with X hx
  intro _ hn κ χ hi hχ f g hf hg
  have hw := (wheel_chain h₁).trans hn
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) he.le
  rw [Even.pow_abs (by decide : Even 4)]
  refine (multiWrap_four (raw_nn m X) (raw_mean hw) hf hg _ _ _).trans
    (le_trans ?_ ((le_div_iff₀' hD).mp (hx (-κ))))
  have hq' := (wheel_chain h₀).trans hw
  let T : Fin (span b X) → ZMod X → ℝ := fun i z => χ i (-z)
  have hi' (i) : Invariant (wheel q.factorial) (T i) := by
    intro x y
    unfold T
    rw [neg_add,←mul_neg]
    exact hi _ _ _
  have ht : (fun i z => (χ i*(wheelRaw n X-wheelRaw q X)) (-z)) =
      (fun i => T i * (wheelRaw n X-wheelRaw q X)) := by
    funext i z
    simp only [T,Pi.mul_apply,Pi.sub_apply,raw_neg hn,raw_neg hq']
  have hc : (fun i => (-ray X b j) i - (κ:ZMod X)) =
      -(fun i => ray X b j i - ((-κ:ℤ):ZMod X)) := by
    funext i
    simp only [Pi.neg_apply,Int.cast_neg]
    abel
  rw [hc]
  simp_rw [multiPlanks_flip,ht,raw_neg hw]
  simp only [drift,mul_expect,multiPlanks_drift]
  exact expect_le_expect fun _ _ => expect_le_expect fun t _ =>
    multiWindow_le h₀ h₁ hn hi' (fun i z => hχ i (-z)) t _

end
end Linnik2.Pier

end

/- HullSeries -/
section
namespace Linnik2.Pier
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

open Skew.Band.Mean Model
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}

variable {G : Type*} [AddCommGroup G] [Fintype G] {a : I → G} {c : J → G}
variable {u v W₀ : G → ℝ}

theorem fan_mass_neg (hd : 0 < d) (hh : 0 < h) (hb : 0 < b) (hj : 0 < j)
    (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ c : ZMod X, ∀ χ : Fin (span d X) → ZMod X → ℝ,
      (∀ i, Invariant (wheel q.factorial) (χ i)) → (∀ i x, |χ i x| ≤ 1) →
      ∀ f ∈ Cube (ZMod X) D,
      Model.mass (returnTo (wheelRaw m X) c * fanBack (-ray X d h) χ
        ((wheelRaw n X-wheelRaw q X) * shift (ray X b j) f)) ≤ ε := by
  filter_upwards [fan_small_neg hb hj hd hh (div_pos he hD)] with q hq
  intro m n h₀ h₁
  filter_upwards [hq m n h₀ h₁] with X hx
  intro _ hn c χ hi hχ f hf
  rw [←one_mul (Model.mass _)]
  refine l1 zero_le_one fun g hg => ?_
  have hf' : ∀ x, |(D⁻¹ • f) x| ≤ 1 := by
    intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hD)]
    exact (inv_mul_le_iff₀ hD).mpr (by rw [mul_one];exact cube.mp hf _)
  have hw := (wheel_chain h₁).trans hn
  have he' := hx hn (c.val:ℤ) χ hi hχ _ (fun x => g (x+((c.val:ℤ):ZMod X))) hf'
    (fun x => cube.mp hg _)
  rw [←fan_move hw g (-ray X d h) (fun i => χ i * (wheelRaw n X-wheelRaw q X)) (c.val:ℤ),
    Int.cast_natCast,ZMod.natCast_zmod_val,map_smul] at he'
  simp only [Model.pair,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_expect,abs_mul,
    abs_of_pos (inv_pos.mpr hD)] at he'
  have hd' := (inv_mul_le_iff₀ hD).mp he'
  rw [mul_div_cancel₀ _ hD.ne'] at hd'
  rw [fan_pair]
  exact hd'

theorem series_fan_neg (hd : 0 < d) (hh : 0 < h) (hb : 0 < b)
    {α : J → ℕ} (hα : ∀ i, 0 < α i) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ c : ZMod X, ∀ t : Fin (span d X) → ZMod X → ℝ,
      (∀ i, Invariant (wheel q.factorial) (t i)) → (∀ i x, |t i x| ≤ 1) →
      ∀ χ y : J → ZMod X → ℝ,
      (∀ i, Invariant (wheel q.factorial) (χ i)) → (∀ i x, |χ i x| ≤ 1) →
      (∀ i, y i ∈ Cube (ZMod X) D) →
      Model.mass (returnTo (wheelRaw m X) c * fanBack (-ray X d h) t
        ((wheelRaw n X-wheelRaw q X) * series b α χ y)) ≤ ε := by
  let δ := ε/((Fintype.card J:ℝ)+1)
  have hp : 0 < δ := by unfold δ;positivity
  filter_upwards [eventually_all.mpr (fun i => fan_mass_neg hd hh hb (hα i) hD hp)] with q hq
  intro m n h₀ h₁
  filter_upwards [eventually_all.mpr (fun i => hq i m n h₀ h₁)] with X hx
  intro _ hn c t ht ht' χ y hi hχ hy
  have H (i : J) : Model.mass (returnTo (wheelRaw m X) c * fanBack (-ray X d h) t
      ((wheelRaw n X-wheelRaw q X) * (χ i * shift (ray X b (α i)) (y i)))) ≤ δ := by
    rw [fanBack_weight]
    apply hx i hn c _ _ _ _ (hy i)
    · intro r x y
      simp only [Pi.mul_apply,ht r x y,hi i x y]
    exact fun r x => (abs_mul ..).trans_le
      ((mul_le_mul (ht' r x) (hχ i x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine le_trans (b:=∑ i, Model.mass (returnTo (wheelRaw m X) c * fanBack (-ray X d h) t
      ((wheelRaw n X-wheelRaw q X) * (χ i * shift (ray X b (α i)) (y i))))) ?_
    ((sum_le_sum fun i _ => H i).trans ?_)
  · simp only [Model.mass,series,mul_sum,map_sum,Finset.sum_apply,←expect_sum_comm]
    exact expect_le_expect fun _ _ => abs_sum_le_sum_abs ..
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end
end Linnik2.Pier

end

/- DeckRipple -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def facing (r : Bool) (a : I → ZMod X) := if r then a else -a

def ripple (r : Bool) (q n d H : ℕ) (x : Sample) (u : x.Func) (t : ColorAt d x) :=
  fanBack (facing r (ray x.modulus d H)) t ((fixedWeight n x-fixedWeight q x)*u)

theorem FromTrain.ripple_small (r : Bool) (hV : FromTrain 𝒱 s (k+1) V) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hd : 0 < d) (hh : 0 < H) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ n : ℕ, q ≤ n → ∀ᶠ x in 𝒱,
    ∀ c : x.Space, ∀ t : ColorAt d x, PeriodicRow q t →
    Model.mass (returnTo (fixedWeight q x) c * ripple r q n d H x (1+V x) t) ≤ ε := by
  obtain ⟨Q,i,D,_,hf⟩ := hV
  have hb := Nat.factorial_pos Q.stage
  have hu : 0 < 1+Q.radius := add_pos zero_lt_one Q.pos
  have hl : ∀ᶠ q : ℕ in atTop, ∀ m n : ℕ, q ≤ m → m ≤ n → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel n.factorial ∣ X → ∀ c : ZMod X,
      ∀ t : Fin (span d X) → ZMod X → ℝ, (∀ i, Invariant (wheel q.factorial) (t i)) →
      (∀ i z, |t i z| ≤ 1) → ∀ χ y :
      Option (Table (k+1) Q.count) → ZMod X → ℝ,
      (∀ j, Invariant (wheel q.factorial) (χ j)) → (∀ j z, |χ j z| ≤ 1) →
      (∀ j, y j ∈ Cube (ZMod X) (1+Q.radius)) →
      Model.mass (returnTo (wheelRaw m X) c * fanBack (facing r (ray X d H)) t
        ((wheelRaw n X-wheelRaw q X) * series Q.stage.factorial (Q.directions k) χ y)) ≤ ε := by
    cases r
    · exact series_fan_neg hd hh hb (fun j => (Q.direction_bounds k j).1) hu he
    exact series_fan hd hh hb (fun j => (Q.direction_bounds k j).1) hu he
  filter_upwards [hl,eventually_ge_atTop i] with q hq hi
  intro n hn
  filter_upwards [(o.space_tends.eventually (hq q n le_rfl hn)).filter_mono hv,
    (o.tends.eventually_ge_atTop n).filter_mono hv,hf,(o.span hb).filter_mono hv] with x hx hw hy hs
  obtain ⟨u,z,hu,_,hz,heq⟩ := hy
  let : NeZero (span Q.stage.factorial x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,y,h₁,h₂,h₃,h₄⟩ := pack_shade hu hz hi
  intro c t ht
  rw [ripple,heq,h₄]
  exact hx ((wheel_chain hw).trans (dvd_mul_right _ x.period)) c t ht.1 ht.2 f y h₁ h₂ h₃

end
end Linnik2.Cubes.Full.Half

end

/- DeckFacing -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def crossMap (r : Bool) (c : ZMod X) :=
  if r then Equiv.subLeft c else Equiv.refl _

def crossAt (r : Bool) (c : ZMod X) (u : ZMod X → ℝ) : ZMod X → ℝ :=
  fun y => u (crossMap r c y)

def crossStar (r : Bool) (c : ZMod X) (a : I → ZMod X) (t : I → ZMod X → ℝ) :=
  fun i y => t i (crossMap r c y - a i)

lemma cross_invol (r : Bool) (c y : ZMod X) :
    crossMap r c (crossMap r c y) = y := by cases r <;> simp [crossMap]

omit [Fintype I] in
lemma cross_eq (r : Bool) (c : ZMod X) (a : I → ZMod X) (y : ZMod X) (i : I) :
    crossMap r c (y-facing r a i) - a i = crossMap r c y := by
  cases r <;> simp [crossMap,facing]
  abel

lemma cross_row (r : Bool) (c : x.Space) (H : ℕ)
    {t : ColorAt d x} (ht : PeriodicRow q t) :
    PeriodicRow q (crossStar r c (ray x.modulus d H) t) := by
  refine ⟨?_,fun i y => ht.2 _ _⟩
  intro i y z
  cases r
  · simp only [crossStar,crossMap,Bool.false_eq_true,↓reduceIte,Equiv.refl_apply]
    rw [add_sub_right_comm]
    exact ht.1 _ _ _
  · simp only [crossStar,crossMap,↓reduceIte,Equiv.subLeft_apply]
    rw [←sub_sub,sub_right_comm (c-y),sub_eq_add_neg _ (_*z),←mul_neg]
    exact ht.1 _ _ _

end
end Linnik2.Cubes.Full.Half

end

/- DeckSwap -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

lemma cross_swap [NeZero X] (r : Bool) (c : ZMod X) (a : I → ZMod X)
    (t : I → ZMod X → ℝ) (w u v : ZMod X → ℝ) :
    pair u (crossAt r c (fanBack a t (w*v))) =
      pair (crossAt r c v) (crossAt r c w * fanBack (facing r a) (crossStar r c a t) u) := by
  simp only [Model.pair,crossAt,fanBack_apply,Pi.mul_apply,mul_expect]
  rw [expect_comm,expect_comm (f:=fun y i => v (crossMap r c y) *
    (w (crossMap r c y) * (crossStar r c a t i (y-facing r a i)*u (y-facing r a i))))]
  refine expect_congr rfl fun i _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (facing r a i)) _ _ fun y => ?_
  have he := cross_eq r c a (y+facing r a i) i
  rw [add_sub_cancel_right] at he
  simp only [Equiv.coe_addRight,add_sub_cancel_right,crossStar,←he]
  ring

lemma cross_raw [NeZero X] (hw : wheel q.factorial ∣ X) (r : Bool) (c : ZMod X) :
    crossAt r c (wheelRaw q X) = returnTo (wheelRaw q X) (if r then c else 0) := by
  cases r
  · funext y
    simp only [crossAt,crossMap,returnTo,Bool.false_eq_true,↓reduceIte,
      Equiv.refl_apply,zero_sub,Strong.Origin.raw_neg hw]
  · rfl

end
end Linnik2.Cubes.Full.Half

end

/- DeckSwitch -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

def SwitchAt (𝒱 : Ultrafilter Sample) (A : FieldAt) (r : Bool) (d H : ℕ)
    (V : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ n : ℕ, q ≤ n → ∀ᶠ x in 𝒱,
    ∀ c : x.Space, ∀ t : ColorAt d x, PeriodicRow q t →
    |pair ((fixedWeight n x-fixedWeight q x)*A x)
      (crossAt r c (shiftTrace d H x t (fixedWeight q x) (V x)))| ≤ ε

theorem FromTrain.switchAt (hU : FromTrain 𝒱 s (k+1) U)
    (hV : FromTrain 𝒱 s (k+1) V) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (r : Bool) (hd : 0 < d) (hh : 0 < H) : SwitchAt 𝒱 (U+1) r d H V := by
  intro ε he
  obtain ⟨D,hD,hu⟩ := hV.cube
  have hp := add_pos zero_lt_one hD
  filter_upwards [hU.ripple_small r hv hd hh (div_pos he hp)] with q hq
  intro n hn
  filter_upwards [hq n hn,hu,(o.tends.eventually_ge_atTop q).filter_mono hv] with x hx hy hw
  intro c t ht
  have hb : crossAt r c (1+V x) ∈ Cube x.Space (1+D) := by
    refine Model.cube.mpr (fun y => ?_)
    rw [crossAt,Pi.add_apply,Pi.one_apply]
    exact (abs_add_le ..).trans (add_le_add abs_one.le (hy _))
  have hc := (wheel_chain hw).trans (dvd_mul_right _ x.period)
  rw [shiftTrace,cross_swap,show fixedWeight q x = wheelRaw q x.modulus by rfl,
    cross_raw hc,Pi.add_apply,Pi.one_apply,add_comm (U x)]
  exact (physical hb).trans ((mul_le_mul_of_nonneg_left (hx _ _ (cross_row r c H ht)) hp.le).trans_eq
    (mul_div_cancel₀ _ hp.ne'))

end
end Linnik2.Cubes.Full.Half

end

/- DeckLink -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {𝒴 : ℕ → Screen} {ρ σ : ℝ} {u : ℕ} {v : Bool} {α : Origin}
variable {ι : Type} {ℱ : Filter ι} {L₁ L₂ L₃ : ι → FieldAt}

lemma SwitchAt.sub (hU : SwitchAt 𝒱 U v d H Y) (hV : SwitchAt 𝒱 V v d H Y) :
    SwitchAt 𝒱 (U-V) v d H Y := by
  intro ε he
  filter_upwards [hU _ (half_pos he),hV _ (half_pos he)] with q hu hv
  intro n hn
  filter_upwards [hu n hn,hv n hn] with x hx hy
  intro c t ht
  rw [Pi.sub_apply,mul_sub,Model.pair_sub]
  exact (abs_sub ..).trans ((add_le_add (hx c t ht) (hy c t ht)).trans_eq (add_halves _))

lemma ModelsPart.switchAt (hu : ModelsPart 𝒱 ℱ (k+1) S U L₁)
    (hv : ModelsPart 𝒱 ℱ (k+1) T V L₂) (ho : RefinesAll o 𝒱) (r : Bool)
    (hd : 0 < d) (hh : 0 < H) :
    ∀ᶠ i in ℱ, SwitchAt 𝒱 (fields L₁ i) r d H (L₂ i) := by
  filter_upwards [(hu.tends s).eventually (trained ..),
    (hv.tends s).eventually (trained ..)] with i hi hi'
  exact hi.switchAt hi' (ho s) r hd hh

lemma cross_size [NeZero X] (w f : ZMod X → ℝ) (r : Bool) (c : ZMod X) :
    wsize w (crossAt r c f) = wsize (crossAt r c w) f := by
  refine Fintype.expect_equiv (crossMap r c) _ _ fun y => ?_
  simp only [crossAt,cross_invol]

lemma cross_sub (u v : ZMod X → ℝ) (r : Bool) (c : ZMod X) :
    crossAt r c (u-v) = crossAt r c u - crossAt r c v := rfl

end
end Linnik2.Cubes.Full.Half

end

/- DeckNear -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {𝒴 : ℕ → Screen} {ρ σ : ℝ} {u : ℕ} {v : Bool} {α : Origin}
variable {ι : Type} {ℱ : Filter ι} {L₁ L₂ L₃ : ι → FieldAt}

theorem ModelsPart.cross_near (hp : ModelsPart 𝒱 ℱ (k+1) S Z L₁)
    (hv : RefinesAll o 𝒱) (hm : ManyMisses o 𝒴)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hd : 0 < d) (hh : 0 < H) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ m : ℕ, q ≤ m → ∀ b : ℕ, 0 < b → ∀ᶠ x in 𝒱,
      ∀ r : Bool, ∀ c : x.Space, ∀ g : Fin b → x.Func, GoodRows q g →
        wsize (fixedWeight m x) (crossAt r c (mixRows d x g (sliceLine 𝒴 Z d H x)) -
          crossAt r c (mixRows d x g (modelLine q (L₁ i) d H x))) ≤ ε := by
  filter_upwards [(hp.tends s).eventually
    (hp.rep.mix_fixed hv hk hm hd hh zero_lt_one zero_lt_one he)] with i hi
  filter_upwards [hi] with q hq
  intro m hn b hb
  filter_upwards [hq m hn 0 b hb,(o.tends.eventually_ge_atTop m).filter_mono (hv s),
    (o.span zero_lt_one).filter_mono (hv s)] with x hx hw hs
  let : NeZero (span 1 x.modulus) := ⟨hs.ne'⟩
  intro r c g hg
  have hw' := (wheel_chain hw).trans (dvd_mul_right _ x.period)
  rw [←cross_sub,mix_sub,cross_size,show fixedWeight m x = wheelRaw m x.modulus by rfl,cross_raw hw']
  refine le_trans (expect_le_expect ?_) (hx (if r then c else 0) g hg)
  exact fun y _ => mul_le_mul_of_nonneg_right (unit_dom hw' _) (sq_nonneg _)

end
end Linnik2.Cubes.Full.Half

end

/- DeckTerrain -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {𝒴 : ℕ → Screen} {ρ σ : ℝ} {u : ℕ} {v : Bool} {α : Origin}
variable {ι : Type} {ℱ : Filter ι} {L₁ L₂ L₃ : ι → FieldAt}

lemma wsize_terrain [NeZero X] (hw : wheel m.factorial ∣ X)
    (c : ZMod X) (w f : ZMod X → ℝ)
    (hf : ∀ y, |f y| ≤ 5*w y)
    (hh : pair (returnTo (wheelRaw m X) c) (w^5) ≤ C) :
    wsize (returnTo (wheelRaw m X) c) f ≤ 25*(1+C) := by
  have he : (𝔼 y, returnTo (wheelRaw m X) c y) = 1 :=
    (Fintype.expect_equiv (Equiv.subLeft c) _ (wheelRaw m X) (fun _ => rfl)).trans (raw_mean hw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add he.le hh) (show (0:ℝ) ≤ 25 by norm_num))
  rw [Model.pair,←expect_add_distrib,mul_expect]
  refine expect_le_expect fun y _ => ?_
  have hn : 0 ≤ w y := by linarith only [abs_nonneg (f y),hf y]
  have h : w y ^ 2 ≤ 1+w y^5 := by
    rcases le_total (w y) 1 with hl | hl
    · exact (pow_le_one₀ hn hl).trans (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ hl (by decide : 2 ≤ 5)).trans (le_add_of_nonneg_left zero_le_one)
  have h₀ : (f y)^2 ≤ 25*(1+w y^5) := by
    rw [←sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hf y) 2).trans ?_
    rw [mul_pow,show (5:ℝ)^2=25 by norm_num]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  rw [Pi.pow_apply]
  exact (mul_le_mul_of_nonneg_left h₀ (raw_nn m X (c-y))).trans_eq (by unfold returnTo;ring)

end
end Linnik2.Cubes.Full.Half

end

/- DeckBound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {𝒴 : ℕ → Screen} {ρ σ : ℝ} {u : ℕ} {v : Bool} {α : Origin}
variable {ι : Type} {ℱ : Filter ι} {L₁ L₂ L₃ : ι → FieldAt}

theorem ManyMisses.cross_bound (hm : ManyMisses o 𝒴) (hv : RefinesAll o 𝒱)
    (hd : 0 < d) (hh : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 0 < b → ∀ m : ℕ, ∀ᶠ x in 𝒱,
      ∀ r : Bool, ∀ c : x.Space, ∀ g : Fin b → x.Func, BoundedRows g →
        wsize (fixedWeight m x) (crossAt r c (mixRows d x g (sliceLine 𝒴 Z d H x))) ≤ C := by
  obtain ⟨C,hC,hc⟩ := o.find_refRates hd hh zero_lt_one zero_lt_one
  refine ⟨25*(1+C),by positivity,?_⟩
  intro b hb m
  let : NeZero b := ⟨hb.ne'⟩
  have h := Nat.mul_pos hd hb
  filter_upwards [(hc m 0 0).filter_mono (hv s),
    (o.tends.eventually_ge_atTop m).filter_mono (hv s),
    (o.span hd).filter_mono (hv s),(o.span h).filter_mono (hv s)] with x hx hw h₁ h₂
  let : NeZero (span d x.modulus) := ⟨h₁.ne'⟩
  let : NeZero (span (d*b) x.modulus) := ⟨h₂.ne'⟩
  intro r c g hg
  have hw' := (wheel_chain hw).trans (dvd_mul_right _ x.period)
  rw [cross_size,show fixedWeight m x = wheelRaw m x.modulus by rfl,cross_raw hw']
  refine wsize_terrain hw' _ (ground d H x) _ (mix_bound hd H _ _ hg (by norm_num) ?_)
    (hx _).opposed
  intro i y
  have hY := (hm (d*b)).forms (d*b) h le_rfl _ (stagger_pos d hh i)
  obtain ⟨ha,he⟩ := hY.slice_range Z x y
  exact (abs_of_nonneg ha).trans_le (he.trans (level_five ..))

end
end Linnik2.Cubes.Full.Half

end

/- BowProxy -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Model Landing
variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r s w q H : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {a : J → Fin k → ℕ} {l : (ZMod w)ˣ}
variable {S T : Selection} {Z : FieldAt} {x : Sample}

open Linnik2.Sail Linnik2.Pier
variable {t p i : ℕ} {M K : ℝ}
variable {o : Run s (k+1) neutral η} {𝒱 : Ultrafilter Sample}
variable {Y H₀ U V χ : FieldAt}

variable {𝒴 : ℕ → Screen} {ρ σ : ℝ} {u : ℕ} {v : Bool} {α : Origin}
variable {ι : Type} {ℱ : Filter ι} {L₁ L₂ L₃ : ι → FieldAt}

variable {F G : FieldAt}

lemma StableBound.constant_pair (hf : StableBound 𝒱 (k+1) F)
    (hg : StableBound 𝒱 (k+1) G) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      |pair (fixedWeight m x * F x) (G x) - pair (liveWeight x * F x) (G x)| ≤ ε := by
  obtain ⟨_,h⟩ := ((hf.const (pure ())).same_pair (hg.const (pure ())) hv
    (Nat.succ_pos k) he).exists
  exact h

lemma constant_error [NeZero X] {z' : ZMod X → ℝ} (hz : ∀ y, 0 ≤ z y)
    (hg : wsize z g ≤ C) (hh : wsize z (g-f) ≤ δ)
    (h₀ : |wsize (z' : ZMod X → ℝ) f - wsize z f| ≤ δ) :
    wsize z' f ≤ 2*C+3*δ := by
  have hj := cost_add hz (f-g) g
  rw [sub_add_cancel,wsize_reverse z f g] at hj
  linarith only [hj,hg,hh,(abs_le.mp h₀).2]

def proxyCost (C D δ : ℝ) :=
  2*δ+Real.sqrt (D*δ)+Real.sqrt (δ*(2*C+3*δ))

end
end Linnik2.Cubes.Full.Half

end

/- BluePairCap -/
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

variable {u : Chart}

lemma cap_small [NeZero X] (hs : Sym F) (hg : g ∈ Cube (ZMod X) A)
    (hA : 0 < A) (he : 0 < ε)
    (h : Model.size (act F f) ≤ (ε/A)^2) :
    |pair f (act F g)| ≤ ε := by
  rw [Finch.Elm.dual hs]
  apply le_of_sq_le_sq _ he.le
  rw [sq_abs]
  have h' := expect_mul_sq_le_sq_mul_sq univ (act F f) g
  exact h'.trans ((mul_le_mul h (size_cube hg) (size_nn _) (sq_nonneg _)).trans_eq
    (by rw [←mul_pow,div_mul_cancel₀ _ hA.ne']))

def Shield.applied (H : Shield u A C) (d i : ℕ) (U : FieldAt) : FieldAt :=
  fun x => act (H.p d x.modulus i) (U x)

lemma base_charge (i : ℕ) : 1 ≤ Finch.Elm.charge i := one_le_pow₀ (by norm_num)

lemma Shield.promote (H : Shield u A C) (h : Family 𝒱 (k+1) U)
    (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∀ᶠ i : ℕ in atTop, ∀ d : ℕ, 0 < d → Family 𝒱 (k+1) (H.applied d i U) := by
  filter_upwards [H.paid] with i hi
  intro d hd
  let : NeZero d := ⟨hd.ne'⟩
  refine h.act (U₁:=fun x => H.p d x.modulus i) ?_ (base_charge i)
  filter_upwards [(o.span hd).filter_mono hv] with x hx
  let : NeZero (span d x.modulus) := ⟨hx.ne'⟩
  have hp := (hi d x.modulus).shape i le_rfl
  exact ⟨hp.symm,hp.price⟩

theorem Shield.read (H : Shield u A C) (h : Family 𝒱 (k+1) U)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ x in 𝒱,
      |pair (primeField x - liveWeight x) (H.applied d i U x)| ≤ ε := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨a,ha,hu⟩ := h.stable.bounded hv
  filter_upwards [H.small o hd (show 0 < (ε/2/a)^2 by positivity),H.promote h hv]
    with i hi hp
  obtain ⟨n,hn,hn'⟩ := (hi.and ((stable_one hv).constant_pair (hp d hd).stable hv
    (half_pos he))).exists
  filter_upwards [hn.filter_mono hv,hn',hu] with x hx hh h₁
  have h₂ := cap_small (H.period d x.modulus i).even h₁ ha (half_pos he) hx
  change |pair (primeField x - fixedWeight n x) (H.applied d i U x)| ≤ _ at h₂
  simp only [Pi.one_apply,mul_one] at hh
  rw [pair_sub] at h₂ ⊢
  exact (abs_sub_le _ (pair (fixedWeight n x) (H.applied d i U x)) _).trans
    ((add_le_add h₂ hh).trans_eq (add_halves _))

end
end Linnik2.Blue

end

/- BlueTight -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

lemma residual_mass (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∀ᶠ x in 𝒱, Model.mass (primeField x-liveWeight x) ≤ 3 := by
  filter_upwards [o.prime_two hv] with x hx
  refine (expect_le_expect (g:=fun y => primeField x y + liveWeight x y)
    (fun y _ => (abs_sub (primeField x y) (liveWeight x y)).trans_eq ?_)).trans ?_
  · rw [abs_of_nonneg (prime_nn x y),abs_of_nonneg (live_nn x y)]
  rw [expect_add_distrib,live_mean]
  change (𝔼 y, primeField x y) ≤ 2 at hx
  linarith only [hx]

theorem residual_tight (o : Run s (k+1) neutral η) (hd : 0 < d₀)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (b₀ : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ r : ℕ in atTop, ∀ᶠ x in o.models,
      Tight x.modulus d₀ (k+1) b₀ r (primeField x - liveWeight x) a := by
  obtain ⟨P₀⟩ := Acorn.choose_net
  obtain ⟨C,hr⟩ := recip
  have hb := upper_ge Unit C
  let a := 1+4*Setting.fee P₀.idx
  have hp := Setting.fee_pos P₀.idx
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a*upper Unit C,by positivity,?_⟩
  filter_upwards [doubled P₀.two hd hk b₀,eventually_ge_atTop 1] with r h₁ h₂
  have h₃ := o.sitewise (P:=fun n N [_] => Tight (wheel n.factorial*N) d₀ (k+1) b₀ r
    (Half.P (wheel n.factorial*N)-omegaW n.factorial) (a*upper Unit C)) (by
      filter_upwards [h₁,P₀.two.nn] with n hn hn'
      filter_upwards [hn,hn',P₀.prime_dom n,Acorn.dominated P₀.seed P₀.idx n] with N hN hh hu hl
      intro _
      refine Mesa.block_square ha.le hb ?_ (sector_bound Unit hr h₂ _) hN
      intro y
      have hw : 0 ≤ omegaW n.factorial (N:=N) y := scale_nn ..
      have hg : 0 ≤ P₀.narrow n N y := hh y
      have hm : P₀.wide n N y ≤ Setting.fee P₀.idx * P₀.narrow n N y := hl y
      simp only [Pi.sub_apply,Pi.add_apply]
      refine (abs_sub ..).trans ?_
      rw [abs_of_nonneg hw,abs_of_nonneg (Half.P_range _).1]
      change _ ≤ (1+4*Setting.fee P₀.idx)*(P₀.narrow n N y + omegaW n.factorial y)
      linarith only [hu y,hm,mul_nonneg hp.le hg,mul_nonneg hp.le hw,hg])
  filter_upwards [h₃] with x hx
  rw [show liveWeight x = omegaW x.level.factorial (N:=x.period) from funext wheelRaw_eq]
  exact hx

end
end Linnik2.Blue

end

/- BlueTrail -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Holly (Fare)

lemma path_unit [NeZero X] (d i : ℕ) : Path d (-1) i (fun _ => (1 : ZMod X → ℝ)) := by
  refine ⟨fun j _ => ⟨fun _ => rfl, (Fare.rule X).mono ((Fare.rule X).nn zero_le_one)
    (base_charge j), fun _ => abs_one.le, ?_⟩,?_⟩
  · intro y hy
    have hh : 0 ≤ mean d y := expect_nonneg fun _ _ => norm_nonneg _
    linarith only [hh,hy]
  intro j _ y
  rw [sub_self,abs_zero]
  exact (rate_pos _).le

lemma tail_nn (ha : 0 ≤ A) (i : ℕ) : 0 ≤ tailCost A i :=
  mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (rate_pos _).le

lemma row_trail [NeZero X] [NeZero (span d₀ X)] {z : ZMod X → ℝ} {p : ℕ → ZMod X → ℝ}
    (ha : 0 ≤ A) (hb : 0 < b₀) (hij : i ≤ j)
    (ht : ∀ l ∈ Ico i j, Tight X d₀ k b₀ (height (l+2)) z A)
    (hp : Path d (-1) i p) {v : ZMod X → ℝ} (hv : v ∈ Base X d₀ k b₀) :
    |pair (act (p i) z - act (p j) z) v| ≤ tailCost A i := by
  have h := row_unit (d:=d₀) (a:=fun _ : Fin k => 1) (fun _ => Nat.one_pos)
    (fun _ => hb) (f:=(1 : ZMod X → ℝ)) (Model.cube.mpr fun _ => by simp)
  change shift (multiSteps X d₀ _) 1 ∈ _ at h
  rw [shift_one] at h
  have h₁ := Finch.Elm.trail ha hij (fun l hl hj => ht l (mem_Ico.mpr ⟨hl,hj⟩))
    h hv (path_unit d i) hp
  simp only [Finch.Elm.test,Finch.Pecan.one_apply,one_mul] at h₁
  rw [Model.pair_sub,←Finch.Elm.dual (hp.shape i le_rfl).symm,←Finch.Elm.dual (hp.shape j hij).symm]
  exact h₁.trans (sub_le_self _ (tail_nn ha j))

lemma near_trail [NeZero X] [NeZero (span d₀ X)] {z : ZMod X → ℝ} {p : ℕ → ZMod X → ℝ}
    (ha : 0 ≤ A) (hb : 0 < b₀) (hij : i ≤ j)
    (ht : ∀ l ∈ Ico i j, Tight X d₀ k b₀ (height (l+2)) z A)
    (hp : Path d (-1) i p) (hz : Model.mass z ≤ 3) (hf : Near d₀ k b₀ D δ f) :
    |pair z (act (p i) f) - pair z (act (p j) f)| ≤
      D*tailCost A i + (Finch.Elm.charge i*3+Finch.Elm.charge j*3)*δ := by
  have h₀ := hp.shape i le_rfl
  have h₁ := hp.shape j hij
  have hh := Finch.Elm.mass_act h₀.symm h₀.price hz
  have hg := Finch.Elm.mass_act h₁.symm h₁.price hz
  have hm : Model.mass (act (p i) z - act (p j) z) ≤
      Finch.Elm.charge i*3+Finch.Elm.charge j*3 := by
    refine le_trans ?_ (add_le_add hh hg)
    rw [Model.mass,Model.mass,Model.mass,←expect_add_distrib]
    exact expect_le_expect fun x _ => abs_sub _ _
  rw [Finch.Elm.dual h₀.symm,Finch.Elm.dual h₁.symm,←Model.pair_sub]
  obtain ⟨v,hv,hf⟩ := hf
  exact (price_sup hm (Model.cube.mp hf)).trans (add_le_add
    (Finch.Pecan.extend hv (tail_nn ha i) (fun _ => row_trail ha hb hij ht hp)) le_rfl)

end
end Linnik2.Blue

end

/- BlueUniform -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

lemma Shield.uniform (H : Shield u A C) (h : Family 𝒱 (k+1) U)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ d : ℕ, 0 < d → ∀ᶠ x in 𝒱,
      |pair (primeField x - liveWeight x) (H.applied d i U x)| ≤ ε := by
  obtain ⟨r,b,hb,a,ha,hu⟩ := h.exists
  have hr := Nat.factorial_pos r
  obtain ⟨R,hR,ht⟩ := residual_tight o hr hk b
  have hδ : 0 < ε/3 := by positivity
  have ha' : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((height_grows.comp (tendsto_add_atTop_nat 2)).eventually ht)
  filter_upwards [eventually_ge_atTop m,H.paid,
    (tailCost_tends R).eventually (ge_mem_nhds (div_pos hδ ha'))] with i hi hp hh
  intro d hd
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop i).and (H.read h hv hd hδ)).exists
  have ht' := (eventually_all_finset (Ico i j)).mpr
    (fun l hl => (hm l (hi.trans (mem_Ico.mp hl).1)).filter_mono hv)
  let c := Finch.Elm.charge i*3 + Finch.Elm.charge j*3
  have hc : 0 < c := by
    have h₁ := Finch.Elm.charge_pos i
    have h₂ := Finch.Elm.charge_pos j
    unfold c
    positivity
  filter_upwards [hj',hu _ (div_pos hδ hc),ht',residual_mass hv,
    (o.span hr).filter_mono hv,(o.span hd).filter_mono hv] with x hx hx' ht'' hz hs hs'
  let : NeZero (span d x.modulus) := ⟨hs'.ne'⟩
  let : NeZero (span r.factorial x.modulus) := ⟨hs.ne'⟩
  have ht₁ := near_trail hR.le hb hj ht'' (hp d x.modulus) hz hx'
  have ht₂ : a*tailCost R i ≤ ε/3 := (le_div_iff₀' ha').mp hh
  have ht₃ : c*(ε/3/c) = ε/3 := mul_div_cancel₀ _ hc.ne'
  have h₄ : |pair (primeField x-liveWeight x) (H.applied d i U x)| -
      |pair (primeField x-liveWeight x) (H.applied d j U x)| ≤
      a*tailCost R i + c*(ε/3/c) := (abs_sub_abs_le_abs_sub _ _).trans ht₁
  linarith only [ht₂,ht₃,hx,h₄]

end
end Linnik2.Blue

end

/- BlueExchange -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)

def Changed [NeZero X] (Ω W f g : ZMod X → ℝ) (ε : ℝ) :=
  |pair (Ω-W) (f*g)| ≤ ε ∧ |pair (Ω-W) (g*g)| ≤ ε

lemma changed_near [NeZero X] [NeZero (span d₀ X)] (hR : 1 ≤ R) (hD : 1 ≤ D)
    (hδ : 0 < δ) (he : (D*R)*(D*R*δ)+chargeError (D*R) 1 (D*δ) ≤ ε)
    (hf : Near d₀ k b₀ R δ f) (hm : Model.mass (Ω-W) ≤ 3)
    (hp : Plain X d₀ k b₀ (Ω-W) δ) (hF : Sym F) (hc : Fare F D) :
    Changed Ω W f (act F f) ε := by
  have hg := hf.act hF hc (zero_lt_one.trans_le hD) hδ
  have hw := hf.weaken (le_mul_of_one_le_left (zero_le_one.trans hR) hD)
    (le_mul_of_one_le_left hδ.le hD)
  exact ⟨(hw.plain hg hm hp hδ.le).trans he,(hg.plain hg hm hp hδ.le).trans he⟩

lemma changed_late (h : Family 𝒱 (k+1) U) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hD : 1 ≤ D) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ F : x.Func, Sym F → Fare F D →
      Changed (liveWeight x) (fixedWeight q x) (U x) (act F (U x)) ε := by
  obtain ⟨r,b,hb,R,hR,hh⟩ := h.exists
  have hr := Nat.factorial_pos r
  obtain ⟨δ,hδ,_,hc⟩ := tiny_continuous (f:=fun δ => (D*R)*(D*R*δ)+chargeError (D*R) 1 (D*δ))
    (by unfold chargeError;fun_prop) (by simp [chargeError]) he
  filter_upwards [o.change_at (I:=Bool × Unit) hr (Nat.succ_pos k) hδ,
    eventually_ge_atTop b] with q hq hb'
  filter_upwards [hq.filter_mono hv,hh _ hδ,(o.span hr).filter_mono hv,
    (o.tends.eventually_ge_atTop q).filter_mono hv] with x hx hx' hs hn
  let : NeZero (span r.factorial x.modulus) := ⟨hs.ne'⟩
  have hz := dvd_mul_right (wheel x.level.factorial) x.period
  have hp := mirrored_plain hx hb' (χ:=1) (Model.cube.mpr fun _ => abs_one.le)
    (fun _ _ => rfl)
  rw [one_mul] at hp
  intro F hF ha
  exact changed_near hR hD hδ hc hx' (wheel_mass hz ((wheel_chain hn).trans hz)) hp hF ha

end
end Linnik2.Blue

end

/- BlueTraceCap -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)

lemma pair_assoc [NeZero X] (Ω f g : ZMod X → ℝ) :
    pair Ω (f*g) = pair (Ω*f) g :=
  expect_congr rfl fun _ _ => (mul_assoc ..).symm

lemma trace_bound [NeZero X] {z P : ZMod X → ℝ} (hF : Level d F)
    (hw : Invariant (wheel d) W) (hn : ∀ y, 0 ≤ W y) (hΩ : ∀ y, 0 ≤ Ω y)
    (hs : ∀ y, F y ∈ Set.Icc (0:ℝ) 1) (hch : Changed Ω W f (act F f) ε)
    (h₁ : |pair (P-Ω) (act F f)| ≤ ε) (h₂ : |pair (P-Ω-Ω*z) (act F f)| ≤ ε)
    (h₃ : wsize Ω (z-f) ≤ δ) (h₄ : wsize W f ≤ 6)
    (he : ε ≤ 1) (hd : √(δ*7) ≤ ε) :
    Finch.Pecan.trace W f F ≤ 4*ε := by
  let g := act F f
  obtain ⟨ha,hb⟩ := hch
  rw [Model.pair_sub,←wsize_pair,←wsize_pair] at hb
  have hg : wsize Ω g ≤ 7 := by
    unfold g
    linarith only [(abs_le.mp hb).2,(hF.contract hw hn hs f).trans h₄,he]
  have hu : |pair (Ω*(z-f)) g| ≤ ε := by
    refine le_trans ?_ hd
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    have hδ := (wsize_nn hΩ _).trans h₃
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    exact (wcs hΩ _ _).trans (mul_le_mul h₃ hg (wsize_nn hΩ _) hδ)
  rw [mul_sub,Model.pair_sub] at hu
  rw [Model.pair_sub,pair_assoc,pair_assoc] at ha
  rw [Model.pair_sub] at h₂
  rw [trace_eq hF hw hn,pair_assoc]
  unfold g at hu
  linarith only [(abs_le.mp hu).1,(abs_le.mp ha).1,(abs_le.mp h₂).1,(abs_le.mp h₁).2]

end
end Linnik2.Blue

end

/- BlueConserve -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)

open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable [NeZero X] [NeZero w]

lemma trace_root (hF : Level d F) (hi : Invariant (wheel d) W) (hw : ∀ y, 0 ≤ W y)
    (hn : ∀ y, 0 ≤ F y) (f : ZMod X → ℝ) :
    Finch.Pecan.trace W f F = wsize W (act (Real.sqrt ∘ F) f) := by
  have hr : Level d (Real.sqrt ∘ F) :=
    ⟨fun y => congrArg Real.sqrt (hF.even y),fun hv y => congrArg Real.sqrt (hF.fixed hv y)⟩
  rw [wsize_pair,spectral hr hr hi hw]
  exact sum_congr rfl fun y _ => by rw [Function.comp_apply,Real.mul_self_sqrt (hn _)]

lemma trace_conserve (hF : Level d F) (hi : Invariant (wheel d) W) (hw : ∀ y, 0 ≤ W y)
    (hn : ∀ y, 0 ≤ F y) (hm : w ∣ wheel d) (hx : wheel d ∣ X)
    (ht : Finch.Pecan.trace W f F ≤ ε) : Enough w W f F 0 ε := by
  refine partial_trace hF hm hx hi hw fun s => ?_
  have hs : Invariant (wheel d) (arrayPaint s : ZMod X → ℝ) :=
    inv_widen hm fun _ _ => sum_congr rfl (fun l _ => paint_inv l (hm.trans hx) _ _)
  rw [zero_mul,zero_add,trace_root hF (inv_times hs hi)
    (fun y => mul_nonneg (array_nn _ _) (hw y)) hn]
  rw [trace_root hF hi hw hn] at ht
  refine le_trans (expect_le_expect fun y _ => ?_) ht
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rcases arrayPaint_values s y with hy|hy <;> simp [hy,hw y]

def excess (C : ℝ) (u : Chart) (d X : ℕ) [NeZero X] (y : ZMod X) :=
  if C ≤ u d X y then (1:ℝ) else 0

lemma trace_excess (hc : Enough w W f F 0 ε)
    (hn : ∀ y, 0 ≤ F y) (hh : ∀ y, C ≤ u d X y → 0.1 ≤ F y) :
    Enough w W f (excess C u d X) 0 (10*ε) := by
  obtain ⟨e,⟨he,h₁⟩,h₂⟩ := hc
  refine ⟨fun l => 10*e l,⟨fun l => mul_nonneg (by norm_num) (he _),?_⟩,?_⟩
  · rw [←mul_sum,mul_left_comm (w.totient:ℝ)]
    exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
  intro l
  have hl := mul_le_mul_of_nonneg_left (h₂ l) (by norm_num : (0:ℝ) ≤ 10)
  simp only [zero_add,Finch.Pecan.trace,mul_sum] at hl ⊢
  refine le_trans (sum_le_sum fun y _ => ?_) hl
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (spec_nn ..)
  unfold excess
  split
  · linarith only [hh y (by assumption)]
  exact mul_nonneg (by norm_num) (hn _)

end
end Linnik2.Blue

end

/- BlueCap -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

lemma raise_error [NeZero w] [NeZero X] (h : Enough w W f F R ε) (he : ε ≤ ν) :
    Enough w W f F R ν := by
  obtain ⟨e,⟨h₁,h₂⟩,h₃⟩ := h
  exact ⟨e,⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩,h₃⟩

theorem Shield.exact [NeBot ℱ] (H : Shield u A C)
    (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hν : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w [NeZero w], w ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough w (fixedWeight q x) (L₁ j x)
        (excess C u q.factorial x.modulus) 0 ν := by
  let ε := min (ν/40) 1
  have he : 0 < ε := lt_min (by positivity) zero_lt_one
  have he' : ε ≤ 1 := min_le_right _ _
  have hν' : 10*(4*ε) ≤ ν := by linarith only [show ε ≤ ν/40 from min_le_left _ _]
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun t => √(t*7))
    (by fun_prop) (by simp) he
  have hR := o.total_rep hv hk
  filter_upwards [Finch.Pecan.coat_size h hv,(h.offset hv).near _ hδ,
    (h.tends s).eventually (Half.trained ..)] with j hj hc hj'
  have hf := Finch.Pecan.of_trained hj' hv
  obtain ⟨i,hu,hp,ha,hb⟩ := ((H.uniform hf hv hk he).and ((H.promote hf hv).and
    (H.paid.and H.above))).exists
  filter_upwards [hj,changed_late hf hv (base_charge i) he] with q hq hch
  have hq' := Nat.factorial_pos q
  intro w _ hw
  filter_upwards [hc,hq,hch,hu q.factorial hq',hR.reads _ (hp q.factorial hq').stable _ he,
    (o.tends.eventually_ge_atTop q).filter_mono hv,(o.span hq').filter_mono hv]
    with x hc' hq'' hx hx' hl hn hs
  let : NeZero (span q.factorial x.modulus) := ⟨hs.ne'⟩
  have h₀ : wheel q.factorial ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right _ _)
  have ht := (ha q.factorial x.modulus).shape i le_rfl
  have hg := H.period q.factorial x.modulus i
  have h₁ := H.nn q.factorial x.modulus i
  have h₂ := hq'' 1 ⟨Model.cube.mpr fun _ => abs_one.le,fun _ _ => rfl⟩
  rw [one_mul] at h₂
  have hw' : ∀ y, 0 ≤ fixedWeight q x y := fun y => raw_nn _ _ y
  refine raise_error (trace_excess (trace_conserve hg (raw_inv h₀) hw' h₁ hw h₀ ?_)
    h₁ (hb q.factorial x.modulus)) hν'
  exact trace_bound (P:=primeField x) (z:=totalResidue x) hg (raw_inv h₀) hw' (live_nn x)
    (fun y => ⟨h₁ y,le_of_abs_le (ht.safe _)⟩) (hx _ ht.symm ht.price) hx' hl hc' h₂ he' hd

end
end Linnik2.Blue

end

/- BlueTotal -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

lemma all_energy [NeZero w] (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, wsize (painted l x) (totalResidue x) ≤ 4.09754 + ε := by
  let T : Selection := fun _ => ∅
  have h : Apart T T := fun _ => by simp [T]
  have hh : Represents 𝒱 (k+1) (portion T) 0 := by
    have hR := o.total_rep hv hk
    rw [show portion T = 0 from by funext x y; simp [portion,Ink.mask,T] ]
    simpa only [sub_self] using hR.sub hR
  filter_upwards [h.covariance_sedge hh hh hv hk l hw 1 0 0 he] with x hx
  simpa [triField,mixAt,Willow.Rect.chargePrice,tagVar,Crown.splitVar] using hx

lemma cp_sq [NeZero X] (l : (ZMod w)ˣ) (W f : ZMod X → ℝ) :
    colorPair l W f f = wsize (color l*W) f := by
  rw [colorPair,wsize_pair,pair_assoc]

theorem total_cap [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hν : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w [NeZero w], w ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough w (fixedWeight q x) (L₁ j x) 1 4.09754 ν := by
  have ha := h.offset hv
  filter_upwards [ha.local_sums ha hv (Nat.succ_pos _) (half_pos hν)] with j hj
  filter_upwards [hj] with q hq
  intro w _ hw
  have hh (l : (ZMod w)ˣ) := all_energy hv hk l hw (half_pos hν)
  filter_upwards [hq,eventually_all.mpr hh] with x hx hl
  let e := fun l : (ZMod w)ˣ => |wsize (tinted l q x) (L₁ j x) -
    wsize (painted l x) (totalResidue x)|
  have hs : (∑ l, e l) ≤ (w.totient:ℝ)*(ν/2) := by
    simpa only [e,tinted,painted,cp_sq] using hx w hw
  refine ⟨_,smallError_add e (fun _ => abs_nonneg _) hs hν,fun l => ?_⟩
  have hw' : ∀ y, 0 ≤ tinted l q x y :=
    fun y => mul_nonneg (color_nn _ _) (raw_nn _ _ y)
  simp only [Finch.Pecan.trace,Pi.one_apply,one_mul]
  change (∑ y, spectrum (tinted l q x) (L₁ j x) y) ≤ _
  rw [Finch.Pecan.sum_spec hw']
  unfold e
  linarith only [hl l,le_abs_self (wsize (tinted l q x) (L₁ j x) -
    wsize (painted l x) (totalResidue x))]

end
end Linnik2.Blue

end

/- BlueSpill -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

lemma trace_one [NeZero X] (hw : ∀ y, 0 ≤ W y) (f : ZMod X → ℝ) :
    Finch.Pecan.trace W f 1 = wsize W f := by
  simp only [Finch.Pecan.trace,Pi.one_apply,one_mul,sum_spec hw]

lemma live_spill (ha : Allowance q (primeBase x) ((Y-1) x - V x) σ)
    (hb : Budget (wheel q.factorial) (primeBase x) ((Y-1) x) 5)
    {χ : x.Func} (hs : Shade q χ) :
    wsize (χ*liveWeight x) (V x) ≤ 110*pair (χ*liveWeight x) 1 + 4*σ := by
  have h₁ := ha χ hs
  have h₂ := hb χ hs.1 fun y => (hs.2 y).1
  have he : pair (χ*liveWeight x) 1 = 𝔼 y, primeBase x y * χ y := by
    refine expect_congr rfl fun y _ => ?_
    simp [liveWeight,primeBase,mul_comm]
  rw [he]
  have ht : wsize (χ*liveWeight x) (V x) ≤
      2*(𝔼 y, primeBase x y * ((Y-1) x - V x) y ^ 2 * χ y) +
      2*(𝔼 y, primeBase x y * ((Y-1) x) y ^ 2 * χ y) := by
    rw [mul_expect,mul_expect,←expect_add_distrib]
    refine expect_le_expect fun y _ => ?_
    change χ y * primeBase x y * V x y ^2 ≤ _
    simp only [Pi.sub_apply]
    have hn := mul_nonneg (mul_nonneg (hs.2 y).1 (raw_nn x.level x.modulus y))
      (sq_nonneg (2 * (Y x y - (1 : FieldAt) x y) - V x y))
    simp only [primeBase,Pi.one_apply] at hn ⊢
    linarith only [hn]
  linarith only [h₁,h₂,ht]

theorem fixed_spill [NeZero w] (hm : w ∣ wheel q.factorial) (hn : q ≤ x.level)
    (ha : Allowance q (primeBase x) ((Y-1) x - V x) σ)
    (hb : Budget (wheel q.factorial) (primeBase x) ((Y-1) x) 5)
    (hc : ∀ χ, Sheet q x χ →
      |wsize (liveWeight x) (χ * V x) - wsize (fixedWeight q x) (χ * V x)| ≤ σ) :
    Enough w (fixedWeight q x) (V x) 1 110 (5*σ) := by
  have hw : wheel q.factorial ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  have hl : Level q.factorial (1 : x.Func) := ⟨fun _ => rfl,fun _ _ => rfl⟩
  refine partial_trace hl hm hw (raw_inv hw) (raw_nn _ _) fun S => ?_
  have hh := arrayPaint_sheet (x:=x) hm hw S
  have hs : Shade q (arrayPaint S : x.Func) := by
    refine ⟨hh.period,fun y => ?_⟩
    rcases arrayPaint_values S y with e|e <;> simp [e]
  have he := live_spill ha hb hs
  rw [live_portion (hm.trans (wheel_chain hn)),shave] at he
  rw [trace_one (W:=arrayPaint S*fixedWeight q x) (fun y => mul_nonneg (array_nn _ _) (raw_nn q _ y)),shave]
  linarith only [he,(abs_le.mp (hc _ hh)).1]

end
end Linnik2.Blue

end

/- BlueBasin -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

def overflow [NeZero X] (f : ZMod X → ℝ) (l : (ZMod w)ˣ) :=
  max 0 ((∑ y, packet l f y^2)-110)

lemma packet_total [NeZero X] (l : (ZMod w)ˣ) (f : ZMod X → ℝ) :
    (∑ y, packet l f y^2) = wsize (cell l) f := sum_spec (cell_nn l) f

lemma packet_bound [NeZero X] [NeZero w] (hw : w ∣ X)
    (hf : ∀ y, |f y| ≤ D) (l : (ZMod w)ˣ) : (∑ y, packet l f y^2) ≤ D^2 := by
  rw [packet_total]
  calc
    _ ≤ 𝔼 y : ZMod X, cell l y*D^2 := by
      refine expect_le_expect fun y _ => mul_le_mul_of_nonneg_left ?_ (cell_nn _ _)
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf y) _
    _ = _ := by rw [←expect_mul,cell_mass hw,one_mul]

lemma overflow_bound [NeZero X] [NeZero w] (hw : w ∣ X)
    (hf : ∀ y, |f y| ≤ D) (hD : 0 < D)
    (hs : Enough w (wheelWeight w X) f 1 110 (5*(ε/(5*D^2)))) :
    (𝔼 l : (ZMod w)ˣ, overflow f l^2) ≤ ε := by
  obtain ⟨e,he,h⟩ := hs
  calc
    _ ≤ 𝔼 l, D^2*e l := by
      refine expect_le_expect fun l _ => ?_
      have hl := h l
      rw [←cell_eq,trace_one (cell_nn _),←packet_total] at hl
      have h₁ : overflow f l ≤ e l := max_le (he.1 _) (by linarith only [hl])
      have h₂ : overflow f l ≤ D^2 := max_le (sq_nonneg _)
        (by linarith only [packet_bound hw hf l])
      rw [sq]
      exact mul_le_mul h₂ h₁ (le_max_left ..) (sq_nonneg _)
    _ ≤ _ := by
      rw [←mul_expect]
      exact (mul_le_mul_of_nonneg_left (small_error_mean he) (sq_nonneg D)).trans_eq (by field_simp)

theorem basin (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      (𝔼 l : (ZMod (wheel q.factorial))ˣ, overflow (L₁ j x) l^2) ≤ ε := by
  refine (h.tends s).eventually (show ∀ᶠ U in trains 𝒱 s (k+1) totalDensity,
    ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, (𝔼 l : (ZMod (wheel q.factorial))ˣ, overflow (U x) l^2) ≤ ε from ?_)
  refine ⟨1,one_pos,fun D hD => ?_⟩
  let τ := ε/(5*D^2)
  have hτ : 0 < τ := by unfold τ;positivity
  refine ⟨τ,hτ,fun i U V hh hp => ?_⟩
  filter_upwards [(hh.stable hv).sheets hv (Nat.succ_pos k) hτ] with q hq
  let w := wheel q.factorial
  have : NeZero w := ⟨(wheel_pos (Nat.factorial_pos q)).ne'⟩
  filter_upwards [hp.fit,hp.fee q,h.rep.base_budget hv hk q,hq,
    (o.tends.eventually_ge_atTop q).filter_mono hv] with x h₁ h₂ h₃ h₄ hn
  have hw : w ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  have ht := fixed_spill (w:=w) dvd_rfl hn h₂ h₃ h₄
  rw [fixedWeight,raw_eq_weight] at ht
  exact overflow_bound hw h₁.2.1 hD ht

end
end Linnik2.Blue

end

/- BlueCrest -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

variable [NeZero X] [NeZero w] [NeZero (span d X)]
lemma edge_base (hw : w ∣ wheel d) (hx : w ∣ X) (p u : Slot d) (b c : (ZMod w)ˣ) :
    (if fromThree (amount p) (amount u) then
      pair (echoTwo (cell b*(1 : ZMod X → ℝ)) p) (echoTwo (cell c*1) u) else 0) =
    edge p u b c := by
  by_cases h : fromThree (amount p) (amount u) ∧ joins p u b c
  · rw [ite_eq_left h.1,pair_joined hw hx b c h.2,edge,ite_eq_left h]
  rw [edge_term hw hx,edge,ite_eq_right h,zero_mul]

lemma row_pair (hw : w ∣ wheel d) (hx : w ∣ X) (b : (ZMod w)ˣ) :
    rowWeight d b = pair (cell b) (drift d (wheelWeight w X)) := by
  rw [drift_pair]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  simp_rw [←edge_base hw hx]
  split
  · rw [←mul_one (wheelWeight w X),echo_avg,mul_one,pair]
    simp only [pair,mul_expect]
    rw [expect_comm]
  simp

lemma cell_read (hx : w ∣ X) (b : (ZMod w)ˣ) (hi : Invariant w f) :
    pair (cell b) f = f (b.val.val:ℕ) := by
  rw [pair]
  simp_rw [cell_take b hi]
  rw [←expect_mul,cell_mass hx,one_mul]

lemma rows_four (hw : w ∣ wheel d) (hx : w ∣ X) (hi : Invariant w (wheelWeight w X)) :
    (𝔼 b : (ZMod w)ˣ, rowWeight d b ^4) =
    𝔼 y, wheelWeight w X y * drift d (wheelWeight w X) y ^ 4 := by
  have hf := inv_drift d hi
  have ht : Invariant w (fun y => drift d (wheelWeight w X) y^4) := by
    intro x y
    dsimp
    rw [hf]
  simp_rw [←cell_mean w,expect_mul]
  rw [expect_comm (f:=fun x b => cell b x * drift d (wheelWeight w X) x ^ 4)]
  refine expect_congr rfl fun b _ => ?_
  rw [row_pair hw hx,cell_read hx _ hf]
  exact (cell_read hx b ht).symm

end
end Linnik2.Blue

end

/- BlueLedger -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

variable [NeZero w]
lemma full_row (d : ℕ) (z : (ZMod w)ˣ → ℝ) :
    (𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 b : (ZMod w)ˣ, 𝔼 c : (ZMod w)ˣ, edge p u b c*z b) =
      𝔼 b, rowWeight d b*z b := by
  simp only [rowWeight,expect_mul]
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun p _ => by rw [expect_comm]

lemma full_both (d : ℕ) (z : (ZMod w)ˣ → ℝ) :
    (𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 b : (ZMod w)ˣ, 𝔼 c : (ZMod w)ˣ, edge p u b c*(z b+z c)) =
      2*(𝔼 b, rowWeight d b*z b) := by
  simp only [mul_add,expect_add_distrib]
  rw [two_mul,←full_row]
  rw [add_right_inj]
  rw [expect_comm]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun b _ => expect_congr rfl fun c _ => by rw [edge_symm]

lemma mag_ok {z : Fin d → ℝ} (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (p u : Slot d) :
    fourMag z p u ∈ Set.Icc (0:ℝ) 1 := by
  have hh (v : Slot d) : twoMag z v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hz _).1 (hz _).1,(mul_le_mul (hz _).2 (hz _).2 (hz _).1 zero_le_one).trans_eq
      (one_mul 1)⟩
  exact ⟨mul_nonneg (hh _).1 (hh _).1,
    (mul_le_mul (hh _).2 (hh _).2 (hh _).1 zero_le_one).trans_eq (one_mul 1)⟩

def toll (δ u r : ℝ) := (u-r)^2 + δ^2*u^2

lemma pay_pair {u v r s z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) u) (hs : s ∈ Set.Icc (0:ℝ) v) (hd : 0 ≤ δ) :
    δ*(z*(u*v)-z*(r*s)) ≤ toll δ u r + toll δ v s := by
  have h₁ := mul_le_mul hr.2 hs.2 hs.1 (hr.1.trans hr.2)
  rw [←mul_sub]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sub_nonneg.mpr h₁) hz.2) hd).trans ?_
  have h₂ := mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hs.2))
  unfold toll
  nlinarith only [h₂,sq_nonneg (u-r-δ*v),sq_nonneg (v-s-δ*u),
    mul_nonneg hd (sub_nonneg.mpr h₁)]

end
end Linnik2.Blue

end

/- BlueLabel -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

abbrev Program := (d : ℕ) → (Fin d → ℝ) → ℝ
def weightAt (P : Program) (d X : ℕ) [NeZero X] := fun y : ZMod X => P d (envelope d y)
def Pays (P : Program) (T : ℝ) : Prop :=
  ∀ {ι : Type} {ℱ : Filter ι} [NeBot ℱ] {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
    {k : ℕ} {o : Run 2 (k+1) neutral 0.5},
    ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁ → (𝒱 : Filter Sample) ≤ o.models →
    Depth k → 16384 < k+1 → ∀ ν : ℝ, 0 < ν →
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w [NeZero w], w ∣ wheel q.factorial →
    ∀ᶠ x in 𝒱, Enough w (fixedWeight q x) (L₁ j x) (weightAt P q.factorial x.modulus) T ν

structure Label where
  test : Program
  price : ℝ
  lower : 1 ≤ price
  cost : Pays test price
  nn : ∀ d X [NeZero d] [NeZero X] (y : ZMod X), 0 ≤ weightAt test d X y

def plain : Program := fun _ a => 𝔼 i, a i
def squared : Program := fun _ a => 𝔼 i, a i^2
def joint : Program := fun d a => (2+5*plain d a+2*squared d a)/9

def lowerGate (P : Program) (r t : ℝ) : Program := fun d a =>
  (1-squared d a)*gate r (P d a) + squared d a*gate t (P d a)

def highGate (P : Program) (r : ℝ) : Program := fun d a => gate r (P d a)
def tax : Program := fun d a => 1.18*squared d a - squared d a ^ 2
def zeroCharge : Program := fun _ _ => 1

lemma volume_cost : Pays zeroCharge 4.09754 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  exact total_cap h hv (Nat.lt_succ_of_lt hk.2.1) hν

def volume : Label := ⟨zeroCharge,4.09754,by norm_num,volume_cost,fun _ _ _ _ _ => zero_le_one⟩

lemma tariff_cost : Pays tax 1.29632 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  exact Finch.Quince.exact_tariff h hv hk hk' hν

def fee : Label := ⟨tax,1.29632,by norm_num,tariff_cost,by
  intro d X _ _ y
  obtain ⟨h₁,h₂⟩ := Orbit.intensity_unit (d:=d) 1 y
  change 0 ≤ 1.18*Orbit.intensity X d 1 y - Orbit.intensity X d 1 y ^2
  nlinarith only [h₁,h₂]⟩

lemma high_plain : Pays (highGate plain 0.71652) 0 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  obtain ⟨H⟩ := first_shield
  exact H.exact h hv (Nat.lt_succ_of_lt hk.2.1) hν

lemma high_squared : Pays (highGate squared 0.52206) 0 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  obtain ⟨H⟩ := second_shield
  exact H.exact h hv (Nat.lt_succ_of_lt hk.2.1) hν

end
end Linnik2.Blue

end

/- BlueSector -/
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

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {r₁ t₁ : ℝ}
lemma plain_gate [NeZero X] (d : ℕ) (r t : ℝ) :
    weightAt (lowerGate plain r t) d X = Finch.Pecan.sector d r t := by
  funext y
  simp only [weightAt,lowerGate,plain,squared,envelope,Finch.Pecan.sector,mean,
    Finch.Lilt.pulse,Complex.norm_conj]
  rfl

lemma joint_mean [NeZero X] [NeZero d] (y : ZMod X) :
    joint d (envelope d y) = Finch.Gem.mean d y := by
  simp only [joint,plain,squared,envelope,Finch.Gem.mean,Finch.Gem.mass,Finch.Metre.pulse,
    Complex.norm_conj,←expect_div,expect_add_distrib,←mul_expect,expect_const,
    univ_nonempty]
  ring

lemma joint_gate [NeZero X] [NeZero d] (r t : ℝ) :
    weightAt (lowerGate joint r t) d X = Finch.Garnet.sector d r t := by
  funext y
  rw [weightAt,lowerGate,joint_mean,Finch.Garnet.sector]
  rfl

lemma plain_cost (ht : 0.468 < t₁) (hr : t₁ ≤ r₁) (hs : r₁ ≤ 1) (hh : 1.350732 < r₁+t₁) :
    Pays (lowerGate plain r₁ t₁) 2.2043 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  simp_rw [plain_gate]
  exact Finch.Pecan.exact_sector h hv hk ht hr hs hh hν

lemma joint_cost (ht : 0.468 < t₁) (hr : t₁ ≤ r₁) (hs : r₁ ≤ 1) (hh : 1.401 < r₁+t₁) :
    Pays (lowerGate joint r₁ t₁) 2.2043 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  simp_rw [joint_gate]
  exact Finch.Garnet.exact_sector h hv hk ht hr hs hh hν

def firstSector (ht : 0.468 < t₁) (hr : t₁ ≤ r₁) (hs : r₁ ≤ 1) (hh : 1.350732 < r₁+t₁) :
    Label := ⟨lowerGate plain r₁ t₁,2.2043,by norm_num,plain_cost ht hr hs hh,by
    intro d X _ _ y
    rw [plain_gate]
    exact Finch.Pecan.sector_nn ..⟩

def secondSector (ht : 0.468 < t₁) (hr : t₁ ≤ r₁) (hs : r₁ ≤ 1) (hh : 1.401 < r₁+t₁) :
    Label := ⟨lowerGate joint r₁ t₁,2.2043,by norm_num,joint_cost ht hr hs hh,by
    intro d X _ _ y
    rw [joint_gate]
    exact Finch.Garnet.sector_nn ..⟩

end
end Linnik2.Blue

end

/- BlueSteel -/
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
open Finch.Elm (current current_safe current_fixed current_symm current_fare rootFee current_close)

def steel : Chart := fun d X [_] y => mean d y + 5*variance d X y

def alloy (k : ℕ) : Chart :=
  fun d X [_] y => (1/6)*current d k y + (5/6)*variance d X y

lemma alloy_safe [NeZero X] [NeZero d] (k : ℕ) (y : ZMod X) :
    alloy k d X y ∈ Set.Icc (0:ℝ) 1 ∧ 6 * alloy k d X y ≤ steel d X y := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := current_safe (D:=d) k y
  obtain ⟨h₄,h₅⟩ := Orbit.intensity_unit (d:=d) 1 y
  unfold alloy steel
  change (1/6)*current d k y + 5/6*Orbit.intensity X d 1 y ∈ _ ∧ _
  simp only [variance,Set.mem_Icc]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅]

lemma alloy_close [NeZero X] [NeZero d] {k : ℕ} (hk : (40000:ℝ) < k) (y : ZMod X) :
    steel d X y / 6 - alloy k d X y ≤ (3.2839/6-3.2838/6)/2 := by
  have h := current_close (D:=d) (n:=k) (δ:=1/20000) (by linarith only [hk]) y
  unfold steel alloy
  linarith only [h]

lemma alloy_level [NeZero X] (k d : ℕ) : Level d (alloy k d X) := by
  have hv := Level.var d X
  exact ⟨fun x => by simp only [alloy,current_symm k x,hv.even x],
    fun ht x => by simp only [alloy,current_fixed ht k x,hv.fixed ht x]⟩

def metalFee (j : ℕ) := (1/6)*rootFee j + (5/6)*1

lemma alloy_fare [NeZero X] [NeZero d] [NeZero (span d X)] (k : ℕ) :
    Fare (alloy k d X) (metalFee k) := by
  let a := Fare.rule X
  exact a.add (a.mul (a.nn (by norm_num : (0:ℝ) ≤ 1/6)) (current_fare k))
    (a.mul (a.nn (by norm_num : (0:ℝ) ≤ 5/6)) (Finch.Pecan.fare_var d X))

lemma steel_high [NeZero X] (d : ℕ) (y : ZMod X)
    (h : 3.2839 ≤ steel d X y) : 0.5 ≤ variance d X y := by
  have hu := first_sq d y
  rw [first_eq] at hu
  unfold steel at h
  by_contra! hc
  have hx : 0.78 ≤ mean d y := by linarith only [h,hc]
  nlinarith only [hu,hx,hc]

end
end Linnik2.Blue

end
