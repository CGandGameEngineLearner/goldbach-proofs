import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U33
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger034 for the common LinnikFiveUnconditional environment.

/- FenCenter -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

variable {ι : Type} [Fintype ι] {a : ι → ℤ} {b : ι → ℝ} {f g : ZMod X → ℝ}

lemma mod_wheel [NeZero X] (ht : T ∣ X) (x y : ZMod X) :
    (x+(T:ZMod X)*y).val ≡ x.val [MOD T] := by
  have hh : ∀ z : ZMod X, ((z.val:ℕ):ZMod T) = ZMod.castHom ht (ZMod T) z := by
    intro z
    rw [←map_natCast (ZMod.castHom ht (ZMod T)),ZMod.natCast_zmod_val]
  rw [←ZMod.natCast_eq_natCast_iff,hh,hh,map_add,map_mul,map_natCast,ZMod.natCast_self,
    zero_mul,add_zero]

lemma omega_inv [NeZero (wheel B)] [NeZero N] :
    Invariant (wheel B) (omegaW B (N:=N)) := by
  intro x y
  exact congrArg (Full.scale B) (mod_wheel (dvd_mul_right _ _) x y)

lemma weighted_center [NeZero X] (hg : Centered T g) :
    Centered T (weighted b a g) := by
  intro x
  simp only [avgClass,weighted]
  rw [expect_comm]
  refine expect_eq_zero fun i _ => ?_
  rw [←mul_expect]
  have eq (y : ZMod X) :
      x+(T:ZMod X)*y-a i = x-a i+(T:ZMod X)*y := by abel
  simp only [eq]
  change b i * avgClass T g (x-a i) = 0
  rw [hg,mul_zero]

lemma weighted_inv (hg : Invariant T g) : Invariant T (weighted b a g) := by
  intro x y
  refine expect_congr rfl fun i _ => ?_
  rw [show x+(T:ZMod X)*y-a i = x-a i+(T:ZMod X)*y by abel,hg]

lemma weighted_bound [Nonempty ι] (a : ι → ℤ) (hb : Weigh b) (hg : ∀ x, |g x| ≤ C)
    (x : ZMod X) : |weighted b a g x| ≤ C := by
  apply (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro i _
  rw [abs_mul,abs_of_nonneg (hb i).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb i).2).trans (hg _)

lemma decomposition [NeZero X] (a : ι → ℤ) (b : ι → ℝ) (f g : ZMod X → ℝ) (T : ℕ) :
    Model.pair f (weighted b a g) = Model.pair f (weighted b a (delta T g)) +
      Model.pair f (weighted b a (avgClass T g)) := by
  simp only [Model.pair,weighted,Half.delta,mul_sub,expect_sub_distrib,sub_add_cancel]

lemma centered_abs [NeZero X] (T : ℕ) (hg : ∀ x, |g x| ≤ C) (x : ZMod X) :
    |delta T g x| ≤ 2*C :=
  (abs_sub _ _).trans ((add_le_add (hg x) (class_le T hg x)).trans_eq (two_mul _).symm)


end
end Linnik2.Fen

end

/- FenLinear -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

variable {c : ℤ} {p₀ : Setting}

lemma normalized_bound [NeZero X] (hx : Large X) (hp : 1 ≤ sizeOfSet P)
    (hc : log X ≤ 3.501 * sizeOfSet P) {g : ZMod X → ℝ}
    (h : |𝔼 x, Skew.Band.Mean.normalize X (box P*box P) x.val * g x| ≤ ε) :
    |Model.pair (weight X P) g| ≤ 3.501 * ε := by
  have hl : 0 < log X := by linarith [hx.log]
  have hh : 0 < sizeOfSet P := zero_lt_one.trans_le hp
  have he : Model.pair (weight X P) g =
      log X / sizeOfSet P * (𝔼 x, Skew.Band.Mean.normalize X (box P*box P) x.val * g x) := by
    rw [Model.pair,mul_expect]
    refine expect_congr rfl fun x _ => ?_
    rw [weight,Skew.Band.Mean.normalize,Pi.mul_apply]
    field_simp
  rw [he,abs_mul,abs_of_pos (div_pos hl hh)]
  exact mul_le_mul ((div_le_iff₀ hh).mpr hc) h (abs_nonneg _) (by norm_num)

theorem positive_linear (p₀ : Setting) (hj : (p₀.width:ℝ)*carry j ≤ 0.00001)
    (hd : 0 < d) (hc : c ≠ 0) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ {b : Walker d (wheel n.factorial*N) → ℝ} {g : Dom n N → ℝ} {C : ℝ},
      Weigh b → 0 ≤ C → (∀ x, |g x| ≤ C) →
      |Model.pair (broad p₀ j n N - omegaW n.factorial)
        (weighted b (jump d c (wheel n.factorial*N)) g)| ≤ ε*C := by
  have hδ : 0 < ε/9 := by positivity
  obtain ⟨L,hL⟩ := weighted_test (slots j) hd hc hδ
  filter_upwards [eventually_ge_atTop L] with n hn
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  let : NeZero (wheel n.factorial) := ⟨hw.ne'⟩
  filter_upwards [fitted hb,value p₀ j hb,class_mean hb hj hδ,(dilation hw).eventually hL,
    (dilation hw).eventually ((span_grows hd).eventually_ge_atTop 1)] with N hf hv ht hl hs
  intro _ b g C hβ hC hg
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let a := jump d c (wheel n.factorial*N)
  let T := wheel n.factorial
  have e := squared hb hf.low hj hf.bottom hf.top (room hf.large)
  have h₁ := hl e (dvd_mul_right _ _) hn hβ (delta_center T g) (by positivity)
    (centered_abs T hg)
  have h₂ := normalized_bound hf.large (size_min hb _ _ _) hv.2.2.2.2.2 h₁
  have h₃ := ht (weighted_inv (a:=a) (b:=b) (average_inv T g)) hC
    (weighted_bound a hβ (class_le T hg))
  have h₄ : Model.pair (omegaW n.factorial) (weighted b a (Half.delta T g)) = 0 :=
    center_cancel omega_inv (weighted_center (delta_center T g))
  rw [decomposition _ _ _ _ T,Model.pair_sub,h₄,sub_zero]
  refine (abs_add_le _ _).trans ((add_le_add h₂ h₃).trans ?_)
  nlinarith only [mul_nonneg he.le hC]


end
end Linnik2.Fen

end

/- FenSigned -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

variable {c : ℤ} {p₀ : Setting}
variable {ι : Type} [Fintype ι] {b : ι → ℝ} {a : ι → ℤ} {f g v : ZMod X → ℝ}
variable [NeZero X]

lemma weighted_diff (a : ι → ℤ) (f g : ZMod X → ℝ) (p q : ι → ℝ) :
    Model.pair f (weighted (p-q) a g) =
      Model.pair f (weighted p a g) - Model.pair f (weighted q a g) := by
  simp only [Model.pair,weighted,Pi.sub_apply,sub_mul,mul_sub,expect_sub_distrib]

lemma signed_bound (hb : ∀ i, |b i| ≤ 1) (H : ∀ p : ι → ℝ, Weigh p →
    |Model.pair f (weighted p a g)| ≤ ε) : |Model.pair f (weighted b a g)| ≤ 2*ε := by
  let p (i : ι) := (1+b i)/2
  let q (i : ι) := (1-b i)/2
  have hp : Weigh p := by
    intro i
    unfold p
    constructor <;> linarith only [(abs_le.mp (hb i)).1,(abs_le.mp (hb i)).2]
  have hq : Weigh q := by
    intro i
    unfold q
    constructor <;> linarith only [(abs_le.mp (hb i)).1,(abs_le.mp (hb i)).2]
  have eq : b = p-q := by funext i;rw [Pi.sub_apply];unfold p q;ring
  rw [eq,weighted_diff,two_mul]
  exact (abs_sub _ _).trans (add_le_add (H _ hp) (H _ hq))

def sliced (t : Fin T) (g : ZMod X → ℝ) (x : ZMod X) :=
  if x.val % T = t.val then g x else 0

def marks (t : Fin T) (v : ZMod X → ℝ) (a : ι → ℤ) (i : ι) :=
  v (t.val+a i)

lemma mask_split (hT : 0 < T) (hv : Invariant T v) (a : ι → ℤ) (f g : ZMod X → ℝ) :
    Model.pair f (v*jumpMean a g) = ∑ t : Fin T,
      Model.pair f (weighted (marks t v a) a (sliced t g)) := by
  simp only [Model.pair,Pi.mul_apply,weighted,jumpMean,mul_expect]
  rw [←expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [←expect_sum_comm]
  refine expect_congr rfl fun i _ => ?_
  let y := x-(a i:ZMod X)
  let t : Fin T := ⟨y.val % T,Nat.mod_lt _ hT⟩
  rw [sum_eq_single t]
  · have hz : marks t v a i = v x := by
      have hi : Invariant T (fun z : ZMod X => v (z+(a i:ZMod X))) := by
        intro z u
        dsimp only
        rw [add_right_comm, hv]
      have he := inv_at hi y
      rw [show y+(a i:ZMod X) = x from sub_add_cancel _ _] at he
      exact he.symm
    rw [hz,sliced,ite_eq_left (show (x-(a i:ZMod X)).val % T = t.val from rfl)]
  · intro r _ hr
    have hh : (x-(a i:ZMod X)).val % T ≠ r.val := fun e => hr (Fin.ext e.symm)
    simp [sliced,hh]
  · simp

lemma mask_bound (hT : 0 < T) (hi : Invariant T v) (hv : ∀ x, |v x| ≤ 1)
    (hC : 0 ≤ C) (hg : ∀ x, |g x| ≤ C)
    (H : ∀ b : ι → ℝ, Weigh b → ∀ g : ZMod X → ℝ, (∀ x, |g x| ≤ C) →
      |Model.pair f (weighted b a g)| ≤ ε) :
    |Model.pair f (v*jumpMean a g)| ≤ T*(2*ε) := by
  rw [mask_split hT hi]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t : Fin T, 2*ε := by
      refine sum_le_sum fun t _ => signed_bound (fun i => hv _) (fun b hb => H b hb _ ?_)
      intro x
      unfold sliced
      split
      · exact hg _
      · rwa [abs_zero]
    _ = _ := by simp


end
end Linnik2.Fen

end

/- FenStride -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

variable {f g v : ZMod X → ℝ}
open Model

lemma drift_bound {ι ν : Type} [Fintype ι] [Fintype ν] [Nonempty ν] [NeZero X]
    (a : ι → ℤ) (l : ν → ZMod X) (hi : Invariant T v)
    (hv : ∀ x, |v x| ≤ 1) (hg : ∀ x, |g x| ≤ C)
    (H : ∀ v : ZMod X → ℝ, Invariant T v → (∀ x, |v x| ≤ 1) →
      ∀ g : ZMod X → ℝ, (∀ x, |g x| ≤ C) → |Model.pair f (v*jumpMean a g)| ≤ ε) :
    |Model.pair f (shift l (v*jumpMean a g))| ≤ ε := by
  simp only [Model.pair,shift_at,mul_expect]
  rw [expect_comm]
  apply (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro i _
  have ht := H (fun x => v (x+l i)) (fun x y =>
    (congrArg v (add_right_comm x _ _)).trans (hi _ _)) (fun x => hv _)
    (fun x => g (x+l i)) (fun x => hg _)
  simpa only [Model.pair,Pi.mul_apply,jumpMean,add_sub_right_comm] using ht

lemma twenty (hu : 2*exponent (Vertex Unit) < k) : 20 ≤ k := by
  have hh : 20 ≤ 2*exponent (Vertex Unit) := by
    simp only [exponent,Slot,Vertex,Fintype.card_prod,Fintype.card_coe,card_powerset,
      card_univ,Fintype.card_unique,Fintype.card_bool,Fintype.card_finset]
    norm_num
  exact hh.trans hu.le

theorem shifted (p₀ : Setting) (hj : (p₀.width:ℝ)*carry j ≤ 0.00001)
    (hd : 0 < d) (hh : 0 < h) (hk : 20 ≤ k) (hT : 0 < T) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ g ∈ Cube (Dom n N) D, ∀ v ∈ Cube (Dom n N) 1, Invariant T v →
      |Model.pair (broad p₀ j n N - omegaW n.factorial)
        (shift (ray _ d h) (v*strideTest _ d k h g))| ≤ ε := by
  have h₀ : -(h:ℤ)*2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by decide)
  have hδ : 0 < ε / (T*2*D) := by positivity
  filter_upwards [positive_linear p₀ hj hd h₀ hδ] with n hn
  filter_upwards [hn,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N hN hS
  intro _ g hg v hv hi
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  rw [strideTest,strides_twenty hk]
  refine drift_bound _ _ hi (cube.mp hv) (strides_bound _ _ _ (cube.mp hg)) ?_
  intro u hu h₁ f h₂
  refine (mask_bound hT hu h₁ hD.le h₂ (fun b hb _ hf => hN hb hD.le hf)).trans_eq ?_
  field_simp


end
end Linnik2.Fen

end

/- FenSlim -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Words

variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℝ} {F : Recipe}

omit [DecidableEq I] in
lemma depthY_depth (hL : 0 ≤ L)
    (hs : 0.28566*L*Fintype.card (Slot (Vertex I)) ≤ (0.99994:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      works (Vertex I) N ⌊(depthY N:ℝ)^L⌋₊ := by
  filter_upwards [depthY_bounds,eventually_ge_atTop 1] with N hy hn
  have hr := (Nat.floor_le (by positivity : (0:ℝ) ≤ (depthY N:ℝ)^L)).trans
    (rpow_le_rpow (Nat.cast_nonneg _) hy.2.2.1 hL)
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _)
  rw [←rpow_mul (Nat.cast_nonneg _),←rpow_mul_natCast (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hs

def provide (F : Recipe) : Stream := fun n N =>
  let B := n.factorial
  let y := depthY N
  rebase B (lattice B y (F (band B y) y) N)

theorem supply (hF : Half.Ready F L D)
    (he : 0.28566*L*Fintype.card (Slot (Vertex I)) ≤ (0.99994:ℝ)) :
    Serves I (provide F) := by
  constructor
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [depthY_bounds] with N hn
    intro _ x
    unfold provide rebase lift
    have hh : 1 ≤ depthY N := le_trans (by decide) hn.1
    exact mul_nonneg (scale_nn _ _)
      (div_nonneg (sq_nonneg _) (zero_le_one.trans (mass_lower (band ..).law (hF.zero _ _ hh))))
  intro m hm ε hε
  filter_upwards [general I hm hε hF.cost] with n hg
  obtain ⟨M₀,N₀,hg⟩ := hg
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  filter_upwards [span_fit I hw hb 1 m, (dilation hw).eventually ((span_grows hb).eventually_ge_atTop M₀),
    eventually_ge_atTop N₀,depthY_grows.eventually (hF.ratio _ hb),depthY_bounds,
    depthY_depth hF.pos he] with N hc hM hN hh hy hv
  intro _
  have hh' : 1 ≤ depthY N := le_trans (by decide) hy.1
  refine ⟨_,rfl,hg _ hM N hN hc.1 _ hy.2.1 _ hv _ ?_ (hF.zero _ _ hh') hh⟩
  intro A ha
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Nat.le_floor
    (hF.bounds _ _ hh' (fun p => top p) _ ha)⟩

def slim (p : Setting) (j : ℕ) := provide (p.leftPart j)

theorem ready_tail (p : Setting) (I : Type*) [Fintype I] [DecidableEq I] :
    ∀ᶠ j : ℕ in atTop, p.first ≤ j ∧ Serves I (slim p j) := by
  have h := (((Hybrid.carry_limit p.width).const_mul (0.28566:ℝ)).mul_const
    (Fintype.card (Slot (Vertex I)):ℝ))
  rw [mul_zero,zero_mul] at h
  filter_upwards [eventually_ge_atTop p.first,h.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 0.99994))] with j hj hv
  exact ⟨hj,supply (p.fit_tail hj) hv⟩


end
end Linnik2.Fen

end

/- FenCost -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

variable {Z : Sieve.Shell.Band} {A : Finset Z.Idx}
open Words

lemma bounded_poly {P : Type*} [Fintype P] [DecidableEq P] {L : ℕ}
    {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, DecidableEq (Ω p)] {c : P → ℝ}
    {b : P → Fin L} {U : Finset (Finset P)}
    (h : Law Ω c) (g : light Ω b 20) (s x : Space Ω) {H : ℝ}
    (hU : U ⊆ (Hybrid.front b j univ).powerset)
    (hh : ∑ p ∈ Hybrid.front b j univ, hit (s p) (x p) ≤ H) :
    |poly c U s x| ≤ exp (40*j+H) := by
  unfold poly basis
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_prod]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hU
    (fun _ _ _ => prod_nonneg fun _ _ => abs_nonneg _)) ?_
  rw [←prod_one_add]
  have hu (p : P) : 1 + |col (c p) (s p) (x p)| ≤
      exp (2*rate (Ω p)+hit (s p) (x p)) := by
    rw [add_comm]
    exact (add_le_add_left (col_l1 (h.form p) (h.lo p) (h.hi p) _ _) 1).trans (add_one_le_exp _)
  refine le_trans (prod_le_prod₀ (fun p _ => by positivity) (fun p _ => hu p)) ?_
  rw [←exp_sum,exp_le_exp,sum_add_distrib,←mul_sum]
  linarith only [hh,Hybrid.light_prefix g j]

lemma price_column {r : ℕ} (U : Finset (Finset (band B y).Idx)) (x : ZMod N) :
    poly (band B y).muler U (AP.target B y r) (sample (band B y).num x) =
      box (numbers _ U) (r+wheel B*x.val:ℕ) := by
  rw [poly,Half.box,pulse,numbers,sum_image (modOf_inj _).injOn]
  simp only [one_mul,basis_eq]

lemma keep_cost (hy : 1 < y) {x : ZMod N} {r : ℕ} (h₀ : 0 < r+wheel B*x.val)
    (he : r+wheel B*x.val ≤ y^5) (j : ℕ) :
    box (rightSet B y j) (r+wheel B*x.val:ℕ)^2 /
       Hybrid.price (band B y) (kept _ y j) ≤ Setting.fee j := by
  have hh := Hybrid.hit_bound hy h₀ he j
  have hd := bounded_poly (U:=kept (band B y) y j) (band B y).law (Hybrid.light20 fun _ =>
    top _) _ _ (filter_subset ..) hh
  rw [price_column] at hd
  refine (div_le_self (sq_nonneg _) (mass_lower (band ..).law (kept_empty ..))).trans ?_
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hd _

lemma raw_cost (hy : 1 < y) {x : ZMod N} {r : ℕ} (h₀ : 0 < r+wheel B*x.val)
    (he : r+wheel B*x.val ≤ y^5) (K j : ℕ) :
    box (raw B y K j) (r+wheel B*x.val:ℕ)^2 / sizeOfSet (raw B y K j) ≤
      Setting.fee j * lattice B y (Hybrid.rest _ y K j) N r x := by
  rw [raw_prod,Pi.mul_apply,raw_price,mul_pow,mul_div_mul_comm,mul_comm (Setting.fee j),
    Words.lattice,Sieve.Shell.Band.layer,Sieve.Shell.squareWeight,price_column]
  exact mul_le_mul_of_nonneg_left (keep_cost hy h₀ he j)
    (div_nonneg (sq_nonneg _) (zero_le_one.trans (mass_lower (band ..).law (Hybrid.tail_zero ..))))


end
end Linnik2.Fen

end

/- BendShape -/
section
namespace Linnik2.Cubes.Full.Half.Bend
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] {J : Type*} [Fintype J]
variable {X n N h k d q s i : ℕ} [NeZero N] {ε : ℝ}
variable {p : Setting} {F G U V : Dom n N → ℝ}

def Solo (d k n : ℕ) (f : ZMod X → ℝ) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ n ∧ ∃ u ∈ Cube (ZMod X) 1,
    ∃ χ ∈ Cube (ZMod X) 1, Invariant (wheel n.factorial) χ ∧
      f = χ * strideTest X d k q u

def Atom (I : Type*) [Fintype I] (d h k n N : ℕ) [NeZero N] (f : Dom n N → ℝ) :=
  ∃ g, Stacked I d h k n 1 g ∧ ∃ q : ℕ, 0 < q ∧ q ≤ n ∧
    ∃ u : RangeX n N d → Dom n N → ℝ, (∀ j x, |u j x| ≤ 1) ∧
    ∃ ψ, Masked n N d ψ ∧ f = tapped (ray _ d h) g (fun j => ψ j * strideTest _ d k q (u j))

lemma Solo.bound {f : ZMod X → ℝ} [NeZero (span d X)]
    (hf : Solo d k n f) (x : ZMod X) : |f x| ≤ 1 := by
  obtain ⟨q,_,_,u,hu,χ,hχ,_,rfl⟩ := hf
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hχ _)).trans
    (strideTest_bound k q (cube.mp hu) x)

lemma Atom.bound [NeZero (span d (wheel n.factorial*N))]
    (hf : Atom I d h k n N F) (x : Dom n N) : |F x| ≤ 1 := by
  obtain ⟨g,hg,q,_,_,u,hu,ψ,hψ,rfl⟩ := hf
  apply tapped_bound _ (cube.mp hg.bound)
  intro j y
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cube.mp (hψ.1 j) _)).trans
    (strideTest_bound k q (hu j) y)

lemma swapped (hf : Stacked I d h k n 1 F) (hg : Solo d k n G)
    (B : RangeX n N d → Dom n N) :
    Atom I d h k n N (tapped (ray _ d h) F (fun j => moveBy (B j) G)) := by
  obtain ⟨q,hq,hn,u,hu,χ,hχ,hi,rfl⟩ := hg
  refine ⟨F,hf,q,hq,hn,fun j => moveBy (B j) u,fun _ _ => cube.mp hu _,
    fun j => moveBy (B j) χ,⟨fun _ => cube.mpr fun _ => cube.mp hχ _,?_⟩,?_⟩
  · intro j x y
    dsimp only [moveBy]
    rw [add_right_comm]
    exact hi _ _
  congr 1
  funext j x
  simp only [moveBy,Pi.mul_apply,strideTest,strides,add_right_comm x (B j)]


end
end Linnik2.Cubes.Full.Half.Bend

end

/- BendTurn -/
section
namespace Linnik2.Cubes.Full.Half.Bend
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] {J : Type*} [Fintype J]
variable {X n N h k d q s i : ℕ} [NeZero N] {ε : ℝ}
variable {p : Setting} {F G U V : Dom n N → ℝ}

def jump (X h j : ℕ) : ZMod X := ↑(h*2^j : ℕ)
def arm (h : ℕ) (f g : ZMod X → ℝ) (x : ZMod X) :=
  𝔼 j : Fin (span 1 X), f (x+jump X h (j.val+1)) * g (x+jump X h (j.val+2))

def Ready (I : Type*) [Fintype I] (h k n N : ℕ) [NeZero N] (f : Dom n N → ℝ) :=
  Atom I 1 h k n N f ∨ ∃ u v, Solo 1 k n u ∧ Stacked I 1 h k n 1 v ∧ f = arm h u v

lemma direct (hf : Stacked I 1 h k n 1 F) (hg : Solo 1 k n G) :
    Ready I h k n N (arm h F G) := by
  left
  have he : arm h F G = tapped (ray _ 1 h) F
      (fun j => moveBy (jump _ h (j.val+2)) G) := by
    funext x
    simp only [tapped,ray,one_mul,moveBy,arm,jump]
  rw [he]
  exact swapped hf hg _

lemma turned (hf : Solo 1 k n F) (hg : Stacked I 1 h k n 1 G) :
    Ready I h k n N (arm h F G) :=
  Or.inr ⟨F,G,hf,hg,rfl⟩

lemma roll (L : ℕ) (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    |(𝔼 j : Fin L, f (j.val+1))-(𝔼 j : Fin L, f j.val)| ≤ 2/L := by
  rw [←expect_sub_distrib,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun j => f (j+1)-f j),sum_range_sub,
    abs_div,abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans ((add_le_add (hf L) (hf 0)).trans_eq
    (by norm_num))) (by positivity)

variable [NeZero (span 1 (wheel n.factorial*N))]

lemma Ready.bound (hf : Ready I h k n N F) (x : Dom n N) : |F x| ≤ 1 := by
  rcases hf with hf|⟨u,v,hu,hv,rfl⟩
  · exact hf.bound x
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun j _ => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hu.bound _)).trans (cube.mp hv.bound _)

lemma Ready.turn (hf : Ready I h k n N F) :
    ∃ f, Atom I 1 h k n N f ∧ ∀ x, |F x-f x| ≤ 2/(span 1 (wheel n.factorial*N):ℝ) := by
  rcases hf with hf|⟨u,v,hu,hv,rfl⟩
  · exact ⟨F,hf,fun _ => by rw [sub_self,abs_zero]; positivity⟩
  refine ⟨_,swapped hv hu (fun j => jump _ h j.val),fun x => ?_⟩
  simp only [arm,tapped,ray,moveBy,one_mul,jump,mul_comm (v _)]
  apply roll _ (fun j => u (x+jump _ h j)*v (x+jump _ h (j+1)))
  intro j
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hu.bound _)).trans (cube.mp hv.bound _)


end
end Linnik2.Cubes.Full.Half.Bend

end

/- BendCost -/
section
namespace Linnik2.Cubes.Full.Half.Bend
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] {J : Type*} [Fintype J]
variable {X n N h k d q s i : ℕ} [NeZero N] {ε : ℝ}
variable {p : Setting} {F G U V : Dom n N → ℝ}

def traces (I : Type*) [Fintype I] (h k n N : ℕ) [NeZero N] : Set (Dom n N → ℝ) :=
  {f | Ready I h k n N f}

theorem compared [DecidableEq I] [Nonempty I]
    (hi : Serves (Option (Option (Bool × Unit))) (p.narrow i)) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × Bool × Bool × I)) < k)
    (hk' : Setting.twoDeep (Bool × Bool × I) k)
    (ht : 2*exponent (Vertex (Option (Option (Bool × Unit)))) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Moor.Block (traces I h k n N) (p.narrow i n N-omegaW n.factorial) ε := by
  filter_upwards [Setting.tapped_compare (I:=I) hi zero_lt_one hh hk hk' ht (half_pos he),
    hi.mass_bound] with n hn hm
  have hx := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows (show 0<1 by decide))
  have hy := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm,hy.eventually (hx.eventually_ge_atTop (24/ε)),
    hy.eventually ((span_grows zero_lt_one).eventually_ge_atTop 1)] with N hc hM hb hl
  intro _ F hF G hG
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨Nat.ne_of_gt hl⟩
  change Ready I h k n N F at hF
  change Ready I h k n N G at hG
  obtain ⟨f,hf,htf⟩ := hF.turn
  obtain ⟨g,hg,htg⟩ := hG.turn
  have hp := price_sup (z:=F*G) (t:=f*g)
    (ε:=2/(span 1 (wheel n.factorial*N):ℝ)+2/(span 1 (wheel n.factorial*N):ℝ))
    hM (fun x => small_pair _ _ _ _ (hF.bound x) (hg.bound x) (htf x) (htg x))
  have hb' : 2/(span 1 (wheel n.factorial*N):ℝ) ≤ ε/12 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < span 1 (wheel n.factorial*N))]
    change 24/ε ≤ (span 1 (wheel n.factorial*N):ℝ) at hb
    linarith only [(div_le_iff₀ he).mp hb]
  apply hp.trans
  obtain ⟨a,ha,r,hr,hr',u,hu,ψ,hψ,rfl⟩ := hf
  obtain ⟨b,hb,s,hs,hs',v,hv,χ,hχ,rfl⟩ := hg
  exact (add_le_add_left (hc a b ha hb r s hr hr' hs hs' u v hu hv ψ χ hψ hχ) _).trans
    (by linarith only [hb'])


end
end Linnik2.Cubes.Full.Half.Bend

end

/- BendProfit -/
section
namespace Linnik2.Moor
open Finset Real Filter Function Model
open scoped BigOperators Topology Classical
noncomputable section

variable {G : Type*} {U : Set (G → ℝ)} {f g z w p : G → ℝ}
variable {A B ε δ : ℝ} {n K : ℕ}
variable [Fintype G]

lemma rise (p z f g : G → ℝ) (hg : wsize z g ≤ 1) (hh : δ < |pair (p-z*f) g|)
    (hd : 0 < δ) :
    ∃ t : ℝ, |t| = δ ∧ profit p z f + δ^2 ≤ profit p z (f+t • g) := by
  have hs := mul_le_mul_of_nonneg_left hg (sq_nonneg δ)
  rcases lt_abs.mp hh with h|h
  · refine ⟨δ,abs_of_pos hd,?_⟩
    rw [change_profit]
    linarith only [hs,mul_lt_mul_of_pos_left h hd]
  · refine ⟨-δ,(abs_neg δ).trans (abs_of_pos hd),?_⟩
    rw [change_profit]
    linarith only [hs,mul_lt_mul_of_pos_left h hd]

lemma Block.budget (h : Block U (w-z) ε)
    (hm : mass p ≤ 3) (ha : 0 < A) (hd : ∀ i, |p i| ≤ A * w i)
    (ht : (n*δ)^2*ε ≤ 1) (hf : Walk U δ n f) :
    profit p z f + wsize z f/2 ≤ 2*(3*A)+1 := by
  have hl := ((abs_le.mp (h.read hf)).2).trans ht
  simp only [wsize,Pi.sub_apply,sub_mul,expect_sub_distrib] at hl
  have hs : wsize w f ≤ wsize z f+1 := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp hl
  exact score (tally hm ha.le hd hs) (by positivity)

def Cover (U : Set (G → ℝ)) (p z : G → ℝ) (δ : ℝ) (K : ℕ) (B : ℝ) :=
  ∃ n ≤ K, ∃ f, Walk U δ n f ∧ wsize z f ≤ B ∧ ∀ g ∈ U, |pair (p-z*f) g| ≤ δ

theorem Block.cover (h : Block U (w-z) ε) (hz : ∀ i, 0 ≤ z i)
    (hm : mass p ≤ 3) (ha : 0 < A) (hd : ∀ i, |p i| ≤ A * w i)
    (hδ : 0 < δ) (he : 0 ≤ ε) (ht : (K*δ)^2*ε ≤ 1)
    (hk : 2*(3*A)+1 < K*δ^2) (hs : ∀ g ∈ U, wsize z g ≤ 1) :
    Cover U p z δ K (2*(2*(3*A)+1)) := by
  have hr (n : ℕ) (hn : n ≤ K) (f : G → ℝ) (hf : Walk U δ n f) :
      profit p z f + wsize z f/2 ≤ 2*(3*A)+1 := by
    apply h.budget hm ha hd _ hf
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n*δ)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hδ.le) 2) he).trans ht
  unfold Cover
  by_contra! hj
  have hw (n : ℕ) (hn : n ≤ K) : ∃ f, Walk U δ n f ∧ n*δ^2 ≤ profit p z f := by
    induction n with
    | zero => exact ⟨0,Walk.nil,by simp [profit,pair,wsize]⟩
    | succ n ih =>
      have hl := Nat.le_of_succ_le hn
      obtain ⟨f,hf,hp⟩ := ih hl
      have ht : wsize z f ≤ 2*(2*(3*A)+1) := by
        linarith only [hr n hl f hf,(show 0 ≤ profit p z f from (by positivity : (0:ℝ) ≤ n*δ^2).trans hp)]
      obtain ⟨g,hg,hy⟩ := hj n hl f hf ht
      obtain ⟨c,hc,hg'⟩ := rise p z f g (hs g hg) hy hδ
      refine ⟨_,Walk.add hf hg hc,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add hp le_rfl).trans hg'
  obtain ⟨f,hf,hp⟩ := hw K le_rfl
  linarith only [hp,hk,hr K le_rfl f hf,wsize_nn hz f]


end
end Linnik2.Moor

end

/- BendCover -/
section
namespace Linnik2.Cubes.Full.Half.Bend
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] {J : Type*} [Fintype J]
variable {X n N h k d q s i : ℕ} [NeZero N] {ε : ℝ}
variable {p : Setting} {F G U V : Dom n N → ℝ}

variable {j : ℕ}

def deep (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) :=
  2*exponent (Vertex (Bool × Bool × Bool × I)) < k ∧
  Setting.twoDeep (Bool × Bool × I) k ∧ 2*exponent (Vertex (Option (Option (Bool × Unit)))) < k

theorem covered [DecidableEq I] [Nonempty I] (hi' : p.first ≤ i)
    (hi : Serves (Option (Option (Bool × Unit))) (p.narrow i)) (hh : 0 < h)
    (hk : deep I k)
    (hj : 2*(3*(4.001*Setting.fee i))+1 < 2^j) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ f : Dom n N → ℝ, (∀ x, |f x| ≤ P _ x) →
        Moor.Cover (traces I h k n N) f (omegaW n.factorial)
          ((2:ℝ)⁻¹^j) (2^(3*j)) (2*(2*(3*(4.001*Setting.fee i))+1)) := by
  have ha : 0 < 4.001*Setting.fee i := mul_pos (by norm_num) (Setting.fee_pos i)
  filter_upwards [compared hi hh hk.1 hk.2.1 hk.2.2
    (show 0 < (2:ℝ)⁻¹^(4*j) by positivity)] with n hn
  have hy := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,p.prime_dom n,p.wide_le hi' n,hy.eventually (PNT zero_lt_one),
    hy.eventually ((span_grows zero_lt_one).eventually_ge_atTop 1)] with N hc hp hw ht hl
  intro _ f hf
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨Nat.ne_of_gt hl⟩
  have hm : Model.mass f ≤ 3 := by
    refine (expect_le_expect (fun x _ => hf x)).trans ?_
    linarith only [(abs_le.mp ht).2]
  have hd (x : Dom n N) : |f x| ≤ 4.001*Setting.fee i*p.narrow i n N x := by
    rw [mul_assoc]
    exact ((hf x).trans (hp x)).trans (mul_le_mul_of_nonneg_left (hw x) (by norm_num))
  refine Moor.Block.cover hc (fun _ => scale_nn _ _) hm ha hd (by positivity) (by positivity)
    (Moor.net_error j).le (hj.trans_eq (Moor.net_growth j).symm) ?_
  intro g hg
  change Ready I h k n N g at hg
  have h₁ := wsize_bounded (w:=omegaW n.factorial) (fun _ => scale_nn _ _) (cube.mpr hg.bound)
  rwa [wheel_mean (Nat.factorial_pos n),one_pow,mul_one] at h₁


end
end Linnik2.Cubes.Full.Half.Bend

end

/- BendOrdinary -/
section
namespace Linnik2.Cubes.Full.Half.Bend
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] {J : Type*} [Fintype J]
variable {X n N h k d q s i : ℕ} [NeZero N] {ε : ℝ}
variable {p : Setting} {F G U V : Dom n N → ℝ}

variable [NeZero (span 1 (wheel n.factorial*N))]

omit [NeZero N] in
lemma base : Stacked I 1 h k n 1 (1 : Dom n N → ℝ) := by
  refine ⟨fun _ => 1,fun _ _ => abs_one.le,1,cube.mpr (fun _ => abs_one.le),fun _ _ => rfl,?_⟩
  funext x
  simp [weave,fullTest,probeList,expect_const univ_nonempty]

lemma Solo.ready (hf : Solo 1 k n F) : Ready I h k n N F := by
  left
  have hc := swapped (I:=I) (h:=h) base hf (fun _ => 0)
  have h₀ : tapped (ray _ 1 h) 1 (fun _ => moveBy 0 F) = F := by
    funext x
    simp only [tapped,moveBy,Pi.one_apply,one_mul,add_zero,expect_const univ_nonempty]
  rwa [h₀] at hc

lemma Ready.extend (hf : Ready I h k n N F) (hg : Ready I h k n N G)
    (w μ : Dom n N → ℝ) {δ : ℝ} {K : ℕ}
    (hh : Moor.Cover (traces I h k n N) μ w δ K ε) :
    ∃ v, wsize w v ≤ ε ∧ |pair (μ-w*v) F| ≤ δ ∧ |pair (μ-w*v) G| ≤ δ ∧
      ∀ g, Solo 1 k n g → |pair (μ-w*v) g| ≤ δ := by
  obtain ⟨_,_,v,_,hv,hv'⟩ := hh
  exact ⟨v,hv,hv' F hf,hv' G hg,fun g hg' => hv' g (hg'.ready (I:=I) (h:=h))⟩


end
end Linnik2.Cubes.Full.Half.Bend

end

/- ShoalLocal -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

def weight (p χ : ZMod X → ℝ) [NeZero X] :=
  𝔼 x, p x * |χ x|

lemma weight_nn [NeZero X] (hp : ∀ x, 0 ≤ f x) (χ : ZMod X → ℝ) :
    0 ≤ weight f χ :=
  expect_nonneg fun _ _ => mul_nonneg (hp _) (abs_nonneg _)

lemma local_sum [NeZero (wheel B)] (hb : 0 < B) (hy : wheel B ≤ y)
    (hz : (∏ p, (band B y).num p) ≤ z) (v : ZMod (wheel B*N) → ℝ)
    (D : ℝ) (h : ∀ r : Fin (wheel B),
      |𝔼 x : ZMod N, ((band B y).tilt (target B y r.val) z x-1) * v (embed (wheel B) r.val x)| ≤ D)
    (χ : ZMod (wheel B*N) → ℝ) (hi : Invariant (wheel B) χ) :
    |𝔼 x, (smallWheel y _ x-omegaW B x) * (χ x*v x)| ≤ weight (omegaW B) χ * D := by
  have hf (r : ℕ) (x : ZMod N) : χ (embed (wheel B) r x) = χ (↑r) := by
    simp only [embed,Nat.cast_add,Nat.cast_mul]
    exact hi _ _
  rw [weight,classes_avg,classes_avg (u:=fun x => omegaW B x*|χ x|),expect_mul]
  refine (abs_expect_le _ _).trans (expect_le_expect ?_)
  intro r _
  simp only [smallWheel_embed hb hy hz r.isLt,omegaW,lift_embed _ r.isLt,hf,
    expect_const univ_nonempty,←mul_sub_one,mul_mul_mul_comm _ _ (χ _),←mul_expect,abs_mul,
    abs_of_nonneg (scale_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h r) (mul_nonneg (scale_nn _ _) (abs_nonneg _))


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalBatch -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

theorem weighed_batch [NeZero M] [NeZero (wheel B)] [Nonempty I] [Nonempty J]
    (hb : 0 < B) (hy : wheel B ≤ y) (hz : (∏ p, (band B y).num p) ≤ z)
    (h : FrameBound I B M m y z N C (σ^(2^Fintype.card I))) (hs : 0 ≤ σ) (hR : 0 < R)
    (a : I → J → Fin m → ℕ) (ha : Valid B C a)
    (u : I → ZMod (wheel B*N) → ℝ) (hu : ∀ i x, |u i x| ≤ R)
    (χ : ZMod (wheel B*N) → ℝ) (hi : Invariant (wheel B) χ) :
    |𝔼 x, (smallWheel y _ x-omegaW B x) *
      (χ x * ∏ i, batch M B (a i) (u i) x)| ≤ weight (omegaW B) χ * (R^Fintype.card I * σ) := by
  refine local_sum hb hy hz (fun x => ∏ i, batch M B (a i) (u i) x) _ ?_ χ hi
  intro r
  exact short_class h hs hR a ha u hu r.val

theorem weighed_strides [Nonempty I] (hd : 0 < d) (hm : 0 < m)
    (hs : 0 < σ) (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, d*b = n.factorial → ∀ y : ℕ, wheel n.factorial ≤ y →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    ∀ χ : Dom n N → ℝ, Invariant (wheel n.factorial) χ →
    |𝔼 x, (smallWheel y _ x-omegaW n.factorial x) *
      (χ x * ∏ i, strides (strideDepth b n N) d m (a i) (u i) x)| ≤
      weight (omegaW n.factorial) χ * (R^Fintype.card I * σ) := by
  filter_upwards [fixed_available I hm (pow_pos hs (2^Fintype.card I))] with n hn
  intro b he y hy
  obtain ⟨z,hz,h⟩ := hn y
  have hb := Nat.factorial_pos n
  have hp : 0 < d*b := he.symm ▸ hb
  let : NeZero b := ⟨(Nat.pos_of_mul_pos_left hp).ne'⟩
  have hg := (span_grows hb).comp (dilation (wheel_pos hb))
  filter_upwards [h (n*2^n.factorial),hg.eventually_ge_atTop 1] with N hN hp'
  intro _ a ha hc u hu χ hi
  let : NeZero (span n.factorial (wheel n.factorial*N)) := ⟨(show 0 < _ from hp').ne'⟩
  simp only [strideDepth,split_stride,he]
  exact weighed_batch hb hy hz hN hs.le hR _ (valid_stride hd he a ha hc) u hu χ hi


lemma relative (hb : 0 < n.factorial) (hy : wheel n.factorial ≤ y) (x : Dom n N) :
    |smallWheel y _ x-omegaW n.factorial x| ≤
      (|Shell.euler (primes y)| + residueMass n.factorial)*omegaW n.factorial x := by
  by_cases h : (wheel n.factorial).Coprime x.val
  · refine (short_cap _ _ _ x).trans (le_mul_of_one_le_right
      (by have hp := residue_ge n.factorial;positivity) ?_)
    rw [←wheelRaw_eq,wheelRaw,scale,ite_eq_left h]
    exact residue_ge _
  have hn : ¬ ∀ p ∈ primes y, ¬p ∣ x.val := by
    intro a
    exact h ((avoid_equiv (r:=x.val) hb hy (0:ZMod N)).mp (by simpa using a)).1
  rw [←wheelRaw_eq,wheelRaw,scale,ite_eq_right h,smallWheel,ite_eq_right hn]
  simp


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalClose -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

theorem weighed_limit [Nonempty I] (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, wheel n.factorial ≤ y →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : I → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ : Dom n N → ℝ, Invariant (wheel n.factorial) χ →
    |𝔼 x, (smallWheel y _ x-omegaW n.factorial x) *
      (χ x * ∏ i, strideTest (wheel n.factorial*N) d k (a i) (u i) x)| ≤
      weight (omegaW n.factorial) χ * ε := by
  filter_upwards [weighed_strides (I:=I) hd hk (half_pos he) zero_lt_one,
    eventually_ge_atTop d] with n hn h₀
  obtain ⟨b,hb'⟩ := Nat.dvd_factorial hd h₀
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb' ▸ Nat.factorial_pos n : 0 < d*b)
  intro y hy
  let C := |Shell.euler (primes y)| + residueMass n.factorial
  have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) (zero_lt_one.trans_le (residue_ge _))
  let δ := ε/2/(C*Fintype.card I)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx := close_strides k hd hpos hδ
  rw [←hb'] at hx
  have hb := Nat.factorial_pos n
  filter_upwards [hn b hb'.symm y hy,(dilation (wheel_pos hb)).eventually hx] with N hN hX
  intro _ a ha hc u hu χ hi
  have hh : 0 < strideDepth b n N := Nat.mul_pos hX.1 hpos
  let : NeZero (strideDepth b n N) := ⟨hh.ne'⟩
  let : NeZero (span d (wheel n.factorial*N)) := ⟨hX.2.1.ne'⟩
  have hu' := hN a ha hc u hu χ hi
  rw [one_pow,one_mul] at hu'
  refine le_trans (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ?_))
    (show weight (omegaW n.factorial) χ * (ε/2) + _ ≤ _ from
      (add_le_add le_rfl hu').trans_eq (by rw [←mul_add,add_halves]))
  rw [←expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  rw [weight,expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul]
  have hq := short_gap univ _ _ (fun i => strideTest_bound (d:=d) k (a i) (hu i) x)
    (fun i => strides_bound (M:=strideDepth b n N) d k (a i) (hu i) x)
    (fun i => hX.2.2 (a i) (u i) (hu i) x)
  rw [card_univ] at hq
  have hn : 0 ≤ omegaW n.factorial x := scale_nn _ _
  refine (mul_le_mul (relative hb hy x) (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    (by positivity) (mul_nonneg hC.le hn)).trans_eq ?_
  change C*_ * (|χ x| * (_*δ)) = _
  rw [show C*omegaW n.factorial x*(|χ x| * ((Fintype.card I:ℝ)*δ)) =
      omegaW n.factorial x*|χ x| * ((C*Fintype.card I)*δ) by ring]
  rw [show C*(Fintype.card I:ℝ)*δ = ε/2 from mul_div_cancel₀ (ε/2) (by positivity)]


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalRaw -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

theorem weighed_raw [Nonempty I] (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, wheel n.factorial ≤ y →
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
    ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ : ZMod X → ℝ, Invariant (wheel n.factorial) χ →
    |𝔼 x, (smallWheel y X x-wheelRaw n X x) *
      (χ x * ∏ i, strideTest X d k (a i) (u i) x)| ≤ weight (wheelRaw n X) χ * ε := by
  filter_upwards [weighed_limit (I:=I) hd hk he] with n hn
  intro y hy
  suffices h : ∀ᶠ X : ℕ in atTop, wheel n.factorial ∣ X →
      ∀ [NeZero X], ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
      ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
      ∀ χ : ZMod X → ℝ, Invariant (wheel n.factorial) χ →
      |𝔼 x, (smallWheel y X x-wheelRaw n X x) * (χ x * ∏ i, strideTest X d k (a i) (u i) x)| ≤ weight (wheelRaw n X) χ * ε from
    h.mono fun _ hh _ hX => hh hX
  apply eventually_quotient
  filter_upwards [hn y hy,eventually_ge_atTop 1] with N hN hp
  let : NeZero N := ⟨by omega⟩
  intro _ a ha hc u hu χ hi
  simp only [weight,wheelRaw_eq]
  exact hN a ha hc u hu χ hi


lemma enlarge {S : ℕ} (hs : T ∣ S) (hi : Invariant T f) :
    Invariant S f := by
  obtain ⟨r,rfl⟩ := hs
  intro x y
  rw [Nat.cast_mul,mul_assoc]
  exact hi _ _

lemma raw_weight_nn [NeZero X] (n : ℕ) (f : ZMod X → ℝ) :
    0 ≤ weight (wheelRaw n X) f := weight_nn (fun _ => scale_nn _ _) f

theorem relative_mean (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, wheel n.factorial ≤ y →
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel n.factorial ∣ X →
    ∀ χ : ZMod X → ℝ, Invariant (wheel n.factorial) χ →
    |weight (smallWheel y X) χ - weight (wheelRaw n X) χ| ≤ weight (wheelRaw n X) χ * ε := by
  filter_upwards [weighed_raw (I:=Unit) zero_lt_one zero_lt_one he,eventually_ge_atTop 1] with n hn h₁
  intro y hy
  filter_upwards [hn y hy,(span_grows zero_lt_one).eventually_ge_atTop 1] with X hX hx
  intro _ hw χ hi
  let : NeZero (span 1 X) := ⟨Nat.ne_of_gt hx⟩
  have hh := hX hw (fun _ => 1) (fun _ => zero_lt_one) (fun _ => h₁)
    (fun _ _ => 1) (fun _ _ => abs_one.le) (fun x => |χ x|)
    (fun x z => congrArg abs (hi x z))
  simpa only [strideTest,strides,expect_const univ_nonempty,prod_const_one,mul_one,
    weight,abs_abs,sub_mul,expect_sub_distrib] using hh


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalChange -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

/-- Compare wheels on the support of an arbitrary periodic test.
The error is proportional to the weighted mean of its absolute value. -/
theorem change [Nonempty I] (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X → ∀ a : I → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ n) →
    ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
    ∀ χ : ZMod X → ℝ, Invariant (wheel n.factorial) χ →
    |𝔼 x, (wheelRaw m X x-wheelRaw n X x) *
      (χ x * ∏ i, strideTest X d k (a i) (u i) x)| ≤ weight (wheelRaw n X) χ * ε := by
  have ht : 0 < ε/4 := by positivity
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((weighed_raw (I:=I) hd hk ht).and (relative_mean (show (0:ℝ) < 1/2 by norm_num)))
  filter_upwards [eventually_ge_atTop K] with n hn
  intro m hm
  have hy := Nat.le_of_dvd (wheel_pos (Nat.factorial_pos m)) (wheel_chain hm)
  filter_upwards [(hK n hn).1 _ hy,(hK m (hn.trans hm)).1 _ le_rfl,
    (hK n hn).2 _ hy,(hK m (hn.trans hm)).2 _ le_rfl] with X h₁ h₂ h₃ h₄
  intro _ hx a ha hc u hu χ hi
  have hw := (wheel_chain hm).trans hx
  have hi' := enlarge (wheel_chain hm) hi
  have hA := h₁ hw a ha hc u hu χ hi
  have hB := h₂ hx a ha (fun i => (hc i).trans hm) u hu χ hi'
  have hC : weight (wheelRaw m X) χ ≤ 3 * weight (wheelRaw n X) χ := by
    linarith only [(abs_le.mp (h₃ hw χ hi)).2,(abs_le.mp (h₄ hx χ hi')).1]
  simp only [sub_mul,expect_sub_distrib] at hA hB ⊢
  rw [abs_sub_comm] at hB
  refine (abs_sub_le _ _ _).trans ((add_le_add hB hA).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hC ht.le]


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- LoopProbe -/
section
namespace Linnik2.Cubes.Full.Half.Bend
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] {J : Type*} [Fintype J]
variable {X n N h k d q s i : ℕ} [NeZero N] {ε δ : ℝ}
variable {p : Setting} {F G U V : Dom n N → ℝ}

def Beam (k n N : ℕ) [NeZero N] (u : RangeX n N 1 → Dom n N → ℝ) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ n ∧
    ∃ v : RangeX n N 1 → Dom n N → ℝ, (∀ j x, |v j x| ≤ 1) ∧
      ∃ ψ, Masked n N 1 ψ ∧ u = fun j => ψ j * strideTest _ 1 k q (v j)

variable {u v : RangeX n N 1 → Dom n N → ℝ}

def striped (c : J → ℝ) (v : J → ZMod X → ℝ) := fun j => c j • v j

lemma Beam.stripe (hu : Beam k n N u) (c : RangeX n N 1 → ℝ) (hc : ∀ j, |c j| ≤ 1) :
    Beam k n N (striped c u) := by
  obtain ⟨q,hq,hn,v,hv,ψ,hψ,rfl⟩ := hu
  refine ⟨q,hq,hn,v,hv,striped c ψ,⟨fun j => cube.mpr fun x => ?_,?_⟩,?_⟩
  · simp only [striped,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc j)).trans (cube.mp (hψ.1 j) _)
  · intro j x y
    simp only [striped,Pi.smul_apply,hψ.2 j x y]
  funext j x
  simp only [striped,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]

lemma Beam.insert (hu : Beam k n N u) (hf : Stacked I 1 h k n 1 F) :
    Ready I h k n N (tapped (ray _ 1 h) F u) := by
  obtain ⟨q,hq,hn,v,hv,ψ,hψ,rfl⟩ := hu
  exact Or.inl ⟨F,hf,q,hq,hn,v,hv,ψ,hψ,rfl⟩

def shadow (I : Type*) [Fintype I] (h k n N : ℕ) [NeZero N] :=
  {f : Dom n N → ℝ | Stacked I 1 h k n 1 f}

def accurate (I : Type*) [Fintype I] (h k n N : ℕ) [NeZero N]
    (e : Dom n N → ℝ) (ε : ℝ) :=
  ∀ g, Ready I h k n N g → |pair e g| ≤ ε


end
end Linnik2.Cubes.Full.Half.Bend

end

/- LoopLedger -/
section
namespace Linnik2.Cubes.Full.Half.Bend
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] {J : Type*} [Fintype J]
variable {X n N h k d q s i : ℕ} [NeZero N] {ε δ : ℝ}
variable {p : Setting} {F G U V : Dom n N → ℝ}

variable [NeZero X]

def payment (a : J → ZMod X) (e g : ZMod X → ℝ) (u : J → ZMod X → ℝ) (j : J) :=
  𝔼 x, e x * (g (x+a j)*u j x)

lemma ledger (a : J → ZMod X) (e g : ZMod X → ℝ) (u : J → ZMod X → ℝ) (c : J → ℝ) :
    pair e (tapped a g (striped c u)) = 𝔼 j, c j * payment a e g u j := by
  simp only [pair,tapped,striped,Pi.smul_apply,smul_eq_mul,payment,mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring

lemma abs_choice {φ : J → ℝ} (hh : ∀ c : J → ℝ, (∀ j, |c j| ≤ 1) →
    |𝔼 j, c j * φ j| ≤ ε) : (𝔼 j, |φ j|) ≤ ε := by
  let c := fun j => if 0 ≤ φ j then (1:ℝ) else -1
  have he (j : J) : c j * φ j = |φ j| := by
    dsimp [c]
    split
    · rw [one_mul,abs_of_nonneg ‹_›]
    · rw [neg_one_mul,abs_of_neg (lt_of_not_ge ‹_›)]
  have ht := (abs_le.mp (hh c (fun j => by unfold c;split <;> norm_num))).2
  simpa only [he] using ht

variable {u : RangeX n N 1 → Dom n N → ℝ}
variable {m : ℕ}

theorem accurate.array (hf : accurate I h k n N F ε) (hu : Beam k n N u)
    (hg : Moor.Walk (shadow I h k n N) δ m G) :
    (𝔼 j, |payment (ray _ 1 h) F G u j|) ≤ m*δ*ε := by
  apply abs_choice
  intro c hc
  rw [←ledger]
  induction hg with
  | nil => simp [pair,tapped]
  | @add r g v t _ hv ht ih =>
    have he : pair F (tapped (ray _ 1 h) (g+t • v) (striped c u)) =
        pair F (tapped (ray _ 1 h) g (striped c u)) +
        t*pair F (tapped (ray _ 1 h) v (striped c u)) := by
      simp only [pair,tapped,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
        expect_add_distrib,mul_add,mul_expect,mul_assoc]
      simp_rw [mul_left_comm t (F _)]
    rw [he,Nat.cast_succ,add_mul,one_mul,add_mul]
    refine (abs_add_le ..).trans (add_le_add ih ?_)
    rw [abs_mul,ht]
    exact mul_le_mul_of_nonneg_left (hf _ ((hu.stripe c hc).insert hv)) (ht ▸ abs_nonneg _)


end
end Linnik2.Cubes.Full.Half.Bend

end

/- LoopBalance -/
section
namespace Linnik2.Cubes.Full.Half.Bend
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] {J : Type*} [Fintype J]
variable {X n N h k d q s i : ℕ} [NeZero N] {ε δ : ℝ}
variable {p : Setting} {F G U V : Dom n N → ℝ}
variable [NeZero X]

def reversed (t : ZMod X) (f : ZMod X → ℝ) := fun x => f (t-x)

def reverseMask (a : J → ZMod X) (t : ZMod X) (v : J → ZMod X → ℝ) :=
  fun j x => v j (t-(x+a j))

omit [Fintype J] in
lemma rotate (a : J → ZMod X) (t : ZMod X) (f g : ZMod X → ℝ) (v : J → ZMod X → ℝ)
    (j : J) :
    payment a (reversed t f) g v j =
      payment a (reversed t g) f (reverseMask a t v) j := by
  refine Fintype.expect_equiv (Equiv.subLeft (t-a j)) _ _ fun x => ?_
  simp only [reversed,reverseMask,Equiv.subLeft_apply,
    show t - (t-a j-x) = x+a j by abel,show t-a j-x+a j=t-x by abel,sub_sub_cancel]
  ring

omit [Fintype J] in
lemma payment_sub (a : J → ZMod X) (p f g : ZMod X → ℝ) (v : J → ZMod X → ℝ)
    (j : J) :
    payment a (p-f) g v j = payment a p g v j - payment a f g v j := by
  simp only [payment,Pi.sub_apply,sub_mul,expect_sub_distrib]

lemma discrepancy (a : J → ZMod X) (t : ZMod X) (p r f g : ZMod X → ℝ)
    (u : J → ZMod X → ℝ) :
    (𝔼 j, |payment a p g u j - payment a r f (reverseMask a t u) j|) ≤
    (𝔼 j, |payment a (p-reversed t f) g u j|) +
    (𝔼 j, |payment a (r-reversed t g) f (reverseMask a t u) j|) := by
  rw [←expect_add_distrib]
  refine expect_le_expect fun j _ => ?_
  rw [payment_sub,payment_sub,rotate a t f g]
  exact (abs_sub_le _ _ _).trans_eq (congrArg (_+·) (abs_sub_comm _ _))

variable {u : RangeX n N 1 → Dom n N → ℝ}
variable {m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ}

theorem balance {t : Dom n N}
    (hf : accurate I h k n N (U-reversed t F) ε₁)
    (hg : accurate I h k n N (V-reversed t G) ε₂)
    (hf' : Moor.Walk (shadow I h k n N) δ₁ m₁ F)
    (hg' : Moor.Walk (shadow I h k n N) δ₂ m₂ G)
    (hu : Beam k n N u) (hu' : Beam k n N (reverseMask (ray _ 1 h) t u)) :
    (𝔼 j, |payment (ray _ 1 h) U G u j -
      payment (ray _ 1 h) V F (reverseMask (ray _ 1 h) t u) j|) ≤
      m₂*δ₂*ε₁ + m₁*δ₁*ε₂ :=
  (discrepancy _ _ _ _ _ _ _).trans (add_le_add (hf.array hu hg') (hg.array hu' hf'))


end
end Linnik2.Cubes.Full.Half.Bend

end

/- ShoalStack -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

variable {p z χ : ZMod X → ℝ} {l q : ℕ}
variable [NeZero X]

def Tested (I : Type*) [Fintype I] (d h k n : ℕ) (p z : ZMod X → ℝ) (ε : ℝ) :=
  ∀ f, Stacked I d h k n 1 f → ∀ χ, Invariant (wheel n.factorial) χ →
    |Model.pair p (χ*f)| ≤ weight z χ * ε

omit [DecidableEq I] in
lemma test_bound (hz : ∀ x, 0 ≤ z x) (hχ : Invariant (wheel n.factorial) χ)
    (hf : Stacked I d h k n 1 f)
    (hh : ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
      ∀ ψ : ZMod X → ℝ, Invariant (wheel n.factorial) ψ →
        |𝔼 x, p x * (ψ x * ∏ i, strideTest X d k h (u i) x)| ≤ weight z ψ * ε)
    (he : 0 < ε) :
    |Model.pair p (χ*f)| ≤ weight z χ * ε := by
  obtain ⟨u,hu,ψ,hψ,hi,rfl⟩ := hf
  rw [←mul_assoc]
  exact (hh u hu _ (inv_times hχ hi)).trans
    (mul_le_mul_of_nonneg_right (expect_le_expect fun x _ =>
      mul_le_mul_of_nonneg_left (by
        rw [Pi.mul_apply,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (cube.mp hψ _)) (hz x)) he.le)

theorem stack_change [Nonempty I] (hd : 0 < d) (hk : 0 < k) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
    wheel m.factorial ∣ X →
      Tested I d h k n (wheelRaw m X - wheelRaw n X) (wheelRaw n X) ε := by
  filter_upwards [change (I:=I) hd hk he,eventually_ge_atTop h] with n hn ht
  intro m hm
  filter_upwards [hn m hm] with X hx
  intro _ hw f hf χ hχ
  exact test_bound (raw_nn _ _) hχ hf (hx hw (fun _ => h) (fun _ => hh) (fun _ => ht)) he


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalTap -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

open Bend
variable [NeZero X] [NeZero (span d X)]
variable {p z w v : ZMod X → ℝ} {u : J → ZMod X → ℝ}

def mixed (a : J → ZMod X) (t : ZMod X) (f g : ZMod X → ℝ) :=
  𝔼 j, 𝔼 x, f x * g (t-(x+a j))

omit [DecidableEq I] [NeZero X] in
lemma three (hf : Stacked I d h k n 1 f) (hg : Stacked I d h k n 1 g)
    (hv : Stacked I d h k n 1 v) :
    Stacked (Bool × Bool × I) d h k n 1 (f*(g*v)) := by
  have h₀ : Stacked I d h k n 1 (1 : ZMod X → ℝ) := by
    exact ⟨fun _ => 1,fun _ _ => abs_one.le,1,cube.mpr (fun _ => abs_one.le),
      fun _ _ => rfl,by
        funext x
        simp [weave,fullTest,probeList,expect_const univ_nonempty]⟩
  simpa only [one_mul,mul_one] using (hf.times h₀).times (hg.times hv)

omit [DecidableEq I] in
lemma Tested.drift (ht : Tested (Bool × Bool × I) d h k n p z ε)
    (hf : Stacked I d h k n 1 f) (hg : Stacked I d h k n 1 g)
    (hu : ∀ j, Stacked I d h k n 1 (u j))
    (hw : Invariant (wheel n.factorial) w) (hw' : ∀ x, 0 ≤ w x)
    (a : J → ZMod X) (t : ZMod X) :
    (𝔼 j, |payment a (p*f) (reversed t w*g) u j|) ≤ mixed a t z w * ε := by
  rw [mixed,expect_mul]
  refine expect_le_expect fun j _ => ?_
  let χ := fun x => w (t-(x+a j))
  have hi : Invariant (wheel n.factorial) χ := by
    intro x y
    dsimp [χ]
    rw [show t-(x+(wheel n.factorial:ZMod X)*y+a j) =
        t-(x+a j)+(wheel n.factorial:ZMod X)*(-y) by ring,hw _ _]
  have hh := ht _ (three hf (hg.move (a j)) (hu j)) _ hi
  have he (x : ZMod X) : |χ x| = χ x := abs_of_nonneg (hw' _)
  simp only [weight,he,Model.pair,Pi.mul_apply,moveBy,χ] at hh
  refine le_trans (le_of_eq (congrArg abs ?_)) hh
  exact expect_congr rfl fun x _ => by simp only [Pi.mul_apply,reversed];ring


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalMove -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

open Bend
variable {l q : ℕ} {A D : ℝ}

lemma from_stacked (hf : Stacked (Fin l) d h k n 1 f) :
    Built n d h k l f 1 := by
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  exact Built.atom hχ hi (u:=u) (fun i => cube.mpr (hu i))

lemma translate (hf : Built q d h k l f A) (hq : q ≤ n) (a : ZMod X) :
    Built n d h k l (moveBy a f) A := by
  induction hf with
  | atom hc hi hu =>
    have hh : Stacked (Fin l) d h k q 1 _ :=
      ⟨_,fun i => cube.mp (hu i),_,hc,hi,rfl⟩
    exact from_stacked ((hh.move a).widen hq)
  | plus _ _ i j => exact Built.plus i j
  | scale s _ i => exact Built.scale s i

variable [NeZero X]
lemma bilinear (hf : Built q d h k l f A) (hg : Built q d h k l g D)
    (hq : q ≤ n) (a : ZMod X) (w : ZMod X → ℝ)
    (ht : ∀ F G, Stacked (Fin l) d h k n 1 F → Stacked (Fin l) d h k n 1 G →
      |Model.pair w (F*G)| ≤ ε) :
    |Model.pair w (f*moveBy a g)| ≤ A*(D*ε) := by
  rw [mul_comm f,←Moor.braid]
  have hf' : Built n d h k l f A := by
    simpa only [show moveBy 0 f = f from funext fun x => by simp [moveBy] ] using translate hf hq 0
  apply hf'.pair_bound
  intro F hF
  rw [Moor.braid,mul_comm (moveBy a g),←Moor.braid]
  apply (translate hg hq a).pair_bound
  intro G hG
  rw [Moor.braid]
  exact ht _ _ hF hG


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalTrade -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

open Bend
variable {l q : ℕ} {A D : ℝ}
variable [NeZero X] [NeZero (span d X)]
variable {p z w v : ZMod X → ℝ} {u : J → ZMod X → ℝ}

lemma Tested.trade (ht : Tested (Bool × Bool × Fin l) d h k n p z ε)
    (hf : Built q d h k l f A) (hg : Built q d h k l g D) (hq : q ≤ n)
    (hu : ∀ j, Stacked (Fin l) d h k n 1 (u j))
    (hw : Invariant (wheel n.factorial) w) (hw' : ∀ x, 0 ≤ w x)
    (a : J → ZMod X) (t : ZMod X) :
    (𝔼 j, |payment a (p*f) (reversed t w*g) u j|) ≤ A*(D*(mixed a t z w * ε)) := by
  rw [mixed,expect_mul,mul_expect,mul_expect]
  refine expect_le_expect fun j _ => ?_
  let χ := fun x => w (t-(x+a j))
  have hi : Invariant (wheel n.factorial) χ := by
    intro x y
    dsimp [χ]
    rw [show t-(x+(wheel n.factorial:ZMod X)*y+a j) =
        t-(x+a j)+(wheel n.factorial:ZMod X)*(-y) by ring,hw _ _]
  have he (x : ZMod X) : |χ x| = χ x := abs_of_nonneg (hw' _)
  have ha : payment a (p*f) (reversed t w*g) u j =
      Model.pair (p*(χ*u j)) (f * moveBy (a j) g) :=
    expect_congr rfl fun x _ => by simp only [Pi.mul_apply,reversed,moveBy,χ]; ring
  rw [ha]
  apply bilinear hf hg hq
  intro F G hF hG
  have hh := ht _ (three hF hG (hu j)) _ hi
  simp only [weight,he] at hh
  refine le_trans (le_of_eq (congrArg abs ?_)) hh
  exact expect_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalRows -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

open Bend
variable {p z w v : ZMod X → ℝ} {u χ : J → ZMod X → ℝ}
variable {a : J → ZMod X} {t : ZMod X}

def rows (a : J → ZMod X) (t : ZMod X) (w : ZMod X → ℝ)
    (χ : J → ZMod X → ℝ) (R : ℝ) :=
  ∀ x, (𝔼 j, w (t-(x+a j))*χ j x) ≤ R

def Split (a : J → ZMod X) (t : ZMod X) (w : ZMod X → ℝ)
    (χ : J → ZMod X → ℝ) (R : ℝ) :=
  rows a t w χ R ∧ rows a t w (reverseMask a t χ) R

lemma Split.back (hs : Split a t w χ R) : Split a t w (reverseMask a t χ) R := by
  refine ⟨hs.2,?_⟩
  have he : reverseMask a t (reverseMask a t χ) = χ := by
    funext j x
    simp only [reverseMask,show t-(t-(x+a j)+a j) = x by abel]
  rw [he]
  exact hs.1

lemma rows.sq (hs : rows a t w χ R) (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ R)
    (hu : ∀ j x, |u j x| ≤ χ j x) (g : ZMod X → ℝ) (x : ZMod X) :
    tapped a (reversed t w * g) u x ^ 2 ≤ R *
      (𝔼 j, w (t-(x+a j))*χ j x*g (x+a j)^2) := by
  let r := fun j => w (t-(x+a j))*u j x
  have he : tapped a (reversed t w * g) u x = Model.pair r (fun j => g (x+a j)) :=
    expect_congr rfl fun j _ => by simp only [r,Pi.mul_apply,reversed];ring
  have hb (j : J) : |r j| ≤ w (t-(x+a j))*χ j x := by
    dsimp only [r]
    rw [abs_mul,abs_of_nonneg (hw _)]
    exact mul_le_mul_of_nonneg_left (hu j x) (hw _)
  rw [he]
  refine (weighted _ _).trans (mul_le_mul ((expect_le_expect fun j _ => hb j).trans (hs x))
    (expect_le_expect ?_) (expect_nonneg fun _ _ => by positivity) hr)
  exact fun j _ => mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalOutput -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

open Bend
variable {p z w v : ZMod X → ℝ} {u χ : J → ZMod X → ℝ}
variable {a : J → ZMod X} {t : ZMod X}
variable [NeZero X]

lemma payment_pair (f g : ZMod X → ℝ) (u : J → ZMod X → ℝ) (a : J → ZMod X) :
    (𝔼 j, payment a f g u j) = Model.pair f (tapped a g u) := by
  simp only [payment,Model.pair,tapped,mul_expect]
  rw [expect_comm]

lemma rows.cap (hs : rows a t w χ R) (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ R)
    (hu : ∀ j x, |u j x| ≤ χ j x) (hp : ∀ x, 0 ≤ p x) (g : ZMod X → ℝ) :
    wsize p (tapped a (reversed t w * g) u) ≤
      R * (𝔼 j, payment a p (reversed t w * g^2) χ j) := by
  rw [payment_pair,wsize,Model.pair,mul_expect]
  refine expect_le_expect fun x _ =>
    (mul_le_mul_of_nonneg_left (hs.sq hw hr hu g x) (hp x)).trans_eq ?_
  rw [mul_left_comm]
  refine congrArg (R * ·) (congrArg (p x * ·) (expect_congr rfl fun j _ => ?_))
  simp only [Pi.mul_apply,Pi.pow_apply,reversed]
  ring

omit [NeZero X] in
lemma reverse_twice (t : ZMod X) (g : ZMod X → ℝ) : reversed t (reversed t g) = g := by
  funext x
  exact congrArg g (sub_sub_cancel _ _)

lemma Split.return_cap (hs : Split a t w χ R) (hw : ∀ x, 0 ≤ w x) (g : ZMod X → ℝ) :
    (𝔼 j, payment a w (reversed t w * g^2) χ j) ≤ wsize w (reversed t g)*R := by
  have he (j : J) : payment a w (reversed t w * g^2) χ j =
      payment a (w*(reversed t g)^2) (reversed t w) (reverseMask a t χ) j := by
    have hk : reversed t (reversed t w * g^2) = w*(reversed t g)^2 := by
      funext x
      simp only [reversed,Pi.mul_apply,Pi.pow_apply,sub_sub_cancel]
    have hr := rotate a t (reversed t w) (reversed t w * g^2) χ j
    rw [reverse_twice,hk] at hr
    exact hr
  simp_rw [he]
  rw [payment_pair,Model.pair,wsize,expect_mul]
  refine expect_le_expect fun x _ => ?_
  simp only [Pi.mul_apply,Pi.pow_apply]
  exact mul_le_mul_of_nonneg_left (hs.2 x) (mul_nonneg (hw _) (sq_nonneg _))


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalBill -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

open Bend
variable {p z w v : ZMod X → ℝ} {u χ : J → ZMod X → ℝ}
variable {a : J → ZMod X} {t : ZMod X}
variable [NeZero X]
variable {l q : ℕ} {A D : ℝ}

lemma Tested.bill (ht : Tested (Bool × Fin l) d h k n p w ε)
    (hi : Invariant (wheel n.factorial) v) :
    Bill n d h k l (p*v) (weight w v * ε) := by
  intro ψ hψ hψ' b hb
  rw [Moor.braid]
  exact ht _ ⟨b,fun i => cube.mp (hb i),_,hψ,hψ',rfl⟩ _ hi

omit [NeZero X] [Fintype J] in
lemma masked (hw : Invariant (wheel n.factorial) w)
    (hi : ∀ j, Invariant (wheel n.factorial) (χ j)) (a : J → ZMod X)
    (t : ZMod X) (j : J) :
    Invariant (wheel n.factorial) (fun x => w (t-(x+a j))*χ j x) := by
  intro x y
  dsimp only
  rw [hi j x y,show t-(x+(wheel n.factorial:ZMod X)*y+a j) =
      t-(x+a j)+(wheel n.factorial:ZMod X)*(-y) by ring,hw _ _]

omit [Fintype J] in
lemma Tested.shifted (ht : Tested (Bool × Fin l) d h k n p w ε)
    (hg : Built q d h k l g A) (hq : q ≤ n)
    (hw : Invariant (wheel n.factorial) w) (hw' : ∀ x, 0 ≤ w x)
    (hi : ∀ j, Invariant (wheel n.factorial) (χ j)) (hc : ∀ j x, 0 ≤ χ j x)
    (a : J → ZMod X) (t : ZMod X) (j : J) :
    |payment a p (reversed t w * g^2) χ j| ≤ A^2 *
      ((𝔼 x, w x * (w (t-(x+a j))*χ j x)) * ε) := by
  have hs := translate hg hq (a j)
  have he := (ht.bill (masked hw hi a t j)).bilinear hs hs
  simp only [weight,abs_of_nonneg (mul_nonneg (hw' _) (hc _ _))] at he
  rw [sq A]
  refine le_trans (le_of_eq (congrArg abs ?_)) he
  exact expect_congr rfl fun x _ => by simp only [Pi.mul_apply,reversed,moveBy,Pi.pow_apply]; ring


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ShoalLoad -/
section
namespace Linnik2.Cubes.Full.Half.Shoal
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}

open Bend
variable {p z w v : ZMod X → ℝ} {u χ : J → ZMod X → ℝ}
variable {a : J → ZMod X} {t : ZMod X}
variable [NeZero X]
variable {l q : ℕ} {A D : ℝ}

lemma rows.budget (hs : rows a t w χ R) (hw : ∀ x, 0 ≤ w x) (hm : (𝔼 x, w x) = 1) :
    (𝔼 j, 𝔼 x, w x * (w (t-(x+a j))*χ j x)) ≤ R := by
  rw [expect_comm]
  refine le_trans (b:=(𝔼 x, w x * R)) (expect_le_expect ?_) ?_
  · intro x _
    rw [←mul_expect]
    exact mul_le_mul_of_nonneg_left (hs x) (hw x)
  rw [←expect_mul,hm,one_mul]

lemma Tested.load (ht : Tested (Bool × Fin l) d h k n (p-w) w ε)
    (hg : Built q d h k l g A) (hq : q ≤ n)
    (hw : Invariant (wheel n.factorial) w) (hw' : ∀ x, 0 ≤ w x)
    (hm : (𝔼 x, w x) = 1)
    (hi : ∀ j, Invariant (wheel n.factorial) (χ j)) (hc : ∀ j x, 0 ≤ χ j x)
    (he : 0 ≤ ε) (hs : Split a t w χ R) :
    (𝔼 j, payment a p (reversed t w * g^2) χ j) ≤
      A^2*(R*ε) + wsize w (reversed t g)*R := by
  have hj : (𝔼 j, payment a (p-w) (reversed t w * g^2) χ j) ≤ A^2*(R*ε) := by
    have ha := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hs.1.budget hw' hm) he) (sq_nonneg A)
    rw [expect_mul,mul_expect] at ha
    exact le_trans (expect_le_expect fun j _ =>
      (abs_le.mp (ht.shifted hg hq hw hw' hi hc a t j)).2) ha
  simp only [payment_sub,expect_sub_distrib] at hj
  exact (sub_le_iff_le_add.mp hj).trans (add_le_add le_rfl (hs.return_cap hw' g))

theorem Tested.output (ht : Tested (Bool × Fin l) d h k n (p-w) w ε)
    (hg : Built q d h k l g A) (hq : q ≤ n)
    (hw : Invariant (wheel n.factorial) w) (hw' : ∀ x, 0 ≤ w x)
    (hm : (𝔼 x, w x) = 1)
    (hi : ∀ j, Invariant (wheel n.factorial) (χ j)) (hu : ∀ j x, |u j x| ≤ χ j x)
    (he : 0 ≤ ε) (hs : Split a t w χ R) (hr : 0 ≤ R) (hp : ∀ x, 0 ≤ p x) :
    wsize p (tapped a (reversed t w*g) u) ≤
      R*(A^2*(R*ε) + wsize w (reversed t g)*R) :=
  (hs.1.cap hw' hr hu hp g).trans (mul_le_mul_of_nonneg_left (ht.load hg hq hw hw' hm hi
    (fun _ _ => (abs_nonneg _).trans (hu _ _)) he hs) hr)


end
end Linnik2.Cubes.Full.Half.Shoal

end

/- ReefShape -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

def Thin (d h k n : ℕ) (f : ZMod X → ℝ) :=
  ∃ v ∈ Cube (ZMod X) 1, ∃ ψ ∈ Cube (ZMod X) 1,
    Invariant (wheel n.factorial) ψ ∧ f = ψ * strideTest X d k h v

def EvenTest (d h k n : ℕ) (f : ZMod X → ℝ) :=
  Thin d h k n f ∧ ∀ t, Thin d h k n (reversed t f)

def Panel (n d h k l : ℕ) (f : ZMod X → ℝ) (A : ℝ) :=
  Built n d h k l f A ∧ ∀ t, Built n d h k l (reversed t f) A

lemma free (n d h k l : ℕ) (hA : 0 ≤ A) : Built n d h k l (0 : ZMod X → ℝ) A := by
  have h : Built n d h k l (0 : ZMod X → ℝ) 1 := by
    simpa only [zero_mul] using Built.atom (n:=n) (d:=d) (h:=h) (k:=k) (j:=l)
      (u:=fun _ => 0) (χ:=0) (cube.mpr fun _ => by simp) (fun _ _ => rfl)
        (fun _ => cube.mpr fun _ => by simp)
  simpa only [smul_zero,abs_of_nonneg hA,mul_one] using Built.scale A h

lemma raise (hf : Built n d h k l f A) (he : A ≤ D) : Built n d h k l f D := by
  simpa only [add_zero,add_sub_cancel] using hf.plus
    (free n d h k l (sub_nonneg.mpr he))

lemma Panel.raise_cost (hf : Panel n d h k l f A) (he : A ≤ D) :
    Panel n d h k l f D :=
  ⟨raise hf.1 he,fun t => raise (hf.2 t) he⟩

lemma Panel.zero (n d h k l : ℕ) (hA : 0 ≤ A) :
    Panel n d h k l (0 : ZMod X → ℝ) A :=
  ⟨free n d h k l hA,fun _ => free n d h k l hA⟩

lemma Panel.add (hf : Panel n d h k l f A) (hg : Panel n d h k l g D) :
    Panel n d h k l (f+g) (A+D) :=
  ⟨hf.1.plus hg.1,fun t => (hf.2 t).plus (hg.2 t)⟩

lemma Panel.smul (hf : Panel n d h k l f A) (s : ℝ) :
    Panel n d h k l (s • f) (|s| * A) :=
  ⟨Built.scale s hf.1,fun t => Built.scale s (hf.2 t)⟩


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefAverage -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {v : J → ZMod X → ℝ}

lemma Panel.avg [Nonempty J] (hv : ∀ j, Panel n d h k l (v j) A) :
    Panel n d h k l (fun x => 𝔼 j, v j x) A := by
  classical
  have hs (S : Finset J) : Panel n d h k l (fun x => ∑ j ∈ S, v j x) (S.card*A) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]
      exact Panel.zero _ _ _ _ _ le_rfl
    | @insert a S ha ih =>
      simp only [sum_insert ha,card_insert_of_notMem ha,Nat.cast_succ,add_mul,one_mul]
      rw [add_comm (_*A)]
      exact (hv a).add ih
  have ht := (hs univ).smul ((Fintype.card J:ℝ)⁻¹)
  have h : (0:ℝ) < Fintype.card J := by positivity
  rw [card_univ,abs_of_pos (inv_pos.mpr h),inv_mul_cancel_left₀ h.ne'] at ht
  have he : (fun x => 𝔼 j, v j x) =
      (Fintype.card J:ℝ)⁻¹ • fun x => ∑ j, v j x := by
    funext x
    rw [expect_eq_sum_div_card,card_univ,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rwa [he]

lemma Panel.move (hf : Panel q d h k l f A) (hn : q ≤ n) (a : ZMod X) :
    Panel n d h k l (moveBy a f) A := by
  refine ⟨Shoal.translate hf.1 hn a,fun t => ?_⟩
  have he : reversed t (moveBy a f) = moveBy (-a) (reversed t f) := by
    funext x
    simp only [reversed,moveBy]
    congr 1
    abel
  rw [he]
  exact Shoal.translate (hf.2 t) hn _

lemma Panel.reflect (hf : Panel q d h k l f A) (hn : q ≤ n) (t : ZMod X) :
    Panel n d h k l (reversed t f) A := by
  have hw : Built n d h k l (reversed t f) A := by
    simpa only [show moveBy 0 (reversed t f) = reversed t f from
      funext fun x => by simp [moveBy] ] using Shoal.translate (hf.2 t) hn 0
  refine ⟨hw,fun y => ?_⟩
  have he : reversed y (reversed t f) = moveBy (t-y) f := by
    funext x
    simp only [reversed,moveBy]
    congr 1
    abel
  rw [he]
  exact Shoal.translate hf.1 hn _


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefThin -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

lemma mul_cube (hf : f ∈ Cube (ZMod X) 1) (hg : g ∈ Cube (ZMod X) 1) :
    f*g ∈ Cube (ZMod X) 1 := by simpa only [one_mul] using cube_mult hf hg

lemma Thin.crop (hf : Thin d h k n f) (hw : w ∈ Cube (ZMod X) 1)
    (hi : Invariant (wheel n.factorial) w) : Thin d h k n (w*f) := by
  obtain ⟨u,hu,ψ,hψ,hψ',rfl⟩ := hf
  exact ⟨u,hu,_,mul_cube hw hψ,inv_times hi hψ',(mul_assoc ..).symm⟩

lemma inv_reversed (hi : Invariant T w) (t : ZMod X) :
    Invariant T (reversed t w) := by
  intro x y
  simp only [reversed,show t-(x+(T:ZMod X)*y)=t-x+(T:ZMod X)*(-y) by ring]
  exact hi _ _

lemma EvenTest.crop (hf : EvenTest d h k n f) (hw : w ∈ Cube (ZMod X) 1)
    (hi : Invariant (wheel n.factorial) w) : EvenTest d h k n (w*f) :=
  ⟨hf.1.crop hw hi,fun t => (hf.2 t).crop (cube.mpr fun _ => cube.mp hw _) (inv_reversed hi t)⟩

lemma Thin.attach (hf : Thin d h k n f) (hg : Built n d h k l g A) :
    Built n d h k (l+1) (f*g) A := by
  induction hg with
  | @atom ψ u hp hi hu =>
    obtain ⟨a,ha,χ,hχ,hχ',rfl⟩ := hf
    rw [mul_mul_mul_comm,←tower_cons]
    refine Built.atom (mul_cube hχ hp) (inv_times hχ' hi) ?_
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using ha
    | succ i => simpa only [Fin.cons_succ] using hu i
  | plus _ _ ih i =>
    rw [mul_add]
    exact ih.plus i
  | scale s _ ih =>
    rw [mul_smul_comm]
    exact Built.scale s ih

lemma EvenTest.attach (hf : EvenTest d h k n f) (hg : Panel n d h k l g A) :
    Panel n d h k (l+1) (f*g) A :=
  ⟨hf.1.attach hg.1,fun t => (hf.2 t).attach (hg.2 t)⟩


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefWide -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable [NeZero (span d X)]

lemma thin_one (n k h : ℕ) : Thin d h k n (1 : ZMod X → ℝ) := by
  refine ⟨1,cube.mpr fun _ => abs_one.le,1,cube.mpr fun _ => abs_one.le,fun _ _ => rfl,?_⟩
  funext x
  simp [strideTest,strides,expect_const univ_nonempty]

lemma even_one (n k h : ℕ) : EvenTest d h k n (1 : ZMod X → ℝ) :=
  ⟨thin_one _ _ _,fun _ => thin_one _ _ _⟩

lemma panel_one (n k h l : ℕ) : Panel n d h k l (1 : ZMod X → ℝ) 1 := by
  have h₀ : Built n d h k l (1 : ZMod X → ℝ) 1 := by
    have hm := Built.atom (X:=X) (n:=n) (d:=d) (h:=h) (k:=k) (j:=l)
      (u:=fun _ => 1) (χ:=1) (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
        (fun _ => cube.mpr fun _ => abs_one.le)
    rw [one_mul,tower_one (X:=X) (d:=d) k h l] at hm
    exact hm
  exact ⟨h₀,fun _ => h₀⟩

lemma EvenTest.shape (hf : EvenTest d h k n f) (hl : 0 < l) :
    Panel n d h k l f 1 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  simpa only [mul_one] using hf.attach (panel_one n k h l)

lemma Panel.step (hf : Panel n d h k l f A) :
    Panel n d h k (l+1) f A := by
  simpa only [one_mul] using (even_one _ _ _).attach hf

lemma Panel.widen (hf : Panel q d h k l f A) (hq : q ≤ n) (hl : l ≤ m) :
    Panel n d h k m f A := by
  induction m,hl using Nat.le_induction with
  | base =>
    simpa only [show moveBy 0 f = f from funext fun x => by simp [moveBy] ] using hf.move hq 0
  | succ m _ ih => exact ih.step

lemma Thin.stack (hf : Thin d h k n f) (hl : 0 < l) :
    Stacked (Fin l) d h k n 1 f := by
  let : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  obtain ⟨u,hu,χ,hχ,hi,rfl⟩ := hf
  exact stacked_stride zero_lt_one _ hu hχ hi


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefTerm -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

lemma overlay (hf : Built n d h k l f A) (hw : w ∈ Cube (ZMod X) 1)
    (hi : Invariant (wheel n.factorial) w) : Built n d h k l (w*f) A := by
  induction hf with
  | atom hχ hχ' hu =>
    rw [←mul_assoc]
    exact Built.atom (mul_cube hw hχ) (inv_times hi hχ') hu
  | plus _ _ i j =>
    rw [mul_add]
    exact i.plus j
  | scale s _ i =>
    rw [mul_smul_comm]
    exact Built.scale s i

lemma Panel.cover (hf : Panel n d h k l f A) (hw : w ∈ Cube (ZMod X) D)
    (hi : Invariant (wheel n.factorial) w) (hd : 0 < D) :
    Panel n d h k l (w*f) (D*A) := by
  have hs : D⁻¹ • w ∈ Cube (ZMod X) 1 := by
    refine cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hd)]
    exact (inv_mul_le_iff₀ hd).mpr (by rw [mul_one];exact cube.mp hw x)
  have ht : Invariant (wheel n.factorial) (D⁻¹ • w) :=
    fun x y => congrArg (D⁻¹ * ·) (hi x y)
  have hh : Panel n d h k l ((D⁻¹ • w)*f) A :=
    ⟨overlay hf.1 hs ht,fun t => overlay (hf.2 t)
      (cube.mpr fun _ => cube.mp hs _) (inv_reversed ht t)⟩
  have he := hh.smul D
  rwa [←smul_mul_assoc,smul_inv_smul₀ hd.ne',abs_of_pos hd] at he

def send (a : J → ZMod X) (t : ZMod X) (w f : ZMod X → ℝ) (u : J → ZMod X → ℝ) :=
  tapped a (reversed t (w*f)) u

theorem Panel.send_test [Nonempty J] (hf : Panel q d h k l f A)
    (hw : w ∈ Cube (ZMod X) D)
    (hi : Invariant (wheel n.factorial) w) (hd : 0 < D) (hq : q ≤ n)
    (a : J → ZMod X) (t : ZMod X)
    {u : J → ZMod X → ℝ} (hu : ∀ j, EvenTest d h k n (u j)) :
    Panel n d h k (l+1) (send a t w f u) (D*A) := by
  have he : reversed t (w*f) = reversed t w * reversed t f := rfl
  have hz : reversed t w ∈ Cube (ZMod X) D := cube.mpr fun _ => cube.mp hw _
  have hv := (hf.reflect hq t).cover hz (inv_reversed hi t) hd
  unfold send tapped
  refine Panel.avg (v:=fun j x => reversed t (w*f) (x+a j)*u j x) ?_
  intro j
  change Panel n d h k (l+1) (moveBy (a j) (reversed t (w*f)) * u j) (D*A)
  rw [he,mul_comm]
  exact (hu j).attach (hv.move le_rfl (a j))


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefQuilt -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {U V F G Z : Dom n N → ℝ}
variable {u : RangeX n N 1 → Dom n N → ℝ}

lemma accept (hn : q ≤ n) (hh : 0 < h) (hn' : h ≤ n) (hu : ∀ j, Thin 1 h k q (u j)) :
    Beam k n N u := by
  unfold Thin at hu
  choose v hv ψ hψ hp he using hu
  exact ⟨h,hh,hn',v,fun j => cube.mp (hv j),ψ,⟨hψ,fun j => enlarge (wheel_chain hn) (hp j)⟩,
    funext he⟩

lemma cash (hZ : accurate (Fin m) h k n N Z ε)
    (hf : Built n 1 h k m F A) (hu : Beam k n N u) :
    |pair Z (tapped (ray _ 1 h) F u)| ≤ A*ε := by
  induction hf with
  | atom hc hi hv =>
    rw [one_mul]
    exact hZ _ (hu.insert ⟨_,fun i => cube.mp (hv i),_,hc,hi,rfl⟩)
  | plus _ _ i j =>
    simp only [pair,tapped,Pi.add_apply,add_mul,expect_add_distrib,mul_add] at *
    exact (abs_add_le ..).trans (add_le_add i j)
  | scale s _ i =>
    have he (a : RangeX n N 1 → Dom n N) (f : Dom n N → ℝ) :
        tapped a (s • f) u = s • tapped a f u := by
      funext x
      simp only [tapped,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_expect]
    rw [he,pair_right,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left i (abs_nonneg _)

lemma send_small [NeZero (span 1 (wheel n.factorial*N))]
    (hZ : accurate (Fin m) h k n N Z ε)
    (hf : Panel q 1 h k l F A) (hw : U ∈ Cube (Dom n N) D)
    (hi : Invariant (wheel q.factorial) U) (hD : 0 < D)
    (hq : q ≤ n) (hl : l ≤ m) (hh : 0 < h) (hn' : h ≤ n)
    (hu : ∀ j, Thin 1 h k q (u j)) (t : Dom n N) :
    |pair Z (send (ray _ 1 h) t U F u)| ≤ D*A*ε :=
  cash hZ ((((hf.cover hw hi hD).reflect hq t).widen le_rfl hl).1) (accept hq hh hn' hu)


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefCut -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {a : J → ZMod X} {t : ZMod X} {u v c : J → ZMod X → ℝ}
variable {p z : ZMod X → ℝ}

def Gate (n : ℕ) (a : J → ZMod X) (t : ZMod X) (R : ℝ)
    (c : J → ZMod X → ℝ) :=
  (∀ j x, 0 ≤ c j x) ∧ (∀ j x, c j x ≤ 1) ∧ (∀ j, Invariant (wheel n.factorial) (c j)) ∧
  Split a t (wheelRaw n X) c R

lemma Thin.back (hf : Thin d h k n f) (a : ZMod X) : Thin d h k n (moveBy a f) := by
  obtain ⟨v,hv,ψ,hψ,hi,rfl⟩ := hf
  refine ⟨moveBy a v,cube.mpr (fun _ => cube.mp hv _),
    moveBy a ψ,cube.mpr (fun _ => cube.mp hψ _),?_,?_⟩
  · intro x y
    dsimp [moveBy]
    rw [add_right_comm]
    exact hi _ _
  funext x
  simp only [moveBy,Pi.mul_apply,strideTest,strides,add_right_comm x a]

lemma EvenTest.flip (hf : EvenTest d h k n f) (t : ZMod X) :
    EvenTest d h k n (reversed t f) := by
  refine ⟨hf.2 t,fun y => ?_⟩
  have he : reversed y (reversed t f) = moveBy (t-y) f := by
    funext x
    simp only [reversed,moveBy]
    congr 1
    abel
  rw [he]
  exact hf.1.back _

lemma Gate.reverse (hc : Gate n a t R c) : Gate n a t R (reverseMask a t c) := by
  refine ⟨fun _ _ => hc.1 _ _,fun _ _ => hc.2.1 _ _,fun j => ?_,hc.2.2.2.back⟩
  have he : reverseMask a t c j = reversed (t-a j) (c j) := by
    funext x
    dsimp only [reverseMask,reversed]
    congr 1
    abel
  rw [he]
  exact inv_reversed (hc.2.2.1 j) _

lemma Gate.crop (hc : Gate n a t R c) (hu : ∀ j, EvenTest d h k n (u j)) :
    ∀ j, EvenTest d h k n ((c*u) j) := fun j => (hu j).crop
      (cube.mpr fun x => by rw [abs_of_nonneg (hc.1 j x)]; exact hc.2.1 j x)
      (hc.2.2.1 j)

omit [Fintype J] in
lemma reverse_row (hu : ∀ j, EvenTest d h k n (u j)) (a : J → ZMod X) (t : ZMod X) :
    ∀ j, EvenTest d h k n (reverseMask a t u j) := by
  intro j
  have he : reverseMask a t u j = reversed (t-a j) (u j) := by
    funext x
    dsimp only [reverseMask,reversed]
    congr 1
    abel
  rw [he]
  exact (hu j).flip _


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefTrade -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {a : J → ZMod X} {t : ZMod X} {u v c : J → ZMod X → ℝ}
variable {p z : ZMod X → ℝ}

variable [NeZero X] [NeZero (span d X)]

omit [Fintype J] in
lemma charge (ht : Shoal.Tested (Bool × Bool × Fin l) d h k n p (wheelRaw n X) ε)
    (hf : Panel q d h k l f A) (hq : q ≤ n) (hw : wheel n.factorial ∣ X)
    (hi : ∀ j, Invariant (wheel n.factorial) (c j)) (hc : ∀ j x, 0 ≤ c j x)
    (hu : ∀ j, EvenTest d h k n (u j)) (hl : 0 < l)
    (a : J → ZMod X) (t : ZMod X) (j : J) :
    |payment a (p*f) (reversed t (wheelRaw n X*f)) (c*u) j| ≤ A*(A*
      ((𝔼 x, wheelRaw n X x * (wheelRaw n X (t-(x+a j))*c j x)) * ε)) := by
  let ψ := fun x => wheelRaw n X (t-(x+a j))*c j x
  have hi' : Invariant (wheel n.factorial) ψ := masked (raw_inv hw) hi a t j
  have he (x : ZMod X) : |ψ x| = ψ x :=
    abs_of_nonneg (mul_nonneg (raw_nn _ _ _) (hc _ _))
  have ha : payment a (p*f) (reversed t (wheelRaw n X*f)) (c*u) j =
      pair (p*(ψ*u j)) (f * moveBy (a j) (reversed t f)) :=
    expect_congr rfl fun x _ => by simp only [Pi.mul_apply,reversed,moveBy,ψ]; ring
  rw [ha]
  apply bilinear hf.1 (hf.2 t) hq
  intro F G hF hG
  have hh := ht _ (three hF hG ((hu j).1.stack hl)) _ hi'
  simp only [Shoal.weight,he] at hh
  refine le_trans (le_of_eq (congrArg abs ?_)) hh
  exact expect_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring

theorem Gate.trade (hc : Gate n a t R c)
    (ht : Shoal.Tested (Bool × Bool × Fin l) d h k n p (wheelRaw n X) ε)
    (hf : Panel q d h k l f A) (hq : q ≤ n) (hw : wheel n.factorial ∣ X)
    (hu : ∀ j, EvenTest d h k n (u j)) (hl : 0 < l) (he : 0 ≤ ε) :
    |pair (p*f) (send a t (wheelRaw n X) f (c*u))| ≤ A^2*(R*ε) := by
  have hb := hc.2.2.2.1.budget (raw_nn n X) (raw_mean hw)
  have ha := hf.1.nn
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb he) ha) ha
  rw [expect_mul,mul_expect,mul_expect] at hh
  rw [send,←payment_pair,sq,mul_assoc]
  exact (abs_expect_le _ _).trans ((expect_le_expect fun j _ =>
    charge ht hf hq hw hc.2.2.1 hc.1 hu hl a t j).trans hh)


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefCheck -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {a : J → ZMod X} {t : ZMod X} {u v c : J → ZMod X → ℝ}
variable {p z : ZMod X → ℝ}

variable [NeZero X]

structure Check (n d h k l : ℕ) (p : ZMod X → ℝ) (δ : ℝ) : Prop where
  dvd : wheel n.factorial ∣ X
  paid : Shoal.Tested (Bool × Fin l) d h k n (p-wheelRaw n X) (wheelRaw n X) δ
  deal : Shoal.Tested (Bool × Bool × Fin l) d h k n (p-wheelRaw n X) (wheelRaw n X) δ

lemma Check.bill (hc : Check n d h k l p δ) :
    Bill n d h k l (p-wheelRaw n X) δ := by
  have he := hc.paid.bill (show Invariant (wheel n.factorial) (1 : ZMod X → ℝ) from
    fun _ _ => rfl)
  simpa only [mul_one,Shoal.weight,Pi.one_apply,abs_one,raw_mean hc.dvd,one_mul] using he

variable [NeZero (span d X)]

lemma Check.wsize (hc : Check n d h k l p δ) (hf : Panel q d h k l f A) (hq : q ≤ n) :
    |Model.wsize p f - Model.wsize (wheelRaw n X) f| ≤ A^2*δ := by
  have hs := (hf.widen hq le_rfl).1
  have he := hc.bill.bilinear hs hs
  simpa only [pair,Model.wsize,Pi.sub_apply,Pi.mul_apply,sq,sub_mul,expect_sub_distrib] using he

lemma Check.thin (hc : Check n d h k l p δ) (hf : Panel q d h k l f A) (hq : q ≤ n)
    (hl : 0 < l) (hg : EvenTest d h k n g) :
    |pair ((p-wheelRaw n X)*f) g| ≤ A*δ := by
  have he := hc.bill.bilinear (hf.widen hq le_rfl).1 (hg.shape hl).1
  rw [Moor.braid]
  simpa only [mul_one] using he

omit [NeZero X] in
lemma Gate.cap (hc : Gate n a t R c) (hu : ∀ j, EvenTest d h k n (u j)) :
    ∀ j x, |(c*u) j x| ≤ c j x := by
  intro j x
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul,abs_of_nonneg (hc.1 j x)]
  exact mul_le_of_le_one_right (hc.1 j x)
    (cube.mp ((hu j).1.stack (show 0 < 1 by decide)).bound x)


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefGuard -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {a : J → ZMod X} {t : ZMod X} {u v c : J → ZMod X → ℝ}
variable {p z : ZMod X → ℝ}

variable [NeZero X] [NeZero (span d X)]

lemma Check.cost (ht : Check n d h k l p δ) (hf : Panel q d h k l f A) (hq : q ≤ n)
    (hw : Model.wsize p f ≤ L) (hp : ∀ x, 0 ≤ p x) (hd : 0 ≤ δ) (he : A^2*δ ≤ 1)
    (hr : 0 ≤ R) (hc : Gate n a t R c) (hu : ∀ j, EvenTest d h k n (u j)) :
    Model.wsize p (send a t (wheelRaw n X) f (c*u)) ≤ (L+2)*R^2 := by
  have hh := ht.paid.output (hf.2 t) hq (raw_inv ht.dvd) (raw_nn n X)
    (raw_mean ht.dvd) hc.2.2.1 (hc.cap hu) hd hc.2.2.2 hr hp
  rw [Shoal.reverse_twice] at hh
  have hs := (abs_le.mp (ht.wsize hf hq)).1
  have hz : Model.wsize (wheelRaw n X) f ≤ L+1 := by linarith only [hs,he,hw]
  refine hh.trans ?_
  have h1 : A^2*δ + Model.wsize (wheelRaw n X) f ≤ L+2 := by linarith only [he,hz]
  convert mul_le_mul_of_nonneg_right h1 (sq_nonneg R) using 1
  ring

lemma Check.change_epsilon (ht : Check n d h k l p δ)
    (hf : Panel q d h k l f A) (hq : q ≤ n) (hl : 0 < l)
    (hd : 0 ≤ δ) (hc : Gate n a t R c) (hu : ∀ j, EvenTest d h k n (u j)) :
    |pair ((p-wheelRaw n X)*f) (send a t (wheelRaw n X) f (c*u))| ≤ A^2*(R*δ) :=
  hc.trade ht.deal hf hq ht.dvd hu hl hd

lemma EvenTest.small (hg : EvenTest d h k n g) (hp : ∀ x, 0 ≤ p x)
    (hm : (𝔼 x, p x) = 1) :
    Model.wsize p g ≤ 1 := by
  have ht := wsize_bounded hp (hg.1.stack (show 0 < 1 by decide)).bound
  simpa only [hm,one_pow,mul_one] using ht


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefAsk -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {a : J → ZMod X} {t : ZMod X} {u v c : J → ZMod X → ℝ}
variable {p z : ZMod X → ℝ}

def Ask (n h k : ℕ) (R : ℝ) (f g : ZMod X → ℝ) :=
  EvenTest 1 h k n g ∨
  ∃ (t : ZMod X) (c u : Fin (span 1 X) → ZMod X → ℝ), Gate n (ray _ 1 h) t R c ∧
    (∀ j, EvenTest 1 h k n (u j)) ∧ g = send (ray _ 1 h) t (wheelRaw n X) f (c*u)

def Pass (n h k : ℕ) (R : ℝ) (p f : ZMod X → ℝ) [NeZero X] (ε : ℝ) :=
  ∀ g, Ask n h k R f g → |pair (p-wheelRaw n X*f) g| ≤ ε

def fee (n : ℕ) (A : ℝ) := 1 + residueMass n.factorial * A

lemma fee_one (n : ℕ) (hA : 0 ≤ A) : 1 ≤ fee n A :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (residue_ge _)) hA)

variable [NeZero X] [NeZero (span 1 X)]

lemma Ask.shape (hg : Ask n h k R f g) (hf : Panel q 1 h k l f A) (hq : q ≤ n)
    (hw : wheel n.factorial ∣ X) : Panel n 1 h k (l+1) g (fee n A) := by
  rcases hg with hg|⟨t,c,u,hc,hu,rfl⟩
  · exact (hg.shape (Nat.succ_pos l)).raise_cost (fee_one _ hf.1.nn)
  exact (hf.send_test (raw_cap _ _) (raw_inv hw) (zero_lt_one.trans_le (residue_ge _))
    hq _ _ (hc.crop hu)).raise_cost (le_add_of_nonneg_left zero_le_one)

lemma Ask.cost (hg : Ask n h k R f g) (ht : Check n 1 h k l p δ)
    (hf : Panel q 1 h k l f A) (hq : q ≤ n)
    (hw : wsize p f ≤ L) (hp : ∀ x, 0 ≤ p x) (hm : (𝔼 x, p x) = 1)
    (hd : 0 ≤ δ) (he : A^2*δ ≤ 1) (hr : 1 ≤ R) :
    wsize p g ≤ (L+2)*R^2 := by
  rcases hg with hg|⟨t,c,u,hc,hu,rfl⟩
  · have hl := (wsize_nn hp f).trans hw
    exact (hg.small hp hm).trans (one_le_mul_of_one_le_of_one_le
      (by linarith only [hl]) (one_le_pow₀ hr))
  exact ht.cost hf hq hw hp hd he (zero_le_one.trans hr) hc hu

lemma Ask.shift (hg : Ask n h k R f g) (ht : Check n 1 h k l p δ)
    (hf : Panel q 1 h k l f A) (hq : q ≤ n) (hl : 0 < l)
    (hd : 0 ≤ δ) (hd₁ : A*δ ≤ ε) (hd₂ : A^2*(R*δ) ≤ ε) :
    |pair ((p-wheelRaw n X)*f) g| ≤ ε := by
  rcases hg with hg|⟨t,c,u,hc,hu,rfl⟩
  · exact (ht.thin hf hq hl hg).trans hd₁
  exact (ht.change_epsilon hf hq hl hd hc hu).trans hd₂


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefProof -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {U V F G Z : Dom n N → ℝ}
variable {u : RangeX n N 1 → Dom n N → ℝ}

variable [NeZero (span 1 (wheel n.factorial*N))]
lemma thin_ready (ht : Thin 1 h k b F) (hh : 0 < h) (hn : h ≤ n)
    (hb : b ≤ n) (m : ℕ) : Bend.Ready (Fin m) h k n N F := by
  obtain ⟨f,hf,χ,hχ,hi,rfl⟩ := ht
  exact Solo.ready ⟨_,hh,hn,f,hf,χ,hχ,enlarge (wheel_chain hb) hi,rfl⟩

lemma Ask.collect (hg : Ask b h k R F G)
    (hf : Panel q 1 h k l F A) (hz : accurate (Fin m) h k n N Z ε)
    (hq : q ≤ b) (hb : b ≤ n) (hl : l ≤ m) (hh : 0 < h) (hn : h ≤ n)
    (he : 0 ≤ ε) : |pair Z G| ≤ fee b A * ε := by
  rcases hg with hg|⟨t,c,u,hc,hu,rfl⟩
  · exact (hz _ (thin_ready hg.1 hh hn hb _)).trans
      (le_mul_of_one_le_left he (fee_one _ hf.1.nn))
  have hw : wheel b.factorial ∣ wheel n.factorial*N := dvd_mul_of_dvd_left (wheel_chain hb) _
  have hf' : Panel b 1 h k l F A := hf.widen hq le_rfl
  exact (send_small hz hf' (raw_cap _ _) (raw_inv hw)
    (zero_lt_one.trans_le (residue_ge _)) hb hl hh hn
    (fun j => (hc.crop hu j).1) t).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he)


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefRise -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {a : J → ZMod X} {t : ZMod X} {u v c : J → ZMod X → ℝ}
variable {p z : ZMod X → ℝ}

variable [NeZero X]
variable {E α : ℝ}

def allowance (D : ℝ) := 4+4*D

lemma earned (hw : ∀ x, 0 ≤ w x) (hz : wsize w z ≤ D) (hd : 0 < D)
    (he : |pair (p-w*z) f| ≤ 1) :
    2*profit p w f + wsize w f ≤ allowance D := by
  rw [pair_sub] at he
  have h₀ := wsize_nn hw f
  have hk := (wcs hw z f).trans (mul_le_mul_of_nonneg_right hz h₀)
  have hv : 4 * pair (w*z) f ≤ 4*D + wsize w f := by
    apply le_of_mul_le_mul_left _ hd
    nlinarith only [hk,sq_nonneg (pair (w*z) f-2*D)]
  unfold allowance profit
  linarith only [(abs_le.mp he).2,hv]

lemma improve (hc : wsize w g ≤ E) (ha : 0 < α) (ha' : α*E ≤ ε)
    (hh : ε < |pair (p-w*f) g|) :
    ∃ s : ℝ, |s| = α ∧
      profit p w f + α*ε ≤ profit p w (f + s • g) := by
  have h₀ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc ha.le).trans ha') ha.le
  rcases lt_abs.mp hh with h|h
  · refine ⟨α,abs_of_pos ha,?_⟩
    rw [change_profit]
    linarith only [h₀,mul_lt_mul_of_pos_left h ha]
  · refine ⟨-α,(abs_neg α).trans (abs_of_pos ha),?_⟩
    rw [change_profit]
    linarith only [h₀,mul_lt_mul_of_pos_left h ha]

lemma boost (hs : |pair ((w-z)*f) g| ≤ ε) (hh : 2*ε < |pair (p-z*f) g|) :
    ε < |pair (p-w*f) g| := by
  rw [sub_mul,pair_sub] at hs
  rw [pair_sub] at hh ⊢
  by_contra! hf
  exact hh.not_ge ((abs_sub_le _ (pair (w*f) g) _).trans
    ((add_le_add hf hs).trans_eq (two_mul ε).symm))


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefPlan -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {i j r Q : ℕ} {E α τ : ℝ}
variable {p z : ZMod X → ℝ}

variable [NeZero X]

def ReadyAt (r Q h k l : ℕ) (A L R ε : ℝ) (p : ZMod X → ℝ) :=
  ∃ b, r ≤ b ∧ b ≤ Q ∧ ∃ f, Panel b 1 h k l f A ∧
    wsize (wheelRaw b X) f ≤ L+1 ∧ Pass b h k R p f (2*ε)

def Progress (q h k l j : ℕ) (A α ε τ : ℝ) (p z w : ZMod X → ℝ) :=
  ∃ f, Panel q 1 h k l f A ∧ j*(α*ε) ≤ profit p w f ∧ |pair (p-w*z) f| ≤ A*τ

def toll (q : ℕ) (A α : ℝ) := A + α * fee q A

lemma toll_ge (hA : 0 ≤ A) (ha : 0 ≤ α) : A ≤ toll q A α :=
  le_add_of_nonneg_right (mul_nonneg ha (zero_le_one.trans (fee_one q hA)))

lemma Progress.budget (hd : 0 < D) (hz : wsize w z ≤ D) (hw : ∀ x, 0 ≤ w x)
    (ht : A*τ ≤ 1) (hy : Progress q h k l j A α ε τ p z w) :
    2*(j*(α*ε)) ≤ allowance D := by
  obtain ⟨f,_,he,hf⟩ := hy
  linarith only [he,earned hw hz hd (hf.trans ht),wsize_nn hw f]

lemma ReadyAt.weaken [NeZero (span 1 X)] (hq : q ≤ Q) (hA : A ≤ E)
    (hy : ReadyAt r q h k l A L R ε p) :
    ReadyAt r Q h k (l+1) E L R ε p := by
  obtain ⟨b,hr,hb,f,hf,hf',hp⟩ := hy
  exact ⟨b,hr,hb.trans hq,f,hf.step.raise_cost hA,hf',hp⟩

lemma collect_add {f g v : ZMod X → ℝ} {s : ℝ}
    (hf : |pair v f| ≤ A*τ) (hg : |pair v g| ≤ fee q A * τ) (hs : |s| = α) :
    |pair v (f + s • g)| ≤ toll q A α * τ := by
  have he : pair v (f+s • g) = pair v f + s*pair v g := by
    rw [←pair_right]
    simp only [pair,Pi.add_apply,mul_add,expect_add_distrib]
  rw [he,toll,add_mul,mul_assoc α]
  refine (abs_add_le ..).trans (add_le_add hf ?_)
  rw [abs_mul,hs]
  exact mul_le_mul_of_nonneg_left hg (hs ▸ abs_nonneg _)


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefAdvance -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {i j r Q : ℕ} {E α τ : ℝ}
variable {p z : ZMod X → ℝ}
variable {U V F G Z : Dom n N → ℝ}
variable {u : RangeX n N 1 → Dom n N → ℝ}

variable [NeZero (span 1 (wheel n.factorial*N))]

theorem Progress.advance (hp : Progress q h k l j A α ε τ U Z (omegaW (N:=N) n.factorial))
    (hj : 0 < l) (hr : r ≤ Q) (hq : q ≤ Q) (hQ : Q ≤ n)
    (hm : l ≤ m) (hh : 0 < h) (hn : h ≤ n)
    (ha : 0 < α) (he : 0 < ε) (hR : 1 ≤ R)
    (hg : α*((allowance D+2)*R^2) ≤ ε)
    (ht : 0 ≤ τ) (hA : A*τ ≤ 1)
    (hd : 0 ≤ δ) (hd₀ : A^2*δ ≤ 1) (hd₁ : A*δ ≤ ε) (hd₂ : A^2*(R*δ) ≤ ε)
    (hc : Check Q 1 h k l (omegaW (N:=N) n.factorial) δ) (hD : 0 < D) (hz : wsize (omegaW (N:=N) n.factorial) Z ≤ D)
    (hZ : accurate (Fin m) h k n N (U-(omegaW (N:=N) n.factorial)*Z) τ) :
    ReadyAt r Q h k (l+1) (toll Q A α) (allowance D) R ε U ∨
    Progress Q h k (l+1) (j+1) (toll Q A α) α ε τ U Z (omegaW (N:=N) n.factorial) := by
  obtain ⟨f,hf,hp,hp'⟩ := hp
  have hw : ∀ x, 0 ≤ (omegaW (N:=N) n.factorial) x := fun _ => scale_nn _ _
  have hL : wsize (omegaW (N:=N) n.factorial) f ≤ allowance D := by
    have hx : (0:ℝ) ≤ j*(α*ε) := by positivity
    linarith only [earned hw hz hD (hp'.trans hA),hp,hx]
  by_cases hy' : Pass Q h k R U f (2*ε)
  · have hy := (abs_le.mp (hc.wsize hf hq)).1
    exact Or.inl ⟨Q,hr,le_rfl,f,((hf.widen hq (Nat.le_succ l)).raise_cost
      (toll_ge hf.1.nn ha.le)),by linarith only [hy,hL,hd₀],hy'⟩
  unfold Pass at hy'
  push Not at hy'
  obtain ⟨g,hg',hg''⟩ := hy'
  have hw' : (𝔼 x, (omegaW (N:=N) n.factorial) x) = 1 := wheel_mean (Nat.factorial_pos n)
  have h₁ := hg'.cost hc hf hq hL hw hw' hd hd₀ hR
  have h₂ := boost (hg'.shift hc hf hq hj hd hd₁ hd₂) hg''
  obtain ⟨s,hs,hs'⟩ := improve h₁ ha hg h₂
  have h₃ := hg'.collect hf hZ hq hQ hm hh hn ht
  have h₄ := (hf.widen hq (Nat.le_succ l)).add ((hg'.shape hf hq hc.dvd).smul s)
  rw [hs] at h₄
  refine Or.inr ⟨_,h₄,?_,collect_add hp' h₃ hs⟩
  rw [Nat.cast_succ,add_mul,one_mul]
  exact (add_le_add hp le_rfl).trans hs'


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefLate -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {i j r Q : ℕ} {E α τ : ℝ}
variable {p z : ZMod X → ℝ}
variable {U V F G Z : Dom n N → ℝ}
variable {u : RangeX n N 1 → Dom n N → ℝ}


lemma small_step (A R : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ A^2*δ ≤ 1 ∧ A*δ ≤ ε ∧ A^2*(R*δ) ≤ ε := by
  have h : ∀ᶠ δ : ℝ in 𝓝 0, A^2*δ ≤ 1 ∧ A*δ ≤ ε ∧ A^2*(R*δ) ≤ ε := by
    have ha : Tendsto (fun δ : ℝ => A^2*δ) (𝓝 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul (A^2))
    have hb : Tendsto (fun δ : ℝ => A*δ) (𝓝 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul A)
    have hc : Tendsto (fun δ : ℝ => A^2*(R*δ)) (𝓝 0) (𝓝 0) := by
      simpa using (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul R).const_mul (A^2))
    filter_upwards [ha.eventually (gt_mem_nhds zero_lt_one),
      hb.eventually (gt_mem_nhds he),hc.eventually (gt_mem_nhds he)] with δ h₁ h₂ h₃
    exact ⟨h₁.le,h₂.le,h₃.le⟩
  have h₀ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (h₀.and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem checks (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Check b 1 h k l (omegaW (N:=N) n.factorial) δ := by
  let : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  filter_upwards [stack_change (I:=Bool × Fin l) zero_lt_one hk hh hd,
    stack_change (I:=Bool × Bool × Fin l) zero_lt_one hk hh hd] with b hb hb'
  filter_upwards [eventually_ge_atTop b] with n hn
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [ht.eventually (hb n hn),ht.eventually (hb' n hn)] with N hN hN'
  intro _
  have hw : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  have he : wheelRaw n (wheel n.factorial*N) = (omegaW (N:=N) n.factorial) := funext wheelRaw_eq
  rw [←he]
  exact ⟨(wheel_chain hn).trans hw,hN hw,hN' hw⟩


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefIter -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {i j r Q : ℕ} {E α τ : ℝ}
variable {p z : ZMod X → ℝ}
variable {U V F G Z : Dom n N → ℝ}
variable {u : RangeX n N 1 → Dom n N → ℝ}

def AtLevel (r Q m h k j n N : ℕ) [NeZero N] (D A α R ε : ℝ) :=
  ∀ τ : ℝ, 0 ≤ τ → A*τ ≤ 1 → ∀ U Z : Dom n N → ℝ, wsize (omegaW n.factorial) Z ≤ D →
    accurate (Fin m) h k n N (U-omegaW n.factorial*Z) τ →
    ReadyAt r Q h k (j+1) A (allowance D) R ε U ∨
      Progress Q h k (j+1) j A α ε τ U Z (omegaW n.factorial)

theorem iterate (r : ℕ) (hj : j ≤ m) (hh : 0 < h) (hk : 0 < k) (hD : 0 < D)
    (ha : 0 < α) (he : 0 < ε) (hR : 1 ≤ R)
    (hg : α*((allowance D+2)*R^2) ≤ ε) :
    ∃ (Q : ℕ) (A : ℝ), r ≤ Q ∧ 1 ≤ A ∧
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], AtLevel r Q m h k j n N D A α R ε := by
  induction j with
  | zero =>
    refine ⟨r,1,le_rfl,le_rfl,Eventually.of_forall fun n => Eventually.of_forall fun N => ?_⟩
    intro _ τ ht _ U Z _ _
    refine Or.inr ⟨0,Panel.zero _ _ _ _ _ zero_le_one,?_,?_⟩
    · simp [profit,pair,wsize]
    · simpa [pair] using ht
  | succ j ih =>
    obtain ⟨q,A,hr,hA,hx⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨δ,hd,hd₀,hd₁,hd₂⟩ := small_step A R he
    obtain ⟨Q,hc,hq⟩ := ((checks hh hk (Nat.succ_pos j) hd).and (eventually_ge_atTop q)).exists
    have hA' := toll_ge (q:=Q) (zero_le_one.trans hA) ha.le
    refine ⟨Q,_,hr.trans hq,hA.trans hA',?_⟩
    filter_upwards [hx,hc,eventually_ge_atTop Q,eventually_ge_atTop h] with n hy hh' hQ hn
    have ht := dilation (wheel_pos (Nat.factorial_pos n))
    filter_upwards [hy,hh',ht.eventually ((span_grows zero_lt_one).eventually_ge_atTop 1)]
      with N hy' hc' hs
    intro _ τ hτ hτ' U Z hz hZ
    let : NeZero (span 1 (wheel n.factorial*N)) := ⟨Nat.ne_of_gt hs⟩
    have hw := (mul_le_mul_of_nonneg_right hA' hτ).trans hτ'
    rcases hy' τ hτ hw U Z hz hZ with hy|hy
    · exact Or.inl (hy.weaken hq hA')
    exact hy.advance (Nat.succ_pos j) (hr.trans hq) hq hQ hj hh hn ha he hR hg hτ hw hd.le
      hd₀ hd₁ hd₂ hc' hD hz hZ


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefFinish -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {i j r Q : ℕ} {E α τ : ℝ}
variable {p z : ZMod X → ℝ}
variable {U V F G Z : Dom n N → ℝ}
variable {u : RangeX n N 1 → Dom n N → ℝ}

open Sieve.Shell

lemma long (I : Type*) [Fintype I] [DecidableEq I] :
    ∀ᶠ k in atTop, 0 < k ∧ Bend.deep I k :=
  (eventually_gt_atTop _).and ((eventually_gt_atTop _).and
    ((eventually_gt_atTop _).and (eventually_gt_atTop _)))

def Fits (h k m : ℕ) (L R ε : ℝ) :=
  ∀ r : ℕ, ∃ (Q : ℕ) (A : ℝ), r ≤ Q ∧ 1 ≤ A ∧
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ U : Dom n N → ℝ, (∀ x, |U x| ≤ P _ x) →
        ReadyAt r Q h k (m+1) A L R ε U

lemma finish {p₀ : Setting} (hi : p₀.first ≤ i)
    (hs : Serves (Option (Option (Bool × Unit))) (p₀.narrow i))
    (hh : 0 < h) (hk : 0 < k) (hk' : Bend.deep (Fin m) k)
    (hD : 0 < D) (hD' : 2*(2*(3*(4.001*Setting.fee i))+1) ≤ D)
    (he : 0 < ε) (hR : 1 ≤ R) (ha : 0 < α)
    (hg : α*((allowance D+2)*R^2) ≤ ε)
    (hm : 0 < m) (hc : allowance D < 2*(m*(α*ε))) :
    Fits h k m (allowance D) R ε := by
  intro r
  obtain ⟨Q,A,hr,hA,ht⟩ := iterate r (le_refl m) hh hk hD ha he hR hg
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hy := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨j,hj,hj'⟩ := ((hy.eventually_gt_atTop
    (2*(3*(4.001*Setting.fee i))+1)).and (hy.eventually_ge_atTop A)).exists
  have h₁ : A*((2:ℝ)⁻¹^j) ≤ 1 := by
    rw [inv_pow,←div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hj'
  refine ⟨Q,A,hr,hA,?_⟩
  filter_upwards [ht,Bend.covered hi hs hh hk' hj] with n hx hn
  filter_upwards [hx,hn] with N hx' hN
  intro _ U hU
  obtain ⟨_,_,Z,_,hz,hZ⟩ := hN U hU
  rcases hx' _ (by positivity) h₁ U Z (hz.trans hD') hZ with hy|hy
  · exact hy
  exact (hc.not_ge (hy.budget hD (hz.trans hD') (fun _ => scale_nn _ _) h₁)).elim


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefUniform -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable {i j r Q : ℕ} {E α τ : ℝ}
variable {p z : ZMod X → ℝ}
variable {U V F G Z : Dom n N → ℝ}
variable {u : RangeX n N 1 → Dom n N → ℝ}

theorem uniform :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ R ε : ℝ, 1 ≤ R → 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 0 < h → Fits h k m L R ε := by
  obtain ⟨p₀⟩ := choose_setting
  obtain ⟨i,hi,hs⟩ := (p₀.arbitrary (Option (Option (Bool × Unit)))).exists
  let D := 2*(2*(3*(4.001*Setting.fee i))+1)
  have hD : 0 < D := by
    have := Setting.fee_pos i
    dsimp only [D]
    positivity
  have hL : 1 ≤ allowance D := by unfold allowance; linarith only [hD]
  refine ⟨allowance D,hL,?_⟩
  intro R ε hR he
  have h₁ : 0 < (allowance D+2)*R^2 := by
    have := zero_lt_one.trans_le hR
    have := zero_lt_one.trans_le hL
    positivity
  let α := ε/((allowance D+2)*R^2)
  have ha := div_pos he h₁
  have hg : α*((allowance D+2)*R^2) ≤ ε := (div_mul_cancel₀ _ h₁.ne').le
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop
      (allowance D/(2*(α*ε)))] with m hm hm'
  have hc := (div_lt_iff₀ (by positivity : 0 < 2*(α*ε))).mp hm'
  filter_upwards [long (Fin m)] with k hk
  intro h hh
  exact finish hi hs hh hk.1 hk.2 hD le_rfl he hR ha hg hm (hc.trans_eq (mul_left_comm ..))


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefLedger -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

variable [NeZero X] {p z : ZMod X → ℝ}
variable {t : ZMod X} {c u v : Fin (span 1 X) → ZMod X → ℝ}

lemma Pass.row (hp : Pass n h k R p f ε) (hc : Gate n (ray X 1 h) t R c)
    (hu : ∀ j, EvenTest 1 h k n (u j)) :
    (𝔼 j, |payment (ray X 1 h) (p-(wheelRaw n X)*f) (reversed t ((wheelRaw n X)*f)) (c*u) j|) ≤ ε := by
  refine abs_choice ?_
  intro b hb
  rw [←ledger]
  apply hp
  refine Or.inr ⟨t,c,striped b u,hc,?_,?_⟩
  · intro j
    exact (hu j).crop (w:=fun _ => b j) (cube.mpr fun _ => hb j) (fun _ _ => rfl)
  · have he : striped b (c*u) = c * striped b u := by
      funext j x
      simp only [striped,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,mul_left_comm]
    rw [he]
    rfl

theorem Pass.paired (hp : Pass n h k R p f ε) (hc : Gate n (ray X 1 h) t R c)
    (hu : ∀ j, EvenTest 1 h k n (u j)) :
    (𝔼 j, |payment (ray X 1 h) p (reversed t ((wheelRaw n X)*f)) (c*u) j -
      payment (ray X 1 h) p (reversed t ((wheelRaw n X)*f)) (reverseMask (ray X 1 h) t (c*u)) j|) ≤ 2*ε := by
  have hy := discrepancy (ray X 1 h) t p p (reversed t ((wheelRaw n X)*f)) (reversed t ((wheelRaw n X)*f)) (c*u)
  rw [reverse_twice] at hy
  rw [two_mul]
  exact hy.trans (add_le_add (hp.row hc hu) (hp.row hc.reverse (reverse_row hu (ray X 1 h) t)))


end
end Linnik2.Cubes.Full.Half.Reef

end

/- ReefSmooth -/
section
namespace Linnik2.Cubes.Full.Half.Reef
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve
open scoped BigOperators Topology
noncomputable section
open Linnik2.Skew.Band.Mean Model
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
open Bend Shoal
variable {l q : ℕ} {A D L δ : ℝ} {w χ : ZMod X → ℝ}

def polish (d k h : ℕ) (f : ZMod X → ℝ) :=
  shift (steps X d k h) (shift (-(steps X d k h)) f)

lemma flip_shift (a : J → ZMod X) (t : ZMod X) (f : ZMod X → ℝ) :
    reversed t (shift a f) = shift (-a) (reversed t f) := by
  funext x
  refine expect_congr rfl fun j _ => ?_
  dsimp only [reversed,Pi.neg_apply]
  congr 1
  abel

lemma flip_polish (d k h : ℕ) (t : ZMod X) (f : ZMod X → ℝ) :
    reversed t (polish d k h f) = polish d k h (reversed t f) := by
  unfold polish
  rw [flip_shift,flip_shift,neg_neg,shift_cross]

lemma polish_adj [NeZero X] (d k h : ℕ) (f g : ZMod X → ℝ) :
    pair f (polish d k h g) = pair (polish d k h f) g := by
  unfold polish
  rw [pair_symm _ g,pair_adj _ f,pair_adj _ g,pair_symm]

variable [NeZero (span d X)]

lemma thin_polish (hf : f ∈ Cube (ZMod X) 1) : Thin d h k n (polish d k h f) := by
  exact ⟨_,cube_shift (-(steps X d k h)) hf,1,cube.mpr (fun x => by simp),
    (fun _ _ => rfl),(one_mul _).symm⟩

lemma even_polish (hf : f ∈ Cube (ZMod X) 1) : EvenTest d h k n (polish d k h f) := by
  refine ⟨thin_polish hf,fun t => ?_⟩
  rw [flip_polish]
  exact thin_polish (cube.mpr fun _ => cube.mp hf _)

omit [NeZero (span d X)] in
lemma exact_sign [NeZero X] (f : ZMod X → ℝ) : ∃ v ∈ Cube (ZMod X) 1, Model.mass f = pair f v := by
  refine ⟨fun x => if 0 ≤ f x then (1:ℝ) else -1,cube.mpr (fun x => by split <;> simp),?_⟩
  refine expect_congr rfl fun x _ => ?_
  dsimp only
  split
  · rw [abs_of_nonneg (by assumption),mul_one]
  · rw [abs_of_neg (lt_of_not_ge (by assumption)),mul_neg,mul_one]


end
end Linnik2.Cubes.Full.Half.Reef

end

/- MeshPivot -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}

variable {G : Type*} [AddCommGroup G] {a : I → J → G}
variable {u : I → G → (I → J) → ℝ}

def Views (a : I → J → G) (u : I → G → (I → J) → ℝ) :=
  ∀ i x y t s, (∀ j, j ≠ i → t j = s j) → x+a i (t i) = y+a i (s i) →
    u i x t = u i y s

def Ready (a : I → J → G) (u : I → G → (I → J) → ℝ) :=
  Views a u ∧ ∀ i x z, |u i x z| ≤ 1

def observe (u : I → G → (I → J) → ℝ) (x : G) :=
  𝔼 z, ∏ i, u i x z

omit [Fintype J] in
lemma Views.omit_one (hu : Views a u) (i : I) (x : G) :
    avoids i (fun z => u i (x-GridCS.offset a z) z) := by
  intro z w h
  apply hu i _ _ _ _ h
  have e := sum_congr (s₁:=univ.erase i) (s₂:=univ.erase i) rfl
    (f:=fun j => a j (z j)) (g:=fun j => a j (w j))
    fun j hj => by rw [h j (mem_erase.mp hj).1]
  simp only [GridCS.offset,←add_sum_erase _ _ (mem_univ i),e]
  abel

lemma bound [Nonempty I] [Fintype G] [Nonempty J]
    (hu : Ready a u) {w : G → ℝ} (hs : 0 ≤ σ)
    (hv : volume a w ≤ σ^(2^Fintype.card I)) :
    |pair w (observe u)| ≤ σ := by
  have he : Even ((2:ℕ)^Fintype.card I) := even_two.pow_of_ne_zero Fintype.card_ne_zero
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hs (pow_ne_zero _ two_ne_zero)).mp
  rw [he.pow_abs]
  have hh : pair w (observe u) = 𝔼 x, 𝔼 t, w (x-GridCS.offset a t) * ∏ i, u i (x-GridCS.offset a t) t := by
    simp only [pair,observe,mul_expect]
    rw [expect_comm,expect_comm (f:=fun x t => w (x-GridCS.offset a t)*∏ i, u i (x-GridCS.offset a t) t)]
    refine expect_congr rfl fun t _ => ?_
    symm
    exact Fintype.expect_equiv (Equiv.subRight (GridCS.offset a t)) _ _ fun _ => rfl
  rw [hh]
  refine ((pow_avg _ _).trans (show _ ≤ volume a w from ?_)).trans hv
  exact expect_le_expect fun x _ => hyper (fun i => hu.1.omit_one i x)
    (fun i _ => hu.2 i _ _) (fun z => w (x-GridCS.offset a z))


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshLift -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

def columns (X M d : ℕ) (a : I → Fin k → ℕ) (i : I) (t : WordSpace M k) : ZMod X :=
  ↑(∑ j, a i j*2^(d*(t j).val+1))

def lace (t : I → WordSpace b k) (z : I → WordSpace M k) (i : I) :=
  bundle b M k (t i,z i)

def pullback (r : ℕ) (t : I → WordSpace b k)
    (u : I → ZMod (wheel B*N) → (I → WordSpace (M*b) k) → ℝ)
    (i : I) (x : ZMod N) (z : I → WordSpace M k) :=
  u i (embed (wheel B) r x) (lace t z)

lemma embed_step (r : ℕ) (x : ZMod N) (a : Fin k → ℕ) (ha : ∀ i, 2 ∣ a i)
    (z : WordSpace M k) :
    embed (wheel B) r x + (↑(Mixed.value B a z) : ZMod (wheel B*N)) =
      embed (wheel B) r (x+leaps B N a z) + (↑(∑ j, a j) : ZMod (wheel B*N)) := by
  rw [←step_eq B ha,Nat.cast_add,←up_nat,←add_assoc,up_add]
  rfl

variable {a : I → Fin k → ℕ}
variable {u : I → ZMod (wheel (d*b)*N) → (I → WordSpace (M*b) k) → ℝ}

omit [Fintype I] [DecidableEq I] in
lemma Ready.lower (hu : Ready (columns _ _ d a) u) (r : ℕ)
    (t : I → WordSpace b k) (ha : ∀ i j, 2 ∣ multiLabels d (a i) (t i) j) :
    Ready (fun i => leaps (d*b) N (multiLabels d (a i) (t i)))
      (pullback (B:=d*b) r t u) := by
  refine ⟨?_,fun _ _ _ => hu.2 _ _ _⟩
  intro i x y z z' hz he
  apply hu.1 i _ _ _ _ (fun j hj => by simp only [lace,hz j hj])
  simp only [columns,lace,multi_label_id,embed_step r _ _ (ha i),he]


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshPlace -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

lemma lace_mean (v : (I → WordSpace (M*b) k) → ℝ) :
    (𝔼 z, v z) = 𝔼 t : I → WordSpace b k, 𝔼 z : I → WordSpace M k, v (lace t z) := by
  let e : ((I → WordSpace b k) × (I → WordSpace M k)) ≃ (I → WordSpace (M*b) k) :=
    (Equiv.arrowProdEquivProdArrow I (fun _ => WordSpace b k)
      (fun _ => WordSpace M k)).symm.trans (Equiv.piCongrRight fun _ => bundle b M k)
  exact (Fintype.expect_equiv e (fun p => v (e p)) v fun _ => rfl).symm.trans
    (pair_average (fun p => v (e p)))

omit [NeZero N] in
lemma observe_at (r : ℕ) (u : I → ZMod (wheel B*N) → (I → WordSpace (M*b) k) → ℝ)
    (x : ZMod N) :
    observe u (embed (wheel B) r x) =
      𝔼 t : I → WordSpace b k, observe (pullback (B:=B) r t u) x :=
  lace_mean (fun z => ∏ i, u i (embed (wheel B) r x) z)

variable [Nonempty I] [NeZero b]
variable {a : I → Fin k → ℕ}
variable {u : I → ZMod (wheel (d*b)*N) → (I → WordSpace (M*b) k) → ℝ}
variable {V : ℕ → ZMod N → ℝ}

lemma Ready.place (hu : Ready (columns _ _ d a) u) (r : ℕ)
    (hV : Words.Covers I (d*b) M k N V (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hg : Fintype.card I*((k+1)*(C*2^((d*b)*M))) < N)
    (ha : Valid (d*b) C (fun i => multiLabels (b:=b) d (a i))) :
    |𝔼 x : ZMod N, (V r x-1) * observe u (embed (wheel (d*b)) r x)| ≤ σ := by
  let : NeZero M := ⟨Nat.ne_of_gt hV.1⟩
  simp only [observe_at (B:=d*b) r u,mul_expect]
  rw [expect_comm]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro t _
  have hx := hu.lower r t (ha t).even
  exact bound (w:=V r-1) hx hs (hV.2 C _ (ha t) hg r)


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshWheel -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable [Nonempty I] [NeZero b] [NeZero (wheel B)]
variable {a : I → Fin k → ℕ}
variable {u : I → ZMod (wheel B*N) → (I → WordSpace (M*b) k) → ℝ}
variable {v : ZMod (wheel B*N) → ℝ}
variable {V : ℕ → ZMod N → ℝ}

lemma Ready.wheel (hu : Ready (columns _ _ d a) u) (hb : d*b=B) (hp : 0 < B)
    (hV : Words.Covers I B M k N V (σ^(2^Fintype.card I)))
    (hs : 0 ≤ σ) (hg : Fintype.card I*((k+1)*(C*2^(B*M))) < N)
    (ha : Valid B C (fun i => multiLabels (b:=b) d (a i)))
    (hv : v ∈ Cube _ 1) (hi : Invariant (wheel B) v) :
    |Model.pair (rebase B V - omegaW B) (v * observe u)| ≤ σ := by
  subst B
  apply wide_global hp
  intro r
  simp only [Pi.mul_apply,inv_at hi (embed _ r.val _), embed_id r.isLt, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt r.isLt,mul_left_comm _ (v _),←mul_expect,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hv _)).trans
    (hu.place r hV hs hg ha)


end
end Linnik2.Cubes.Full.Half.Mesh

end
