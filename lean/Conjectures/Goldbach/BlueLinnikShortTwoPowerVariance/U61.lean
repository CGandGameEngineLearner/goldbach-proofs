import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U60
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger061 for the common LinnikFiveUnconditional environment.

/- ChicoryBook0 -/
section
/- ChicoryCut -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

lemma drop_score (hp : Aligned p) (hl : l ≤ 1) (ht : ∀ y ∈ T, l ≤ score p y) :
    Mark S T (fun _ y => -Complex.ofReal (score p y)) (-l) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro t h₁ h₂
  rw [mul_one] at h₂
  let f (y : ZMod N) : ℂ := Complex.ofReal (1-t*score p y)
  have hn : 0 ≤ 1-t*l := sub_nonneg.mpr ((mul_le_of_le_one_right h₁ hl).trans h₂)
  have hs : Seal S T (fun _ y => f y) (1-t*l) := by
    refine right_seal _ f hn fun y hy => ?_
    have he : 0 ≤ 1-t*score p y :=
      sub_nonneg.mpr ((mul_le_of_le_one_right h₁ (le_of_abs_le (hp.abs y))).trans h₂)
    dsimp only [f]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ht y hy) h₁) _
  have he : 1-t*l ≤ 1+t*(-l)+t^2*1 := by nlinarith
  convert hs.le he using 1
  funext x y
  simp [f,sub_eq_add_neg]

def shifted (F : ZMod N → ℝ) (x y : ZMod N) := Complex.ofReal (F (x-y))

lemma slope (h : Azalea.Curve S T (duet p q') r a)
    (hp : Aligned p) (hl : l ≤ 1) (ht : ∀ y ∈ T, l ≤ score p y) :
    Azalea.Curve S T (shifted (score q')) (r-l) (2*(a+1)) := by
  rw [sub_eq_add_neg]
  convert h.add (Azalea.upgrade (drop_score hp hl ht)) using 1
  funext x y
  simp [duet,shifted,add_comm (score p y)]

end
end Linnik2.Finch.Chicory
end

/- ChicoryRule -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

structure Rule (J : (ZMod N → ℝ) → ℝ → Prop) : Prop where
  mono : ∀ {f r s}, J f r → r ≤ s → J f s
  const : ∀ c : ℝ, J (fun _ => c) |c|
  add : ∀ {f g r s}, J f r → J g s → J (fun x => f x + g x) (r+s)
  mul : ∀ {f g r s}, J f r → J g s → J (fun x => f x * g x) (r*s)

variable {J' : (ZMod N → ℝ) → ℝ → Prop}

omit [NeZero N] in
lemma Rule.nn (j : Rule J') (ha : 0 ≤ a) : J' (fun _ => a) a := by
  simpa only [abs_of_nonneg ha] using j.const a

omit [NeZero N] in
lemma Rule.sub (j : Rule J') (hf : J' F r) (hg : J' G s) :
    J' (fun x => F x - G x) (r+s) := by
  simpa only [neg_one_mul,←sub_eq_add_neg,abs_neg,abs_one,one_mul] using
    j.add hf (j.mul (j.const (-1)) hg)

omit [NeZero N] in
lemma Rule.pow (j : Rule J') (hf : J' F r) (n : ℕ) :
    J' (fun x => F x ^ n) (r^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact j.nn zero_le_one
  | succ n ih => simp only [pow_succ]; exact j.mul ih hf

omit [NeZero N] [Fintype I] in
lemma Rule.sum (j : Rule J') {f : I → ZMod N → ℝ} {v : I → ℝ}
    (l : Finset I) (hf : ∀ i ∈ l, J' (f i) (v i)) :
    J' (fun x => ∑ i ∈ l, f i x) (∑ i ∈ l, v i) := by
  induction l using Finset.induction_on with
  | empty => simp only [sum_empty]; exact j.nn le_rfl
  | @insert i l hi ih =>
    simp only [sum_insert hi]
    exact j.add (hf i (mem_insert_self ..)) (ih fun k hk => hf k (mem_insert_of_mem hk))

omit [NeZero N] in
lemma Rule.avg (j : Rule J') [Nonempty I] (f : I → ZMod N → ℝ) (hf : ∀ i, J' (f i) r) :
    J' (fun x => 𝔼 i, f i x) r := by
  have he := j.sum (f:=f) (v:=fun _ => r) univ (fun i _ => hf i)
  have hu := j.mul (j.nn (by positivity : 0 ≤ (Fintype.card I:ℝ)⁻¹)) he
  simp only [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity : (Fintype.card I:ℝ) ≠ 0)] at hu
  simpa only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using hu

def Fare (F : ZMod N → ℝ) (c : ℝ) := Orbit.Binary.Price (fun x => (F x : ℂ)) c
def Tariff (S T : Set (ZMod N)) (F : ZMod N → ℝ) (c : ℝ) := Azalea.Strong S T (shifted F) c

end
end Linnik2.Finch.Chicory
end

/- ChicoryAffine -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def affine (t x : ℝ) := (1+t*x)/(1+t)

lemma affine_one (ht : 0 ≤ t) : affine t 1 = 1 := by
  rw [affine,mul_one,div_self (by positivity)]

lemma affine_inc (ht : 0 < t) : StrictMono (affine t) := by
  intro x y h
  rw [affine,affine]
  gcongr

lemma affine_mem (ht : 0 < t) (hu : t ≤ 1) {x : ℝ} (hx : |x| ≤ 1) :
    affine t x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (by nlinarith [(abs_le.mp hx).1]) (by positivity)
  exact ((affine_inc ht).monotone (le_of_abs_le hx)).trans_eq (affine_one ht.le)

omit [NeZero N] in
lemma Rule.affine {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J') (h : J' F 1)
    (ht : 0 ≤ t) : J' (fun x => Chicory.affine t (F x)) 1 := by
  have h' := j.mul (j.add (j.nn zero_le_one) (j.mul (j.nn ht) h))
    (j.nn (show 0 ≤ (1+t)⁻¹ by positivity))
  simpa only [mul_one,mul_inv_cancel₀ (by positivity : 1+t ≠ 0),Chicory.affine,div_eq_mul_inv] using h'

lemma small_tariff (h : Azalea.Curve S T (shifted F) r a) (ht : 0 < t)
    (hu : t*a ≤ 1) (hv : r+t*a ≤ s) :
    Tariff S T (fun x => affine t (F x)) (affine t s) := by
  have hs := (h.2 t ht.le hu).le (show 1+t*r+t^2*a ≤ 1+t*s by
    nlinarith only [mul_le_mul_of_nonneg_left hv ht.le])
  have hh := hs.scale (Complex.ofReal (1+t)⁻¹)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),←div_eq_inv_mul] at hh
  unfold Tariff
  convert hh using 1
  funext x y
  simp only [shifted,affine,Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,
    div_eq_inv_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]
  rfl

lemma short_time (a : ℝ) (hr : r < s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t*a ≤ 1 ∧ r+t*a ≤ s := by
  have hf : Tendsto (fun x : ℝ => x*a) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x)
      (𝓝[>] 0) (𝓝 0)).mul_const a)
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hi : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 :=
    (ge_mem_nhds zero_lt_one : ∀ᶠ x : ℝ in 𝓝 0, x ≤ 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hu,hv,hw⟩ := (hp.and (hi.and ((hf.eventually (ge_mem_nhds zero_lt_one)).and
    (hf.eventually (ge_mem_nhds (sub_pos.mpr hr)))))).exists
  exact ⟨t,ht,hu,hv,by linarith⟩

end
end Linnik2.Finch.Chicory
end

/- ChicoryRules -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

lemma Fare.rule (N : ℕ) [NeZero N] : Rule (Fare (N:=N)) := by
  constructor
  · exact fun h h' => Orbit.Binary.Price.relax h h'
  · intro c
    simpa only [Fare,Complex.norm_real,Real.norm_eq_abs] using Orbit.Binary.Price.constant (X:=N) (c:ℂ)
  · intro F G r s hf hg
    simp only [Fare,Complex.ofReal_add]
    exact Orbit.Binary.Price.add hf hg
  intro F G r s hf hg
  simp only [Fare,Complex.ofReal_mul]
  exact Orbit.Binary.Price.mul hf hg

lemma Tariff.rule (S T : Set (ZMod N)) : Rule (Tariff S T) := by
  constructor
  · exact fun h h' => Azalea.Strong.le h h'
  · intro c
    have h := (Azalea.strong_seal (Finch.unit S T)).scale (c:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,mul_one] at h
    unfold Tariff
    convert h using 1
    funext x y
    simp [shifted]
  · intro F G r s hf hg
    unfold Tariff
    convert Azalea.Strong.add hf hg using 1
    funext x y
    simp [shifted]
  intro F G r s hf hg
  unfold Tariff
  convert Azalea.Strong.times hf hg using 1
  funext x y
  simp [shifted]

omit [NeZero D] in
lemma tip_fare (hp : Aligned p) (i : Fin D) : Fare (fun x : ZMod N => tip (p i) (pulse N D x i)) 1 := by
  have hu := Orbit.Binary.Price.constant (X:=N) (conj (p i).1)
  rw [Complex.norm_conj,(hp i).1] at hu
  have hh := hu.mul (Orbit.Binary.Price.symbol (ray N D (1*2^i.val))).conjugate
  have hj : Fare (fun x => tip (p i) (pulse N D x i)) 1 := by
    simpa only [Fare,pulse,tip,one_mul] using hh.real
  exact hj

omit [NeZero D] in
lemma vote_fare (hp : Aligned p) (i : Fin D) : Fare (fun x : ZMod N => vote (p i) (pulse N D x i)) 1 := by
  have hj := tip_fare (N:=N) hp i
  have h₁ : 0 ≤ 0+4*(p i).2 := by linarith only [(hp i).2.1]
  have h₂ : 0 ≤ 2*(1-(p i).2^2) := by nlinarith only [(hp i).2.1,(hp i).2.2]
  have R := Fare.rule N
  simp only [vote,div_eq_mul_inv]
  exact R.mono (R.mul (R.add (R.mul (R.nn h₁) hj) (R.nn h₂))
    (R.nn (by norm_num : (0:ℝ) ≤ 4⁻¹))) (by nlinarith only [sq_nonneg (1-(p i).2)])

lemma score_fare (hp : Aligned p) : Fare (score (N:=N) p) 1 := by
  have R := Fare.rule N
  let r := fun i => (p i).2
  have hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1 := fun i => (hp i).2
  have hw := R.sum (f:=fun i x => filterShape.slope r i * tip (p i) (pulse N D x i))
    (v:=filterShape.slope r) univ (fun i _ => by
      simpa only [mul_one] using R.mul (R.nn (filterShape.slope_nn hr i)) (tip_fare hp i))
  have hm := R.mul (R.nn (by positivity : 0 ≤ (Fintype.card (Fin D):ℝ)⁻¹)) hw
  change Fare (fun x : ZMod N => filterShape.value p (pulse N D x)) 1
  simp only [Pattern.ruler_value,Pattern.ruler]
  refine R.mono (R.add (R.nn (filterShape.intercept_nn hr)) ?_) (filterShape.line_total r)
  simpa only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using hm

end
end Linnik2.Finch.Chicory
end

/- ChicoryDial -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def arc (p : Fin D → Note) (t : ℝ) (n : ℕ) (z : ZMod N) :=
  affine t (score p z) ^ n

def dial (W : Finset (Fin D → Note)) (t : ℝ) (n : ℕ) (z : ZMod N) :=
  𝔼 p : W, (arc p.val t n z + arc p.val t n (-z)) * (1/2)

omit [NeZero D] in
lemma dial_neg (W : Finset (Fin D → Note)) (t : ℝ) (n : ℕ) (z : ZMod N) :
    dial W t n (-z) = dial W t n z := by simp only [dial,neg_neg,add_comm]

omit [NeZero D] in
lemma Rule.dial {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J') (hw : Grid D W u v)
    (h : ∀ p : Fin D → Note, Aligned p → J' (fun z => Chicory.affine t (score p z)) r) (n : ℕ) :
    J' (Chicory.dial W t n) (r^n) := by
  let : Nonempty W := hw.ne.to_subtype
  unfold Chicory.dial
  apply j.avg
  intro p
  have hp := hw.ok p.val p.property
  have he := j.mul (j.add (j.pow (h _ hp) n) (j.pow (h _ hp.flip) n))
    (j.nn (by norm_num : (0:ℝ) ≤ 1/2))
  rw [show (r^n+r^n)*(1/2) = r^n by ring] at he
  simp only [arc,score_neg]
  exact he

lemma arc_ok (hp : Aligned p) (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) (z : ZMod N) :
    arc p t n z ∈ Set.Icc (0:ℝ) 1 := by
  have h := affine_mem ht hu (hp.abs z)
  exact ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩

lemma dial_ok (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) (z : ZMod N) :
    dial W t n z ∈ Set.Icc (0:ℝ) 1 := by
  let : Nonempty W := hw.ne.to_subtype
  have he (p : W) : (arc p.val t n z + arc p.val t n (-z)) * (1/2) ∈ Set.Icc (0:ℝ) 1 := by
    have h₁ := arc_ok (hw.ok p.val p.property) ht hu n z
    have h₂ := arc_ok (hw.ok p.val p.property) ht hu n (-z)
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  exact ⟨expect_nonneg fun p _ => (he p).1,expect_le univ_nonempty fun p _ => (he p).2⟩

lemma dial_fee (hw : Grid D W u v) (ht : 0 < t) (n : ℕ) :
    Fare (dial (N:=N) W t n) 1 := by
  simpa only [one_pow] using (Fare.rule N).dial hw
    (fun _ hp => (Fare.rule N).affine (score_fare hp) ht.le) n

end
end Linnik2.Finch.Chicory
end

/- ChicoryGap -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

lemma jump {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (ha : 0 < a) :
    ∃ n : ℕ, x^n < y^n/a := by
  have hy := hx.trans_lt hxy
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hy.le)
    ((div_lt_one hy).mpr hxy)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/a))).exists
  rw [div_pow,div_lt_iff₀ (by positivity),one_div,inv_mul_eq_div] at hn
  exact ⟨n,hn⟩

lemma dial_lower (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1) (h : 0 ≤ u)
    {z : ZMod N} (hz : v ≤ mean D z) (n : ℕ) :
    affine t u ^ n / (2 * Fintype.card W) ≤ dial W t n z := by
  let : Nonempty W := hw.ne.to_subtype
  obtain ⟨p,hp,hz'⟩ := hw.hit z hz
  have h₀ : 0 ≤ affine t u := by unfold affine; positivity
  have hl := pow_le_pow_left₀ h₀ ((affine_inc ht hz').le) n
  have hc (p : W) (x : ZMod N) : 0 ≤ arc p.val t n x :=
    (arc_ok (hw.ok _ p.property) ht hu n x).1
  rw [dial,Fintype.expect_eq_sum_div_card,←div_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ (single_le_sum
    (f:=fun p : W => (arc p.val t n z + arc p.val t n (-z)) * (1/2))
    (fun p _ => mul_nonneg (add_nonneg (hc p z) (hc p (-z))) (by norm_num))
    (mem_univ (⟨p,hp⟩ : W)))) (by positivity)
  simp only [mul_one_div]
  exact div_le_div_of_nonneg_right (hl.trans (le_add_of_nonneg_right (hc ⟨p,hp⟩ _))) (by norm_num)

lemma dial_upper (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1)
    {z : ZMod N} (hz : mean D z ≤ r) (n : ℕ) :
    dial W t n z ≤ affine t r ^ n := by
  let : Nonempty W := hw.ne.to_subtype
  have he (p : W) (x : ZMod N) (hx : mean D x ≤ r) :
      arc p.val t n x ≤ affine t r ^ n := by
    have hh := hw.ok _ p.property
    exact pow_le_pow_left₀ (affine_mem ht hu (hh.abs x)).1
      ((affine_inc ht).monotone ((le_of_abs_le (hh.score_le x)).trans hx)) _
  refine expect_le univ_nonempty fun i _ => ?_
  linarith only [he i z hz,he i (-z) (by rwa [mean_neg])]

end
end Linnik2.Finch.Chicory
end

/- ChicoryShift -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def center (w x : ℝ) := (0.468 - w * (1/4)) + x*(1/4)

lemma center_inc (w : ℝ) : StrictMono (center w) := by
  intro x y h
  unfold center
  linarith only [h]

lemma center_ok (hw : w ∈ Set.Icc (0:ℝ) 1) (hx : u ∈ Set.Icc (0:ℝ) 1) :
    center w u ∈ Set.Icc (0:ℝ) 1 := by
  unfold center
  constructor <;> linarith only [hw.1,hw.2,hx.1,hx.2]

lemma center_self (w : ℝ) : center w w = 0.468 := by unfold center; ring

omit [NeZero N] in
lemma Rule.center {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J')
    (hw : w ≤ 1) (h : J' F u) :
    J' (fun x => Chicory.center w (F x)) (Chicory.center w u) := by
  exact j.add (j.nn (by linarith : 0 ≤ 0.468-w*(1/4))) (j.mul h
    (j.nn (by norm_num : (0:ℝ) ≤ 1/4)))

def peak (W : Finset (Fin D → Note)) (t u : ℝ) (n : ℕ) :=
  affine t u ^ n / (2 * Fintype.card W)

omit [NeZero D] in
lemma peak_ok (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1)
    (hx : u ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    peak W t u n ∈ Set.Icc (0:ℝ) 1 := by
  let : Nonempty W := hw.ne.to_subtype
  have ha := affine_mem ht hu (show |u| ≤ 1 by rw [abs_of_nonneg hx.1]; exact hx.2)
  refine ⟨div_nonneg (pow_nonneg ha.1 _) (by positivity),?_⟩
  apply (div_le_self (pow_nonneg ha.1 _) ?_).trans (pow_le_one₀ ha.1 ha.2)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr Fintype.card_pos)

omit [NeZero D] in
lemma pick_peak (hw : Grid D W u v) (ht : 0 < t) (hr : 0 ≤ r) (hu : r < u) :
    ∃ n, affine t r ^ n < peak W t u n := by
  let : Nonempty W := hw.ne.to_subtype
  exact jump (by unfold affine; positivity) (affine_inc ht hu) (by positivity)

end
end Linnik2.Finch.Chicory
end

end

/- ChicoryBook1 -/
section
/- ChicoryWindow -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

structure Window (D : ℕ) (r s : ℝ) where
  view : ∀ (N : ℕ) [NeZero N], ZMod N → ℝ
  level : ℝ
  lt : 0.468 < level
  le : level ≤ 1
  safe : ∀ {N : ℕ} [NeZero N] (x : ZMod N), view N x ∈ Set.Icc (0:ℝ) 1
  fee : ∀ (N : ℕ) [NeZero N], Fare (view N) 1
  symm : ∀ {N : ℕ} [NeZero N] (x : ZMod N), view N (-x) = view N x
  low : ∀ {N : ℕ} [NeZero N] (x : ZMod N), mean D x ≤ r → view N x ≤ 0.468
  high : ∀ {N : ℕ} [NeZero N] (x : ZMod N), s ≤ mean D x → level ≤ view N x

lemma window (D : ℕ) [NeZero D] (ht : 0 < t) (hu : t ≤ 1)
    (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1) :
    ∃ B : Window D r s, ∀ {N : ℕ} [NeZero N] (S T : Set (ZMod N)),
      (∀ p : Fin D → Note, Aligned p →
        Tariff S T (fun z => affine t (score p z)) (affine t r)) →
      Tariff S T (B.view N) 0.468 := by
  obtain ⟨u,hru,hus⟩ := exists_between hs
  obtain ⟨W,hW⟩ := find_grid D hus
  obtain ⟨n,hn⟩ := pick_peak hW ht hr hru
  let w := affine t r ^ n
  have hm := affine_mem ht hu (show |r| ≤ 1 by rw [abs_of_nonneg hr]; exact hs.le.trans hv)
  have hw : w ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg hm.1 _,pow_le_one₀ hm.1 hm.2⟩
  have h₁ : 0.468 < center w (peak W t u n) :=
    (center_self w).symm.trans_lt (center_inc w hn)
  have h₂ := peak_ok hW ht hu ⟨hr.trans hru.le,hus.le.trans hv⟩ n
  refine ⟨⟨fun _ _ x => center w (dial W t n x),_,h₁,(center_ok hw h₂).2,
    fun x => center_ok hw (dial_ok hW ht hu n x),?_,?_,?_,?_⟩,?_⟩
  · intro N _
    exact (Fare.rule N).mono ((Fare.rule N).center hw.2 (dial_fee hW ht n))
      (center_ok hw (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).2
  · intro N _ x
    exact congrArg (center w) (dial_neg W t n x)
  · intro N _ x hx
    exact ((center_inc w).monotone (dial_upper hW ht hu hx n)).trans_eq (center_self w)
  · intro N _ x hx
    exact (center_inc w).monotone (dial_lower hW ht hu (hr.trans hru.le) hx n)
  intro N _ S T h
  have h' := (Tariff.rule S T).center hw.2 ((Tariff.rule S T).dial hW h n)
  rw [center_self] at h'
  exact h'

end
end Linnik2.Finch.Chicory
end

/- ChicoryShield -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def dim (N D m : ℕ) [NeZero N] (δ : ℝ) := {x : ZMod N | Quiet D m δ x}
def spot (N : ℕ) [NeZero N] (p : Fin D → Note) (l : ℝ) := {x : ZMod N | l ≤ score p x}
def hot (N D : ℕ) [NeZero N] (h : ℝ) := {x : ZMod N | h ≤ mean D x}

def Shield (B : Window D r s) (h : ℝ) :=
  ∃ m : ℕ, ∃ δ l : ℝ, ∃ W, 0 < δ ∧ Grid D W l h ∧
    ∀ (N : ℕ) [NeZero N] [NeZero (span D N)], 2/((span D N*D:ℕ):ℝ) ≤ δ →
    ∀ p ∈ W, Tariff (dim N D m δ) (spot N p l) (B.view N) 0.468

lemma any_window (D : ℕ) [NeZero D] (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1) :
    Nonempty (Window D r s) := by
  obtain ⟨B,_⟩ := window D zero_lt_one le_rfl hr hs hv
  exact ⟨B⟩

lemma shield (D : ℕ) [NeZero D] (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1)
    (hh : h ≤ 1) (hgap : ζ₀ < r+h) : ∃ B : Window D r s, Shield B h := by
  let c := (ζ₀:ℝ)
  obtain ⟨l,hl,hL⟩ := exists_between (by unfold c; linarith : c-r < h)
  obtain ⟨W,hW⟩ := find_grid D hL
  obtain ⟨m,δ,hδ,a,ha⟩ := Dahlia.Chosen.joint
  obtain ⟨t,ht,hu,he,ht'⟩ := short_time (2*(a+1)) (by linarith : c-l < r)
  obtain ⟨B,hB⟩ := window D ht hu hr hs hv
  refine ⟨B,m*2^D,δ,l,W,hδ,hW,?_⟩
  intro N _ _ hn p hp
  apply hB
  intro q hq
  exact small_tariff (slope (ha _ _ p q (hW.ok _ hp) hq hn (fun _ hx => hx))
    (hW.ok _ hp) (hL.le.trans hh) (fun _ hy => hy)) ht he ht'

end
end Linnik2.Finch.Chicory
end

/- ChicoryCover -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter Cairn
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I U : Type} [Fintype I] {S T : Set I} {K : I → I → ℂ} {q : ℝ}

def chunk (f : I → U) (a : U) (h : I → ℂ) : I → ℂ :=
  fun i => if f i = a then h i else 0

lemma chunk_le (f : I → U) (a : U) (h : I → ℂ) :
    ell (chunk f a h) ≤ ell h := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun i _ => ?_
  unfold chunk
  split
  · exact le_rfl
  simp

lemma split_hit {E : Finset U} {f : I → U} (he : ∀ i, f i ∈ E)
    (K : I → I → ℂ) (w h : I → ℂ) :
    hit K w h = ∑ a ∈ E, hit K w (chunk f a h) := by
  unfold hit
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←mul_sum]
  simp only [chunk,sum_ite_eq,ite_eq_left (he j)]

lemma cover {E : Finset U} {U₀ : U → Set I} (he : E.Nonempty)
    (hc : ∀ i ∈ T, ∃ a ∈ E, i ∈ U₀ a)
    (hb : ∀ a ∈ E, Bound S (U₀ a) K q) (hq : 0 ≤ q) :
    Bound S T K (E.card*q) := by
  have hh (i : I) : ∃ a ∈ E, i ∈ T → i ∈ U₀ a := by
    by_cases hi : i ∈ T
    · obtain ⟨a,ha,h⟩ := hc i hi
      exact ⟨a,ha,fun _ => h⟩
    obtain ⟨a,ha⟩ := he
    exact ⟨a,ha,fun ht => (hi ht).elim⟩
  choose f hf hg using hh
  intro w h hw ht
  rw [split_hit hf]
  refine (norm_sum_le _ _).trans ?_
  have ha (a : U) (he' : a ∈ E) : ‖hit K w (chunk f a h)‖ ≤ q*ell w*ell h := by
    have hh' : On (U₀ a) (chunk f a h) := by
      intro i hi
      unfold chunk at hi
      split at hi
      · subst a
        exact hg i (ht _ hi)
      exact (hi rfl).elim
    exact (hb a he' _ _ hw hh').trans (mul_le_mul_of_nonneg_left
      (chunk_le ..) (mul_nonneg hq (ell_nn _)))
  refine (sum_le_sum ha).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end
end Linnik2.Finch.Chicory
end

end

/- CardoonBook0 -/
section
/- CardoonInvert -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}

def Sym (F : ZMod N → ℝ) := ∀ x, F (-x) = F x

def raw (F f : ZMod N → ℝ) (x : ZMod N) :=
  ∑ y, ((F y:ℂ)*coeff f y)*stdAddChar (-(y*x))

def act (F f : ZMod N → ℝ) (x : ZMod N) := (raw F f x).re

lemma conjugate_coeff (f : ZMod N → ℝ) (x : ZMod N) : coeff f (-x) = conj (coeff f x) := by
  simp only [coeff,map_div₀,map_sum,map_mul,Complex.conj_ofReal,map_natCast,neg_mul,char_neg]

lemma conj_raw (hF : Sym F) (f : ZMod N → ℝ) (x : ZMod N) :
    conj (raw F f x) = raw F f x := by
  rw [raw,map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun y => ?_
  simp only [Equiv.neg_apply,hF y,conjugate_coeff,neg_mul,neg_neg,
    char_neg,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]

lemma act_cast (hF : Sym F) (f : ZMod N → ℝ) (x : ZMod N) :
    (act F f x : ℂ) = raw F f x := by
  rw [act,Complex.re_eq_add_conj,conj_raw hF]
  ring

lemma coeff_act (hF : Sym F) (f : ZMod N → ℝ) (y : ZMod N) :
    coeff (act F f) y = (F y:ℂ)*coeff f y := by
  rw [coeff]
  simp only [act_cast hF,raw,sum_mul,mul_assoc,←AddChar.map_add_eq_mul,
    neg_add_eq_sub,←sub_mul]
  rw [sum_comm]
  simp only [←mul_sum, mul_comm (y - _) _, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card,
    sub_eq_zero, apply_ite Nat.cast, Nat.cast_zero, mul_ite, mul_zero, sum_ite_eq,
    mem_univ, ite_true]
  rw [←mul_assoc]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne N : (N:ℂ) ≠ 0)

lemma ext_coeff (h : ∀ y, coeff f y = coeff g y) : f = g := by
  funext x
  exact Complex.ofReal_injective (by rw [←Spectral.inverse,←Spectral.inverse]; simp only [h])

end
end Linnik2.Finch.Cardoon
end

/- CardoonTest -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}

def applyPoly (p : ScreenOp) (F : ZMod N → ℝ) (x : ZMod N) := p.poly (F x)

omit [NeZero N] in
lemma run {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J') (hf : J' F r) (p : ScreenOp) :
    J' (applyPoly p F) (p.expense r) := by
  induction p with
  | unchanged => exact j.nn zero_le_one
  | move => exact hf
  | diff p q hp hq => exact j.sub hp hq
  | seq p q hp hq => exact j.mul hp hq

omit [NeZero N] in
lemma Sym.run (hF : Sym F) (p : ScreenOp) : Sym (applyPoly p F) :=
  fun x => congrArg p.poly (hF x)

lemma through (hf : Tariff S T F a) (hF : Sym F) (hg : g ∈ Cube (ZMod N) 1) :
    Bound S T (kernel (act F g)) a := by
  have he : Admits S T (shifted F) a := by
    intro I J _ _ u v hu hv z q hq hh
    exact Azalea.Strong.admits hf u v hu hv z q hq hh
  have hh (x : ZMod N) : ‖(g x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact cube.mp hg x
  have hu := he.bound hh
  have ht : kernel (act F g) =
      fun x y => shifted F x y * tone (fun x => (g x:ℂ)) (x-y) := by
    funext x y
    rw [kernel,coeff_act hF,shifted,tone,coeff,expect_eq_sum_div_card,card_univ,ZMod.card]
  rw [ht]
  exact hu

end
end Linnik2.Finch.Cardoon
end

/- CardoonScaled -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}

open Marina
variable {b₀ k : ℕ}

lemma act_comm (hF : Sym F) (f : ZMod N → ℝ) (a : I → ZMod N) :
    act F (shift a f) = shift a (act F f) := by
  apply ext_coeff
  intro y
  rw [coeff_act hF,coeff_shift,coeff_shift,coeff_act hF,mul_left_comm]

lemma act_sub (hF : Sym F) (hG : Sym G) (f : ZMod N → ℝ) :
    act (F-G) f = act F f - act G f := by
  have he : Sym (F-G) := fun x => by simp only [Pi.sub_apply,hF x,hG x]
  apply ext_coeff
  intro y
  rw [coeff_act he,coeff_sub,coeff_act hF,coeff_act hG,Pi.sub_apply,Complex.ofReal_sub,sub_mul]

lemma act_bound (hf : f ∈ Cube (ZMod N) 1) (h : Fare F a) : act F f ∈ Cube (ZMod N) a := by
  have hl : Orbit.Binary.Level (coeff f) 1 := by
    intro x
    have hu := Spectral.inverse f (-x)
    simp only [mul_neg,neg_neg] at hu
    rw [hu,Complex.norm_real,Real.norm_eq_abs]
    exact cube.mp hf _
  have hh := Orbit.Binary.Price.act h zero_le_one hl
  refine cube.mpr fun x => (Complex.abs_re_le_norm _).trans ?_
  have ht := hh (-x)
  simpa only [raw,mul_neg,mul_one] using ht

lemma scaled (hf : f ∈ row Unit N D k b₀) (hF : Sym F) (h : Fare F a)
    (hs : a ≤ r) (hr : 0 < r) : Scaled N D k b₀ r (act F f) := by
  obtain ⟨c,ha,hb,g,hg,rfl⟩ := read_unit hf
  have hh : r⁻¹ • act F g ∈ Cube (ZMod N) 1 := by
    refine cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact (cube.mp (act_bound hg h) x).trans hs
  refine ⟨_,row_unit ha hb hh,?_⟩
  rw [act_comm hF]
  change _ = r • shift (multiSteps N D c) (r⁻¹ • act F g)
  rw [Linnik2.linear_smul,smul_inv_smul₀ hr.ne']

end
end Linnik2.Finch.Cardoon
end

/- CardoonStage -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}

open ScreenOp

structure Stage (D : ℕ) (r s : ℝ) where
  glass : Chicory.Window D r s
  op : ScreenOp
  fits : Fits op 0.468 glass.level 0.1

namespace Stage

variable {p : Stage D r s} {i : ℕ}

lemma make (B₀ : Chicory.Window D r s) : ∃ p : Stage D r s, p.glass = B₀ := by
  obtain ⟨p,hp⟩ := seed le_rfl B₀.lt B₀.le
  exact ⟨⟨B₀,p,hp⟩,rfl⟩

def film (p : Stage D r s) (i N : ℕ) [NeZero N] :=
  applyPoly (p.op.polish i) (p.glass.view N)

def expense (p : Stage D r s) (i : ℕ) := (p.op.polish i).expense 1

lemma pos (p : Stage D r s) (i : ℕ) : 0 < p.expense i := expense_pos _ zero_lt_one

lemma fee (p : Stage D r s) (i N : ℕ) [NeZero N] : Fare (p.film i N) (p.expense i) :=
  run (Fare.rule N) (p.glass.fee N) _

lemma symm (p : Stage D r s) (i N : ℕ) [NeZero N] : Sym (p.film i N) :=
  Sym.run (fun x => p.glass.symm x) _

lemma safe (p : Stage D r s) (i : ℕ) (x : ZMod N) : p.film i N x ∈ Set.Icc (0:ℝ) 1 :=
  (p.fits.polished i).safe _ (p.glass.safe x)

lemma low (p : Stage D r s) (i : ℕ) (x : ZMod N) (hx : mean D x ≤ r) :
    p.film i N x ≤ lowFee i :=
  ((p.fits.polished i).low _ (p.glass.safe x) (p.glass.low x hx)).trans (rate_under _)

lemma high (p : Stage D r s) (i : ℕ) (x : ZMod N) (hx : s ≤ mean D x) :
    1 - p.film i N x ≤ lowFee i :=
  ((p.fits.polished i).high _ (p.glass.safe x) (p.glass.high x hx)).trans (rate_under _)

lemma reduced (p : Stage D r s) (i : ℕ) (h : Tariff S T (p.glass.view N) 0.468) :
    Tariff S T (p.film i N) (lowFee i) :=
  (Tariff.rule S T).mono (run (Tariff.rule S T) h (p.op.polish i))
    ((p.fits.polished i).fee.trans (rate_under _))

end Stage

end
end Linnik2.Finch.Cardoon
end

/- CardoonCover -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}

def Contract (p : Stage D r s) (h : ℝ) :=
  ∃ m : ℕ, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (N : ℕ) [NeZero N] [NeZero (span D N)], 2/((span D N*D:ℕ):ℝ) ≤ δ →
    ∀ (i : ℕ) (f : ZMod N → ℝ), f ∈ Cube (ZMod N) 1 →
       Bound (dim N D m δ) (hot N D h) (kernel (act (p.film i N) f)) (C*lowFee i)

lemma contract_of_shield (hp : Shield p.glass h) : Contract p h := by
  obtain ⟨m,δ,l,W,hδ,hw,hf⟩ := hp
  refine ⟨m,δ,↑W.card,hδ,Nat.cast_pos.mpr (card_pos.mpr hw.ne),?_⟩
  intro N _ _ he i f hf'
  apply Chicory.cover (U₀:=fun a => spot N a l) hw.ne _ _ (lowFee_pos _).le
  · intro y hy
    obtain ⟨a,ha,ht⟩ := hw.hit y hy
    exact ⟨a,ha,ht.le⟩
  intro a ha
  exact through (p.reduced _ (hf N he a ha)) (p.symm i N) hf'

lemma make_contract (D : ℕ) [NeZero D] (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1)
    (hh : h ≤ 1) (hgap : ζ₀ < r+h) :
    ∃ p : Stage D r s, Contract p h := by
  obtain ⟨B,hB⟩ := shield D hr hs hv hh hgap
  obtain ⟨p,hp⟩ := Stage.make B
  exact ⟨p,contract_of_shield (hp.symm ▸ hB)⟩

lemma stage_exists (D : ℕ) [NeZero D] (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1) :
    Nonempty (Stage D r s) := by
  obtain ⟨B⟩ := any_window D hr hs hv
  exact (Stage.make B).nonempty

end
end Linnik2.Finch.Cardoon
end

/- CardoonSift -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}

def Sift (N D k b₀ i H : ℕ) [NeZero N] (δ : ℝ) (z : ZMod N → ℝ) (B : ℝ) :=
  ∃ w : ZMod N → ℂ, On (dim N D H δ) w ∧ ell w ≤ B*i ∧
    ∀ f g, Scaled N D k b₀ (2^i) f → Scaled N D k b₀ (2^i) g →
      |pair z (f*g)| ≤ ‖report w (f*g)‖ + 2*(2:ℝ)⁻¹^i

theorem sifted (P₀ : Acorn.Net) (hd : 0 < D) (hk : Depth (k+1)) (b₀ H : ℕ)
    (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], Sift (wheel n.factorial*N) D (k+1) b₀ t H δ
        (P₀.wide n N-omegaW n.factorial) B := by
  obtain ⟨B,hB,hh⟩ := acorn_screened (I:=Bool × Unit) P₀ P₀.four hd hk.1 hk.2.2 b₀ H
    (lt_min hδ zero_lt_one) (min_le_right ..)
  refine ⟨Real.sqrt B*3,by positivity,?_⟩
  filter_upwards [(dilation (by decide : 0 < 3)).eventually hh] with t ht
  filter_upwards [ht] with n hn
  filter_upwards [hn] with N hN
  intro _
  obtain ⟨w,hw,hl,he⟩ := hN
  refine ⟨w,fun x hx j hj => (hl x hx j hj).trans (min_le_left ..),?_,
    fun _ _ => seal_pair he⟩
  refine (Real.sqrt_le_sqrt hw).trans_eq ?_
  rw [Real.sqrt_mul hB.le,Real.sqrt_sq (by positivity)]
  push_cast
  ring

lemma drape_dim (hw : On (dim N D H δ) φ) (hd : W ∣ wheel D) (hχ : Invariant W χ) :
    On (dim N D H δ) (drape χ φ) := by
  intro y hy
  by_contra he
  apply hy
  rw [drape]
  suffices h : (∑ x, coeff χ (x-y) * conj (φ x)) = 0 by rw [h,map_zero]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : φ x = 0
  · rw [hx,map_zero,mul_zero]
  have hz : (W:ZMod N)*(x-y) ≠ 0 := by
    intro hu
    apply he
    intro a ha
    have hj := Orbit.symb_twist hd (Orbit.mem_ann.mpr hu) a x
    rw [sub_sub_cancel] at hj
    exact hj.le.trans (hw x hx a ha)
  rw [Orbit.vanish χ W hz (fun x => by simpa using hχ x 1),zero_mul]

lemma Sift.mask (hz : Sift N D k b₀ i H δ z C₂) (hd : W ∣ wheel D)
    (hχ : Invariant W χ) (hc : χ ∈ Cube (ZMod N) 1) : Sift N D k b₀ i H δ (χ*z) C₂ := by
  obtain ⟨u,hu,hb,he⟩ := hz
  refine ⟨_,drape_dim hu hd hχ,(drape_ell hc _).trans hb,?_⟩
  intro f g hf hg
  have hh := he _ _ (hf.mask hd hχ hc) hg
  rw [mul_assoc χ f g,drape_report] at hh
  rw [show pair (χ*z) (f*g) = pair z (χ*(f*g)) from
    expect_congr rfl fun x _ => by simp only [Pi.mul_apply];ring]
  exact hh

end
end Linnik2.Finch.Cardoon
end

/- CardoonSlice -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}

lemma slice (hf : size f ≤ 1) (hF : Sym F) (ha : 0 ≤ a)
    (he : ∀ x ∈ T, |F x| ≤ a) :
    ell (side T (coeff (act F f))) ≤ a := by
  apply le_of_sq_le_sq _ ha
  rw [ell_sq]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg a) hf)
  rw [parseval_size,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ T
  · rw [side,ite_eq_left hx,coeff_act hF,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (he x hx) 2) (sq_nonneg _)
  rw [side,ite_eq_right hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

lemma small (hf : size f ≤ 1) (hF : Sym F) (ha : 0 ≤ a)
    (he : ∀ x, |F x| ≤ a) : size (act F f) ≤ a^2 := by
  have hu := slice (T:=Set.univ) hf hF ha (fun x _ => he x)
  rw [show side Set.univ (coeff (act F f)) = coeff (act F f) from
    funext fun _ => ite_eq_left (Set.mem_univ _),ell_coeff] at hu
  exact (Real.sqrt_le_iff.mp hu).2

lemma cut_report {E : ZMod N → ℝ} (hp : g ∈ Cube (ZMod N) (p.expense i))
    (he : Sym E) (hf : size f ≤ 1)
    (h₁ : ∀ x, |E x| ≤ 1) (h₂ : ∀ x ∈ Tᶜ, |E x| ≤ lowFee (2*i))
    (hc : Bound S T (kernel g) (C₃*lowFee i)) (hC : 0 ≤ C₃)
    (hw : On S φ) (ha : p.expense i * lowFee (2*i) ≤ lowFee i) :
    ‖report φ (g * act E f)‖ ≤ (C₃+1)*ell φ*lowFee i := by
  let Ψ := fun x => conj (φ x)
  have hΨ : On S Ψ := fun x hx => hw x (fun h => hx (by simp [Ψ,h]))
  have hw' : ell Ψ = ell φ := ell_conj φ
  let G := coeff (act E f)
  have ht : ell (side T G) ≤ 1 := slice hf he zero_le_one (fun x _ => h₁ x)
  have hl : ell (side Tᶜ G) ≤ lowFee (2*i) := slice hf he (lowFee_pos _).le h₂
  have hu := hc Ψ _ hΨ (side_on T G)
  have hv := base_scaled hp (p.pos i) Ψ _ hΨ (side_on Tᶜ G)
  rw [as_hit,hit_split _ _ _ T]
  refine (norm_add_le ..).trans ((add_le_add hu hv).trans ?_)
  rw [hw']
  have hn := ell_nn φ
  have hh := mul_le_mul_of_nonneg_left hl (mul_nonneg (p.pos i).le hn)
  have ha₁ := mul_nonneg (mul_nonneg hC (lowFee_pos i).le) hn
  linarith only [mul_le_of_le_one_right ha₁ ht,hh,mul_le_mul_of_nonneg_left ha hn]

end
end Linnik2.Finch.Cardoon
end

end

/- CardoonBook1 -/
section
/- CardoonInset -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}
variable {e : Stage D h t}

def inside (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :=
  e.film (2*i) N * q'.film i N

def outside (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :=
  q'.film i N - inside q' e i N

lemma inside_symm (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :
    Sym (inside q' e i N) := by
  intro x
  rw [inside,Pi.mul_apply,Pi.mul_apply,e.symm _ _,q'.symm _ _]

lemma outside_symm (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :
    Sym (outside q' e i N) := by
  intro x
  rw [outside,Pi.sub_apply,Pi.sub_apply,inside_symm _ _ _ _,q'.symm _ _]

lemma inside_fare (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :
    Fare (inside q' e i N) ((q'.op.inset e.op i).expense 1) :=
  (Fare.rule N).mul (e.fee _ _) (q'.fee _ _)

lemma outside_fare (q' : Stage D t u) (e : Stage D h t) (i N : ℕ) [NeZero N] :
    Fare (outside q' e i N) ((q'.op.rest e.op i).expense 1) :=
  (Fare.rule N).sub (q'.fee _ _) (inside_fare _ _ _ _)

lemma inside_safe (q' : Stage D t u) (e : Stage D h t) (i : ℕ) (x : ZMod N) :
    |inside q' e i N x| ≤ 1 := by
  have ha := e.safe (2*i) x
  have hb := q'.safe i x
  rw [inside,Pi.mul_apply,abs_of_nonneg (mul_nonneg ha.1 hb.1)]
  exact (mul_le_of_le_one_right ha.1 hb.2).trans ha.2

lemma inside_low (q' : Stage D t u) (e : Stage D h t) (i : ℕ) (x : ZMod N)
    (hx : x ∈ (hot N D h)ᶜ) : |inside q' e i N x| ≤ lowFee (2*i) := by
  have ha := e.safe (2*i) x
  have hb := q'.safe i x
  rw [inside,Pi.mul_apply,abs_of_nonneg (mul_nonneg ha.1 hb.1)]
  exact (mul_le_of_le_one_right ha.1 hb.2).trans (e.low _ _ (lt_of_not_ge hx).le)

lemma outside_safe (q' : Stage D t u) (e : Stage D h t) (i : ℕ) (x : ZMod N) :
    |outside q' e i N x| ≤ lowFee i := by
  have ha := e.safe (2*i) x
  have hb := q'.safe i x
  rw [outside,Pi.sub_apply,inside,Pi.mul_apply,← one_sub_mul,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hb.1)]
  rcases le_total (mean D x) t with hl|hl
  · exact (mul_le_of_le_one_left hb.1 (sub_le_self _ ha.1)).trans (q'.low _ _ hl)
  exact (mul_le_of_le_one_right (sub_nonneg.mpr ha.2) hb.2).trans
    ((e.high _ _ hl).trans (by
      unfold lowFee
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.pow_le_pow_right (by decide) (by omega))))

end
end Linnik2.Finch.Cardoon
end

/- CardoonPrice -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}
variable {e : Stage D h t}

def Admit (p : Stage D r s) (q' : Stage D t u) (e : Stage D h t) (i : ℕ) :=
  p.expense i * lowFee (2*i) ≤ lowFee i ∧ p.expense i ≤ 2^height i ∧
  (q'.op.rest e.op i).expense 1 ≤ 2^height i

lemma admit_late (p : Stage D r s) (q' : Stage D t u) (e : Stage D h t) :
    ∀ᶠ i : ℕ in atTop, Admit p q' e i := by
  filter_upwards [outer_exp p.op,both_exp p.op p.op,both_exp q'.op e.op] with i h₁ h₂ h₃
  exact ⟨h₁,(price_max p.op p.op i).1.trans h₂,h₃⟩

variable [NeZero (span D N)]

lemma head (hz : Sift N D k b₀ (height i) H δ z C₂) (ha : Admit p q' e i)
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀)
    (hc : Bound (dim N D H δ) (hot N D h) (kernel (act (p.film i N) f)) (C₃*lowFee i))
    (hC : 0 ≤ C₃) :
    |pair z (act (p.film i N) f * act (inside q' e i N) g)| ≤
      (C₃+1)*(C₂*height i)*lowFee i+2*lowFee i := by
  obtain ⟨w,hw,hb,he⟩ := hz
  have h₁ := scaled hf (p.symm _ _) (p.fee _ _) ha.2.1 (by positivity)
  have h₂ := scaled hg (inside_symm _ _ _ _) (inside_fare q' e i N)
    ((price_max ..).2.trans ha.2.2) (by positivity)
  have ht := cut_report (act_bound (row_cap hf) (p.fee i N)) (inside_symm q' e i N)
    (row_size _ hg) (inside_safe q' e i) (inside_low q' e i) hc hC hw ha.1
  refine (he _ _ h₁ h₂).trans (add_le_add (ht.trans ?_)
    (mul_le_mul_of_nonneg_left (height_gap i) (by norm_num)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (lowFee_pos _).le

lemma tail (hz : Tight N D k b₀ (height i) z C₁) (hA : 0 ≤ C₁) (ha : Admit p q' e i)
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀) :
    |pair z (act (p.film i N) f * act (outside q' e i N) g)| ≤
      2*C₁*(height i:ℝ)^2*lowFee i := by
  have h₁ := scaled hf (p.symm _ _) (p.fee _ _) ha.2.1 (by positivity)
  have h₂ := scaled hg (outside_symm q' e i N) (outside_fare q' e i N) ha.2.2 (by positivity)
  refine hz.uniform hA (height_pos _) h₁ h₂ ?_
    (small (row_size _ hg) (outside_symm _ _ _ _) (lowFee_pos _).le (outside_safe q' e i))
    (height_gap i)
  refine (small (row_size _ hf) (p.symm _ _) zero_le_one ?_).trans_eq (one_pow _)
  intro x
  have h₃ := p.safe i x
  rw [abs_of_nonneg h₃.1]
  exact h₃.2

end
end Linnik2.Finch.Cardoon
end

/- CardoonCompare -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}
variable {e : Stage D h t}

theorem compare [NeZero (span D N)]
    (ht : Tight N D k b₀ (height i) z C₁) (hA : 0 ≤ C₁)
    (hz : Sift N D k b₀ (height i) H δ z C₂) (hB : 0 ≤ C₂)
    (ha : Admit p q' e i)
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀)
    (hc : Bound (dim N D H δ) (hot N D h) (kernel (act (p.film i N) f)) (C₃*lowFee i))
    (hC : 0 ≤ C₃) :
    |pair z (act (p.film i N) f * act (q'.film i N) g)| ≤ limitCost C₁ C₂ C₃ i := by
  have he : act (q'.film i N) g = act (inside q' e i N) g + act (outside q' e i N) g := by
    rw [outside,act_sub (q'.symm _ _) (inside_symm _ _ _ _),add_sub_cancel]
  rw [he,mul_add,pair_symm]
  have hsum (u v : ZMod N → ℝ) : pair (u+v) z = pair z u + pair z v := by
    rw [pair_symm]
    simp only [pair,Pi.add_apply,mul_add,expect_add_distrib]
  rw [hsum]
  refine (abs_add_le ..).trans ((add_le_add (head hz ha hf hg hc hC)
    (tail ht hA ha hf hg)).trans ?_)
  have hl : (1:ℝ) ≤ height i := Nat.one_le_cast.mpr (height_pos _)
  have hr : (height i:ℝ) ≤ (height i:ℝ)^2 := by nlinarith only [hl]
  have hm := lowFee_pos i
  unfold limitCost
  linarith only [mul_le_mul_of_nonneg_right hr
    (show 0 ≤ (C₃+1)*C₂*lowFee i by positivity),mul_le_mul_of_nonneg_right (hl.trans hr) hm.le]

end
end Linnik2.Finch.Cardoon
end

/- CardoonTransfer -/
section
namespace Linnik2.Finch.Cardoon
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Chicory.Window D r s}
open ScreenOp Marina
variable {i j k b₀ : ℕ} {p : Stage D r s} {q' : Stage D t u}
open Cubes.AP Cubes.Full Cubes Wheel
variable {z χ : ZMod N → ℝ} {φ : ZMod N → ℂ}
variable {M L W H : ℕ} {C₁ C₂ C₃ : ℝ}
variable {e : Stage D h t}

theorem transfer (P₀ : Acorn.Net) (hd : 0 < D) (hk : Depth (k+1)) (b₀ : ℕ)
    (hp : Contract p h) (hh : 0 ≤ h) (ht : h < t) (hu : t ≤ 1)
    (q' : Stage D t u) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel D) χ →
    ∀ f ∈ row Unit (wheel n.factorial*N) D (k+1) b₀,
    ∀ g ∈ row Unit (wheel n.factorial*N) D (k+1) b₀,
      |pair (χ*(P₀.wide n N-omegaW n.factorial))
        (act (p.film i _) f * act (q'.film i _) g)| ≤ ε := by
  let : NeZero D := ⟨hd.ne'⟩
  obtain ⟨e⟩ := stage_exists D hh ht hu
  obtain ⟨H,δ,C,hδ,hC,hc⟩ := hp
  obtain ⟨A,hA,ha⟩ := tight_acorn P₀ hd hk.2.1 b₀
  obtain ⟨B,hB,hb⟩ := sifted P₀ hd hk b₀ H hδ
  obtain ⟨L,hL⟩ := exists_nat_gt (2/δ)
  filter_upwards [admit_late p q' e,(limitCost_zero A B C).eventually (ge_mem_nhds he),
    height_grows.eventually ha,height_grows.eventually hb] with i hi htime hi₁ hi₂
  filter_upwards [hi₁,hi₂] with n hn₁ hn₂
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn₁,hn₂,hdil.eventually ((span_grows hd).eventually_ge_atTop (L+1))]
    with N h₁ h₂ h₃
  intro _ χ hχ hv f hf g hg
  let : NeZero (span D (wheel n.factorial*N)) := ⟨by omega⟩
  have hm : 2/((span D (wheel n.factorial*N)*D:ℕ):ℝ) ≤ δ := by
    have hv' := Nat.le_mul_of_pos_right (span D (wheel n.factorial*N)) hd
    have hp' : 0 < span D (wheel n.factorial*N)*D := by omega
    rw [div_le_iff₀ (by exact_mod_cast hp' : (0:ℝ) < _),mul_comm]
    exact (div_le_iff₀ hδ).mp (hL.le.trans (Nat.cast_le.mpr (by omega)))
  have hcost := hc _ hm i f (row_cap hf)
  exact (compare (h₁.mask hχ) hA.le (h₂.mask (dvd_refl _) hv hχ) hB.le hi hf hg hcost hC.le).trans htime

end
end Linnik2.Finch.Cardoon
end

end

/- FennelBook0 -/
section
/- FennelStep -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

def stress (x : ℝ) := 4*x*(1-x)

lemma stress_ok (hx : x ∈ Set.Icc (0:ℝ) 1) : stress x ∈ Set.Icc (0:ℝ) 1 := by
  unfold stress
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2),
    by linarith only [sq_nonneg (1-2*x)]⟩

lemma stress_next (hx : x ∈ Set.Icc (0:ℝ) 1) :
    stress (enhance x) ≤ stress x ^ 2 := by
  have he : stress (enhance x) = stress x ^ 2 * ((3+stress x)/4) := by
    unfold stress enhance
    ring
  rw [he]
  exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [(stress_ok hx).2])

lemma jump (hx : x ∈ Set.Icc (0:ℝ) 1) : |enhance x-x| ≤ stress x := by
  rw [show enhance x-x = stress x*((2*x-1)/4) by unfold enhance stress; ring,abs_mul,
      abs_of_nonneg (stress_ok hx).1]
  refine mul_le_of_le_one_right (stress_ok hx).1 (abs_le.mpr ?_)
  constructor <;> linarith only [hx.1,hx.2]

def curve (i : ℕ) (x : ℝ) := (ScreenOp.move.polish i).poly x

lemma curve_next (i : ℕ) (x : ℝ) : curve (i+1) x = enhance (curve i x) := by
  simp only [curve,polish,iterate_succ_apply',boost_poly]

lemma curve_ok (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    curve i x ∈ Set.Icc (0:ℝ) 1 := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [curve_next]; exact enhance_ok ih

lemma curve_stress (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    stress (curve i x) ≤ stress x ^ (2^i) := by
  induction i with
  | zero => rw [pow_zero,pow_one]; exact le_refl (stress x)
  | succ i ih =>
    rw [curve_next,pow_succ (2:ℕ),pow_mul]
    exact (stress_next (curve_ok hx _)).trans
      (pow_le_pow_left₀ (stress_ok (curve_ok hx _)).1 ih 2)

end
end Linnik2.Finch.Fennel
end

/- FennelDamp -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

lemma power_gap (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    n*((1-x)*x^n) ≤ 1 := by
  have hp := sub_nonneg.mpr hx.2
  have he := one_add_mul_le_pow (by linarith only [hp] : -2 ≤ 1-x) n
  have hl := mul_le_mul_of_nonneg_right he (pow_nonneg hx.1 n)
  rw [←mul_pow] at hl
  have ht := pow_le_one₀ (mul_nonneg (by linarith only [hp] : 0 ≤ 1+(1-x)) hx.1)
    (by linarith only [sq_nonneg (1-x)]) (n:=n)
  linarith only [hl,ht,pow_nonneg hx.1 n]

def rate (i : ℕ) := ((2:ℝ)⁻¹^16)^i

lemma rate_pos (i : ℕ) : 0 < rate i := by unfold rate; positivity

lemma damp_gap (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    (1-x)^16*x^(2^(i+4)) ≤ rate i := by
  have hu : (1-x)*x^(2^i) ≤ (2:ℝ)⁻¹^i := by
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm]
    have hl := power_gap hx (2^i)
    push_cast at hl
    exact hl
  rw [pow_add (2:ℕ) i 4,pow_mul,show (2:ℕ)^4 = 16 by norm_num,←mul_pow,rate,
    ←pow_mul,mul_comm 16,pow_mul]
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hx.2) (pow_nonneg hx.1 _)) hu _

def tint (i : ℕ) (x : ℝ) := (1-stress x)^16*curve (i+4) x

lemma tint_safe (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    tint i x ∈ Set.Icc (0:ℝ) 1 := by
  have hs := stress_ok hx
  have hp := sub_nonneg.mpr hs.2
  have hl := curve_ok hx (i+4)
  exact ⟨mul_nonneg (pow_nonneg hp _) hl.1,
    (mul_le_of_le_one_right (pow_nonneg hp _) hl.2).trans
      (pow_le_one₀ hp (sub_le_self _ hs.1))⟩

lemma tint_step (hx : x ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    |tint (i+1) x - tint i x| ≤ rate i := by
  rw [tint,tint,show i+1+4=i+4+1 by omega,curve_next,←mul_sub,abs_mul,
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (stress_ok hx).2) _)]
  exact (mul_le_mul_of_nonneg_left ((jump (curve_ok hx _)).trans (curve_stress hx (i+4)))
    (pow_nonneg (sub_nonneg.mpr (stress_ok hx).2) _)).trans (damp_gap (stress_ok hx) i)

end
end Linnik2.Finch.Fennel
end

/- FennelBand -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

lemma curve_low (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : x ≤ 0.1) (i : ℕ) :
    curve i x ≤ errorAt i := by
  induction i with
  | zero => rw [show errorAt 0 = 0.1 by norm_num [errorAt] ]; exact ha
  | succ i ih =>
    rw [curve_next,error_next]
    exact enhance_small (curve_ok hx _).1 ih

lemma curve_high (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : 1-x ≤ 0.1) (i : ℕ) :
    1-curve i x ≤ errorAt i := by
  induction i with
  | zero => rw [show errorAt 0 = 0.1 by norm_num [errorAt] ]; exact ha
  | succ i ih =>
    rw [curve_next,enhance_flip,error_next]
    exact enhance_small (sub_nonneg.mpr (curve_ok hx _).2) ih

lemma tint_low (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : x ≤ 0.1) (i : ℕ) :
    tint i x ≤ lowFee i := by
  have hs := stress_ok hx
  exact (mul_le_of_le_one_left (curve_ok hx (i+4)).1
    (pow_le_one₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1) (n:=16))).trans
    ((curve_low hx ha _).trans ((rate_under _).trans (lowFee_anti (by omega))))

lemma tint_high (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : 1-x ≤ 0.1) (i : ℕ) :
    1-tint i x ≤ 64*(1-x)+lowFee i := by
  have hs := stress_ok hx
  have hq : stress x ≤ 4*(1-x) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hx.2)
      (sub_nonneg.mpr hx.2)
  have ht := one_add_mul_le_pow (by linarith only [hs.2] : -2 ≤ -stress x) 16
  rw [← sub_eq_add_neg] at ht
  push_cast at ht
  have hl := (curve_high hx ha (i+4)).trans ((rate_under _).trans (lowFee_anti (show i ≤ i+4 by omega)))
  have hc := mul_nonneg (sub_nonneg.mpr
    (pow_le_one₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1) (n:=16)))
    (sub_nonneg.mpr (curve_ok hx (i+4)).2)
  unfold tint
  linarith only [hq,ht,hl,hc]

end
end Linnik2.Finch.Fennel
end

/- FennelCurve -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

lemma curve_growth (hb : 1 ≤ b) (hm : 5*b ≤ 2^m) (i : ℕ) :
    1 ≤ (ScreenOp.move.polish i).expense b ∧
    5*(ScreenOp.move.polish i).expense b ≤ 2^(m*3^i) := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨hb,hm⟩
  | succ i ih =>
    have hh := ih.1
    let d := (ScreenOp.move.polish i).expense b
    have hd : 1 ≤ d := hh
    have he := one_le_pow₀ hd (n:=2)
    rw [polish,iterate_succ_apply',boost_exp,pow_succ (3:ℕ),←mul_assoc m,pow_mul (2:ℝ) _ 3]
    change 1 ≤ d^2*(3+2*d) ∧ 5*(d^2*(3+2*d)) ≤ _
    refine ⟨one_le_mul_of_one_le_of_one_le he (by linarith only [hd]),?_⟩
    refine le_trans ?_ (pow_le_pow_left₀ (by linarith only [hd] : 0 ≤ 5*d) ih.2 3)
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg d),sq_nonneg d]

def coat (i : ℕ) (F : ZMod N → ℝ) := fun x => tint i (F x)

lemma coat_fare (hF : Fare F b) (hb : 1 ≤ b) (hm : 5*b ≤ 2^m) (i : ℕ) :
    Fare (coat i F) (((1+4*b*(1+b))^16)*2^(m*3^(i+4))) := by
  have hh := Fare.rule N
  have ht := hh.mul (hh.mul (hh.nn (by norm_num : (0:ℝ) ≤ 4)) hF)
    (hh.sub (hh.nn zero_le_one) hF)
  have hp := hh.pow (hh.sub (hh.nn zero_le_one) ht) 16
  have hl := curve_growth hb hm (i+4)
  exact hh.mul hp (hh.mono (Cardoon.run hh hF (ScreenOp.move.polish (i+4))) (by
    linarith only [hl.1,hl.2]))

end
end Linnik2.Finch.Fennel
end

/- FennelShape -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half ScreenOp Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}

def charge (i : ℕ) : ℝ := 2^height i

lemma charge_pos (i : ℕ) : 0 < charge i := by unfold charge; positivity

lemma charge_up : Monotone charge := fun _ _ hi =>
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) hi)

lemma charge_late (hb : 1 ≤ b) :
    ∀ᶠ i in atTop, ∀ (N : ℕ) [NeZero N] (F : ZMod N → ℝ),
      Fare F b → Fare (coat i F) (charge i) := by
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (5*b)).exists
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop ((1+4*b*(1+b))^16)).exists
  filter_upwards [ratio (n+m*3^4) (by decide : 0 < 3) (by decide : 3 < 16)] with i hi
  intro N _ F hF
  refine (Fare.rule N).mono (coat_fare hF hb hm i)
    ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
  rw [←pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [add_comm i 4,pow_add,←mul_assoc m]
  rw [add_mul] at hi
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _).trans hi

structure Shape (D : ℕ) (r : ℝ) (i : ℕ) (F : ZMod N → ℝ) : Prop where
  symm : Cardoon.Sym F
  price : Fare F (charge i)
  safe : ∀ x, |F x| ≤ 1
  low : ∀ x, mean D x ≤ r → |F x| ≤ lowFee i

structure Path (D : ℕ) (r : ℝ) (i : ℕ) (p : ℕ → ZMod N → ℝ) : Prop where
  shape : ∀ j, i ≤ j → Shape D r j (p j)
  step : ∀ j, i ≤ j → ∀ x, |p (j+1) x-p j x| ≤ rate j

variable {p q' : ℕ → ZMod N → ℝ}

lemma Path.tail (hp : Path D r i p) (hj : i ≤ j) : Path D r j p :=
  ⟨fun a ha => hp.shape a (hj.trans ha),fun a ha => hp.step a (hj.trans ha)⟩

lemma Path.mul (hp : Path D r i p) (hF : Cardoon.Sym F) (hf : Fare F 1)
    (hs : ∀ x, |F x| ≤ 1) : Path D r i (fun j => F*p j) := by
  constructor
  · intro j hj
    have h := hp.shape j hj
    refine ⟨fun x => by simp only [Pi.mul_apply,hF x,h.symm x],
      (Fare.rule N).mono ((Fare.rule N).mul hf h.price) (one_mul _).le,?_,?_⟩
    · intro x
      rw [Pi.mul_apply,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs x)).trans (h.safe x)
    intro x hx
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs x)).trans (h.low x hx)
  intro j hj x
  rw [Pi.mul_apply,Pi.mul_apply,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hs x)).trans (hp.step j hj x)

end
end Linnik2.Finch.Fennel
end

/- FennelNear -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}

lemma twice (i : ℕ) : charge i + charge i ≤ charge (i+1) ∧
    charge i * charge i ≤ charge (i+1) := by
  have hh := height_pos i
  have he : height (i+1) = height i *16 := pow_succ _ _
  unfold charge
  rw [←two_mul,←pow_succ',←pow_add]
  constructor <;> exact pow_le_pow_right₀ (by norm_num) (by omega)

structure Mild (i : ℕ) (F : ZMod N → ℝ) : Prop where
  symm : Sym F
  price : Fare F (charge i)
  safe : ∀ x, |F x| ≤ 1

lemma Shape.mild (hf : Shape D r i F) (h : i ≤ j) : Mild j F :=
  ⟨hf.symm,(Fare.rule N).mono hf.price (charge_up h),hf.safe⟩

lemma Mild.up (hf : Mild i F) (h : i ≤ j) : Mild j F :=
  ⟨hf.symm,(Fare.rule N).mono hf.price (charge_up h),hf.safe⟩

lemma Mild.mul (hf : Mild i F) (hg : Mild i G) : Mild (i+1) (F*G) := by
  refine ⟨fun x => by simp only [Pi.mul_apply,hf.symm x,hg.symm x],
      (Fare.rule N).mono ((Fare.rule N).mul hf.price hg.price) (twice _).2,fun x => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.safe x)).trans (hg.safe x)

variable [NeZero (span d₀ N)]

lemma charge_right (h : Tight N d₀ k b₀ (height (i+1)) z a) (ha : 0 ≤ a)
    (hf : f ∈ row Unit N d₀ k b₀) (hg : g ∈ row Unit N d₀ k b₀)
    (hF : Mild i F) (hG : Mild i G) (hR : Mild i R) (hδ : (2:ℝ)⁻¹^height (i+1) ≤ δ)
    (he : ∀ x, |G x-R x| ≤ δ) :
    |pair z (act F f * act G g) - pair z (act F f * act R g)| ≤
      2*a*(height (i+1):ℝ)^2*δ := by
  have hs : Sym (G-R) := fun x => by simp only [Pi.sub_apply,hG.symm x,hR.symm x]
  rw [pair_symm z,pair_symm z,←pair_sub,pair_symm,←mul_sub,←act_sub hG.symm hR.symm]
  exact h.uniform ha (height_pos _)
    (scaled hf hF.symm hF.price (charge_up (Nat.le_succ i)) (charge_pos _))
    (scaled hg hs ((Fare.rule N).sub hG.price hR.price) (twice i).1 (charge_pos _))
    ((small (row_size _ hf) hF.symm zero_le_one hF.safe).trans_eq (one_pow _))
    (small (row_size _ hg) hs (le_trans (by positivity) hδ) he) hδ

end
end Linnik2.Finch.Fennel
end

/- FennelWalk -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}

def test (z f g F G : ZMod N → ℝ) := pair z (act F f * act G g)

lemma charge_both [NeZero (span d₀ N)] (h : Tight N d₀ k b₀ (height (i+1)) z a)
    (ha : 0 ≤ a) (hf : f ∈ row Unit N d₀ k b₀) (hg : g ∈ row Unit N d₀ k b₀)
    (hF : Mild i F) (hG : Mild i G) (hP : Mild i P) (hR : Mild i R)
    (hδ : (2:ℝ)⁻¹^height (i+1) ≤ δ)
    (h₁ : ∀ x, |F x-P x| ≤ δ) (h₂ : ∀ x, |G x-R x| ≤ δ) :
    |test z f g F G - test z f g P R| ≤ 4*a*(height (i+1):ℝ)^2*δ := by
  have hm := charge_right h ha hg hf hR hF hP hδ h₁
  rw [mul_comm (act R g),mul_comm (act R g)] at hm
  unfold test
  refine (abs_sub_le _ (pair z (act F f * act R g)) _).trans ?_
  linarith only [charge_right h ha hf hg hF hG hR hδ h₂,hm]

def tailCost (a : ℝ) (i : ℕ) := 8*a*(height (i+2):ℝ)^2*rate i

lemma gap_cost (ha : 0 ≤ a) (i : ℕ) :
    4*a*(height (i+2):ℝ)^2*rate i ≤ tailCost a i - tailCost a (i+1) := by
  have hl : (height (i+1+2):ℝ) = height (i+2)*16 := by
    rw [height,show i+1+2=i+2+1 by omega,pow_succ,Nat.cast_mul,Nat.cast_ofNat,height]
  have ht := mul_nonneg (mul_nonneg ha (sq_nonneg (height (i+2):ℝ))) (rate_pos i).le
  rw [tailCost,tailCost,hl,show rate (i+1)=rate i*((2:ℝ)⁻¹^16) from pow_succ _ _]
  linarith only [ht]

lemma tailCost_tends (a : ℝ) : Tendsto (tailCost a) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (16:ℝ)^2*((2:ℝ)⁻¹^16)) (by norm_num)
  have he (i : ℕ) : tailCost a i =
      8*a*((16:ℝ)^2)^2*((16:ℝ)^2*((2:ℝ)⁻¹^16))^i := by
    simp only [tailCost,height,Nat.cast_pow,Nat.cast_ofNat,rate]
    simp only [pow_add,mul_pow,
      ←pow_mul,show 2*i=i*2 by omega]
    ring
  simp_rw [funext he]
  simpa only [mul_zero] using ht.const_mul (8*a*((16:ℝ)^2)^2)

lemma rate_height (i : ℕ) : (2:ℝ)⁻¹^height (i+2) ≤ rate i := by
  rw [rate,←pow_mul]
  apply pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have hl : i ≤ 16^i := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide) _)
  rw [height,pow_add]
  omega

end
end Linnik2.Finch.Fennel
end

end

/- FennelBook1 -/
section
/- FennelTrail -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}

lemma trail [NeZero (span d₀ N)] (ha : 0 ≤ a) (hi : i ≤ j)
    (h : ∀ l, i ≤ l → l < j → Tight N d₀ k b₀ (height (l+2)) z a)
    (hf : f ∈ row Unit N d₀ k b₀) (hg : g ∈ row Unit N d₀ k b₀)
    (hp : Path D r i p) (hq : Path D s i q') :
    |test z f g (p i) (q' i)-test z f g (p j) (q' j)| ≤ tailCost a i-tailCost a j := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hu := (charge_both (h j hij (Nat.lt_succ_self j)) ha hf hg
      ((hp.shape (j+1) (by omega)).mild le_rfl) ((hq.shape (j+1) (by omega)).mild le_rfl)
      ((hp.shape j hij).mild (Nat.le_succ j)) ((hq.shape j hij).mild (Nat.le_succ j))
      (rate_height j) (hp.step j hij) (hq.step j hij)).trans (gap_cost ha j)
    rw [abs_sub_comm] at hu
    refine (abs_sub_le _ (test z f g (p j) (q' j)) _).trans ?_
    exact (add_le_add (ih (fun l hl hj => h l hl (Nat.lt_succ_of_lt hj))) hu).trans_eq
      (by ring)

end
end Linnik2.Finch.Fennel
end

/- FennelMask -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Cardoon.Stage D r s} {p₁ : Cardoon.Stage D t u}

lemma film_late (p₀ : Cardoon.Stage D r s) :
    ∀ᶠ i : ℕ in atTop, ∀ N [NeZero N], Mild i (p₀.film i N) := by
  filter_upwards [both_exp p₀.op p₀.op] with i hi
  intro N _
  refine ⟨p₀.symm _ _,(Fare.rule N).mono (p₀.fee _ _) ((price_max ..).1.trans hi),fun x => ?_⟩
  rw [abs_of_nonneg (p₀.safe i x).1]
  exact (p₀.safe i x).2

lemma film_hold (p₀ : Cardoon.Stage D r s) (hF : Shape D s i F) (hj : i ≤ j) (x : ZMod N) :
    |F x - (p₀.film j N * F) x| ≤ lowFee i := by
  have hm := p₀.safe j x
  rw [Pi.mul_apply,←one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hm.2)]
  rcases le_total (mean D x) s with h|h
  · exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hm.1)).trans (hF.low x h)
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hm.2) (hF.safe x)).trans
    ((p₀.high j x h).trans (lowFee_anti hj))

lemma coeff_smul (a : ℝ) (f : ZMod N → ℝ) (x : ZMod N) :
    coeff (a • f) x = (a:ℂ)*coeff f x := by
  simp only [coeff,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,←mul_sum,mul_div_assoc]

lemma place (hP : Sym P) (hF : Sym F) (hf : f ∈ row Unit N D k b₀)
    (he : Fare F (charge i)) :
    ∃ g ∈ row Unit N D k b₀, act (P*F) f = charge i • act P g := by
  have hv : Sym (P*F) := fun x => by simp only [Pi.mul_apply,hP x,hF x]
  obtain ⟨g,hg,hh⟩ := scaled hf hF he le_rfl (charge_pos i)
  refine ⟨g,hg,?_⟩
  have ht : act (P*F) f = act P (act F f) := by
    apply Cardoon.ext_coeff
    intro x
    rw [Cardoon.coeff_act hv,Cardoon.coeff_act hP,Cardoon.coeff_act hF,Pi.mul_apply,
      Complex.ofReal_mul,mul_assoc]
  rw [ht,hh]
  apply Cardoon.ext_coeff
  intro x
  rw [Cardoon.coeff_act hP,coeff_smul,coeff_smul,Cardoon.coeff_act hP,mul_left_comm]

end
end Linnik2.Finch.Fennel
end

/- FennelInsert -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Cardoon.Stage D r s} {p₁ : Cardoon.Stage D t u}

def Check (N D k b₀ : ℕ) [NeZero N] (z P R : ZMod N → ℝ) (a : ℝ) :=
  ∀ f ∈ row Unit N D k b₀, ∀ g ∈ row Unit N D k b₀, |test z f g P R| ≤ a

lemma placed (hP : Sym P) (hR : Sym R) (hh : Check N D k b₀ z P R a)
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀)
    (hF : Mild i F) (hG : Mild i G) :
    |test z f g (P*F) (R*G)| ≤ (charge i)^2 * a := by
  obtain ⟨f',hf',he⟩ := place hP hF.symm hf hF.price
  obtain ⟨g',hg',he'⟩ := place hR hG.symm hg hG.price
  have ht : test z f g (P*F) (R*G) = (charge i)^2 * test z f' g' P R := by
    rw [test,he,he',test,pair,pair,mul_expect]
    exact expect_congr rfl fun _ _ => by
      simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      ring
  rw [ht,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hh _ hf' _ hg') (sq_nonneg _)

lemma insert [NeZero (span D N)]
    (hz : Tight N D k b₀ (height (5*i+2)) z a) (ha : 0 ≤ a)
    (hu : Check N D k b₀ z (p₀.film (5*i) N) (p₁.film (5*i) N) b)
    (hP : Mild (5*i) (p₀.film (5*i) N)) (hR : Mild (5*i) (p₁.film (5*i) N))
    (hf : f ∈ row Unit N D k b₀) (hg : g ∈ row Unit N D k b₀)
    (hF : Shape D s i F) (hG : Shape D u i G) :
    |test z f g F G| ≤
      4*a*(height (5*i+2):ℝ)^2*lowFee i + (charge i)^2 * b := by
  have hj : i ≤ 5*i := by omega
  have he := charge_both hz ha hf hg (hF.mild (by omega)) (hG.mild (by omega))
    (hP.mul (hF.mild hj)) (hR.mul (hG.mild hj))
    ((height_gap _).trans (lowFee_anti (by omega : i ≤ 5*i+2)))
    (film_hold p₀ hF hj) (film_hold p₁ hG hj)
  have hh := placed hP.symm hR.symm hu hf hg (hF.mild le_rfl) (hG.mild le_rfl)
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he) |>.trans (add_le_add le_rfl hh)

end
end Linnik2.Finch.Fennel
end

/- FennelBill -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Cardoon.Stage D r s} {p₁ : Cardoon.Stage D t u}

lemma speed :
    ∀ᶠ i : ℕ in atTop, (charge i)^2 * lowFee (5*i) ≤ lowFee i := by
  filter_upwards [ratio 3 (by decide : 0 < 16) (by decide : 16 < 32)] with i hi
  have hl : height i*2 + 2^i ≤ 2^(5*i) := by
    have ht := Nat.pow_le_pow_left (by decide : 2 ≤ 16) i
    rw [pow_mul (2:ℕ),show (2:ℕ)^5=32 by decide,height]
    omega
  simp only [charge,lowFee,inv_pow,←pow_mul,←div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ (by norm_num) hl

def last (a b c : ℝ) (i : ℕ) :=
  (4*a*16^4+((c+1)*b+2+2*a))*((height (5*i):ℝ)^2*lowFee i)

lemma last_tends (a b c : ℝ) : Tendsto (last a b c) atTop (𝓝 0) := by
  have hv := tendsto_pow_const_mul_const_pow_of_lt_one 40
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have he := hv.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have ht : Tendsto (fun i => (height (5*i):ℝ)^2*lowFee i) atTop (𝓝 0) := by
    convert he using 1
    funext i
    simp only [Function.comp_apply,height,lowFee,Nat.cast_pow,Nat.cast_ofNat]
    rw [←pow_mul,←pow_mul,show 5*i*2=10*i by omega,mul_comm i 40,pow_mul,pow_mul]
    norm_num
  unfold last
  simpa only [mul_zero] using ht.const_mul (4*a*16^4+((c+1)*b+2+2*a))

lemma billing (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : (charge i)^2 * lowFee (5*i) ≤ lowFee i) :
    4*a*(height (5*i+2):ℝ)^2*lowFee i + (charge i)^2 * limitCost a b c (5*i) ≤
    last a b c i := by
  have ht : (height (5*i+2):ℝ) = height (5*i)*16^2 := by
    rw [height,height,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    norm_num
  rw [ht,limitCost,last]
  linarith only [mul_le_mul_of_nonneg_left hs
    (show 0 ≤ ((c+1)*b+2+2*a)*(height (5*i):ℝ)^2 by positivity)]

end
end Linnik2.Finch.Fennel
end

/- FennelEnd -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Cardoon.Stage D r s} {p₁ : Cardoon.Stage D t u}

def Screened (N D k b₀ : ℕ) [NeZero N] (z : ZMod N → ℝ) (s u ε : ℝ) (i : ℕ) :=
  ∀ χ ∈ Cube (ZMod N) 1, Invariant (wheel D) χ →
    ∀ F G, Shape D s i F → Shape D u i G → Check N D k b₀ (χ*z) F G ε

theorem finish (P₀ : Acorn.Net) (hd : 0 < D) (hk : Depth (k+1)) (b₀ : ℕ)
    (hp : Cardoon.Contract p₀ h) (hh : 0 ≤ h) (ht : h < t) (hu : t ≤ 1)
    (p₁ : Cardoon.Stage D t u) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Screened (wheel n.factorial*N) D (k+1) b₀
        (P₀.wide n N-omegaW n.factorial) s u ε i := by
  let : NeZero D := ⟨hd.ne'⟩
  obtain ⟨e⟩ := Cardoon.stage_exists D hh ht hu
  obtain ⟨H,δ,C,hδ,hC,hc⟩ := hp
  obtain ⟨A,hA,ha⟩ := tight_acorn P₀ hd hk.2.1 b₀
  obtain ⟨B,hB,hb⟩ := Cardoon.sifted P₀ hd hk b₀ H hδ
  obtain ⟨L,hL⟩ := exists_nat_gt (2/δ)
  have h₅ := dilation (by decide : 0 < 5)
  have h₆ : Tendsto (fun i : ℕ => 5*i+2) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right (5*i) 2) h₅
  filter_upwards [speed,(last_tends A B C).eventually (ge_mem_nhds he),
    h₅.eventually (Cardoon.admit_late p₀ p₁ e),h₅.eventually (film_late p₀),
    h₅.eventually (film_late p₁),h₅.eventually (height_grows.eventually ha),
    h₅.eventually (height_grows.eventually hb),h₆.eventually (height_grows.eventually ha)]
    with i hi htime hm hp' hq' hi₁ hi₂ hi₃
  filter_upwards [hi₁,hi₂,hi₃] with n hn₁ hn₂ hn₃
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn₁,hn₂,hn₃,hdil.eventually ((span_grows hd).eventually_ge_atTop (L+1))]
    with N h₁ h₂ h₃ h₄
  intro _ χ hχ hv F G hF hG f hf g hg
  let : NeZero (span D (wheel n.factorial*N)) := ⟨by omega⟩
  have hsize : 2/((span D (wheel n.factorial*N)*D:ℕ):ℝ) ≤ δ := by
    have hv' := Nat.le_mul_of_pos_right (span D (wheel n.factorial*N)) hd
    have hp'' : 0 < span D (wheel n.factorial*N)*D := by omega
    rw [div_le_iff₀ (by exact_mod_cast hp'' : (0:ℝ) < _),mul_comm]
    exact (div_le_iff₀ hδ).mp (hL.le.trans (Nat.cast_le.mpr (by omega)))
  refine le_trans ?_ ((billing hA.le hB.le hC.le hi).trans htime)
  refine insert (h₃.mask hχ) hA.le ?_ (hp' _) (hq' _) hf hg hF hG
  intro f' hf' g' hg'
  exact Cardoon.compare (h₁.mask hχ) hA.le (h₂.mask (dvd_refl _) hv hχ) hB.le hm hf' hg'
    (hc _ hsize _ _ (row_cap hf')) hC.le

end
end Linnik2.Finch.Fennel
end

/- FennelDual -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {p₀ : Cardoon.Stage D r s} {p₁ : Cardoon.Stage D t u}

lemma dual (hF : Sym F) (f g : ZMod N → ℝ) : pair f (act F g) = pair (act F f) g := by
  apply Complex.ofReal_injective
  rw [Spectral.parseval,Spectral.parseval]
  exact sum_congr rfl fun x _ => by
    rw [Cardoon.coeff_act hF,Cardoon.coeff_act hF,map_mul,Complex.conj_ofReal]
    ring

lemma mass_product (hf : f ∈ Cube (ZMod N) a) (hg : Model.mass g ≤ b) :
    Model.mass (f*g) ≤ a*b := by
  have ha := (abs_nonneg _).trans (cube.mp hf 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg ha)
  rw [Model.mass,Model.mass,mul_expect]
  exact expect_le_expect fun x _ => by
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (cube.mp hf _) (abs_nonneg _)

lemma mass_act (hF : Sym F) (he : Fare F b) (hf : Model.mass f ≤ a) :
    Model.mass (act F f) ≤ b*a := by
  obtain ⟨v,hv,ht⟩ := Reef.exact_sign (act F f)
  rw [ht,←dual hF,pair_symm]
  refine (le_abs_self _).trans ((abs_expect_le _ _).trans ?_)
  exact mass_product (Cardoon.act_bound hv he) hf

def back (z g F G : ZMod N → ℝ) := act F (act G g * z)

lemma test_back (hF : Sym F) (z f g G : ZMod N → ℝ) :
    test z f g F G = pair (back z g F G) f := by
  rw [back,←dual hF,test]
  exact expect_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring

lemma mass_back (hF : Mild i F) (hG : Mild i G)
    (hz : Model.mass z ≤ 3) (hχ : χ ∈ Cube (ZMod N) 1)
    (hg : g ∈ Cube (ZMod N) 1) :
    Model.mass (back (χ*z) g F G) ≤ charge i*(charge i*3) := by
  have hl : Model.mass (χ*z) ≤ 3 := (mass_product hχ hz).trans_eq (one_mul _)
  exact mass_act hF.symm hF.price (mass_product (Cardoon.act_bound hg hG.price) hl)

end
end Linnik2.Finch.Fennel
end

/- FennelRefine -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {r₀ : ℕ}

def Finer (N d₀ r₀ k b₀ i : ℕ) [NeZero N] (δ : ℝ) :=
  ∀ V : ZMod N → ℝ, Model.mass V ≤ charge i*(charge i*3) →
  ∀ a : ℝ, (∀ f ∈ row Unit N r₀.factorial k (b₀*2^r₀.factorial), |pair V f| ≤ a) →
    ∀ f ∈ row Unit N d₀ k b₀, |pair V f| ≤ a+δ

lemma finer_late (hd : 0 < d₀) (hr : d₀ ∣ r₀.factorial) (k b₀ i : ℕ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Finer N d₀ r₀ k b₀ i δ := by
  obtain ⟨m,hm⟩ := hr
  have hd' : 0 < d₀*m := hm ▸ Nat.factorial_pos _
  have hm' := Nat.pos_of_mul_pos_left hd'
  let : NeZero m := ⟨hm'.ne'⟩
  have hp : 0 < charge i*(charge i*3) := by have := charge_pos i; positivity
  filter_upwards [close_probe k hd hm' (div_pos hδ hp)] with N hN
  intro _ V hV a ha f hf
  have ht : Half.Reads r₀ k (b₀*2^r₀.factorial) 1 a V :=
    fun _ h _ hu => ha _ (row_unit (fun j => (h j).1) (fun j => (h j).2) hu)
  obtain ⟨u,hu,hb,g,hg,rfl⟩ := read_unit hf
  have hh := ht.refine_probe hd hm.symm (fun j => ⟨hu j,hb j⟩) hg
  have he := price_sup hV (hN.2.2 u g (cube.mp hg))
  rw [mul_div_cancel₀ _ hp.ne'] at he
  exact he.trans (add_le_add hh le_rfl)

lemma Finer.refine (h : Finer N d₀ r₀ k b₀ i δ)
    (hz : Model.mass z ≤ 3) (hχ : χ ∈ Cube (ZMod N) 1)
    (hF : Mild i F) (hG : Mild i G) (hg : g ∈ Cube (ZMod N) 1)
    (ha : ∀ f ∈ row Unit N r₀.factorial k (b₀*2^r₀.factorial),
      |test (χ*z) f g F G| ≤ a) :
    ∀ f ∈ row Unit N d₀ k b₀, |test (χ*z) f g F G| ≤ a+δ := by
  simp only [test_back hF.symm] at ha ⊢
  exact h _ (mass_back hF hG hz hχ hg) _ ha

end
end Linnik2.Finch.Fennel
end

end

/- SandalRate -/
section
namespace Linnik2.Finch.Dahlia.Pattern
open Finset ZMod Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {D : ℕ} {p : Fin D → Note} {r x y : Fin D → ℝ}
variable (z : Pattern)

def rate (r : Fin D → ℝ) := z.u*(𝔼 i, r i)+z.edge*move r

lemma safe_total : z.u+4*z.edge ≤ 1 := by
  have h := z.guard.2.2 1 0
  have h' := z.total 1
  simp only [Nat.cast_one,one_mul,Fin.sum_univ_one] at *
  linarith only [h,h']

lemma rate_step (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (i : Fin D) :
    z.u+2*z.edge*lap r i ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · linarith only [z.guard.2.1,mul_le_mul_of_nonneg_left (lap_range hr i).1 z.guard.1]
  linarith only [z.safe_total,mul_le_mul_of_nonneg_left (lap_range hr i).2 z.guard.1]

lemma rate_diff (x y : Fin D → ℝ) :
    z.rate y - z.rate x ≤ 𝔼 i, (z.u+2*z.edge*lap y i)*(y i-x i) := by
  have h := mul_le_mul_of_nonneg_left (tangent_le y x) z.guard.1
  have he := tangent_self y
  rw [tangent_eq] at h he
  simp only [rate,add_mul,mul_sub,mul_assoc,expect_sub_distrib,expect_add_distrib,←mul_expect]
  linear_combination h - z.edge * he

lemma rate_mono [NeZero D] (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hxy : ∀ i, x i ≤ y i) :
    z.rate x ≤ z.rate y := by
  apply sub_nonpos.mp
  refine (z.rate_diff y x).trans (expect_le univ_nonempty fun i _ => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (z.rate_step hx i).1 (sub_nonpos.mpr (hxy i))

lemma rate_close [NeZero D] {δ : ℝ} (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ δ) (hxy : ∀ i, y i-x i ≤ δ) : z.rate y - z.rate x ≤ δ := by
  refine (z.rate_diff x y).trans (expect_le univ_nonempty fun i _ => ?_)
  exact (mul_le_mul_of_nonneg_left (hxy i) (z.rate_step hy i).1).trans
    (mul_le_of_le_one_left hd (z.rate_step hy i).2)

end
end Linnik2.Finch.Dahlia.Pattern

end

/- FennelBook2 -/
section
/- FennelShift -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {r₀ : ℕ}

lemma swap (z f g F G : ZMod N → ℝ) : test z f g F G = test z g f G F := by
  rw [test,test,mul_comm]

variable [NeZero (span d₀ N)] [NeZero (span r₀.factorial N)]

lemma Finer.both (h : Finer N d₀ r₀ k b₀ i δ)
    (hz : Model.mass z ≤ 3) (hχ : χ ∈ Cube (ZMod N) 1)
    (hF : Mild i F) (hG : Mild i G)
    (ha : Check N r₀.factorial k (b₀*2^r₀.factorial) (χ*z) F G a) :
    Check N d₀ k b₀ (χ*z) F G (a+δ+δ) := by
  intro f hf g hg
  refine h.refine hz hχ hF hG (row_cap hg) ?_ f hf
  intro f' hf'
  rw [swap]
  refine h.refine hz hχ hG hF (row_cap hf') ?_ g hg
  intro g' hg'
  rw [swap]
  exact ha _ hf' _ hg'

def Settled (N d₀ r₀ k b₀ : ℕ) [NeZero N] (z : ZMod N → ℝ) (s u ε : ℝ) (i : ℕ) :=
  ∀ χ ∈ Cube (ZMod N) 1, Invariant (wheel r₀.factorial) χ →
    ∀ p q', Path r₀.factorial s i p → Path r₀.factorial u i q' →
      Check N d₀ k b₀ (χ*z) (p i) (q' i) ε

lemma settle (h : Finer N d₀ r₀ k b₀ j (ε/8)) (hz : Model.mass z ≤ 3)
    (ha : 0 ≤ a) (hsmall : tailCost a i ≤ ε/2) (hij : i ≤ j)
    (ht : ∀ l ∈ Ico i j, Tight N d₀ k b₀ (height (l+2)) z a)
    (hs : Screened N r₀.factorial k (b₀*2^r₀.factorial) z s u (ε/4) j) :
    Settled N d₀ r₀ k b₀ z s u ε i := by
  intro χ hχ hv p q' hp hq f hf g hg
  have ht' := trail ha hij (fun l hl hj => (ht _ (mem_Ico.mpr ⟨hl,hj⟩)).mask hχ)
    hf hg hp hq
  have hp' := hp.shape j hij
  have hq' := hq.shape j hij
  have ha' := h.both hz hχ (hp'.mild le_rfl) (hq'.mild le_rfl)
    (hs _ hχ hv _ _ hp' hq') f hf g hg
  have hl : 0 ≤ tailCost a j :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (rate_pos _).le
  linarith only [ha',hl,hsmall,(abs_sub_abs_le_abs_sub _ _).trans ht']

end
end Linnik2.Finch.Fennel
end

/- FennelResult -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable {r₀ : ℕ}

lemma separation (P₀ : Acorn.Net) (D : ℕ) (hd : 0 < D) (hk : Depth (k+1)) (b₀ : ℕ)
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : ζ₀ < s+u) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Screened (wheel n.factorial*N) D (k+1) b₀
        (P₀.wide n N-omegaW n.factorial) s u ε i := by
  let : NeZero D := ⟨hd.ne'⟩
  let δ := (s+u-ζ₀)/4
  have hδ : 0 < δ := by unfold δ; linarith only [hgap]
  have hr : 0 ≤ s-δ := by unfold δ; linarith only [hu,hgap,first (cutoff:=ζ₀)]
  have hh : 0 ≤ u-2*δ := by unfold δ; linarith only [hs,hgap,first (cutoff:=ζ₀)]
  obtain ⟨p,hp⟩ := Cardoon.make_contract D hr (sub_lt_self _ hδ) hs
    (show u-2*δ ≤ 1 by linarith only [hu,hδ]) (by unfold δ; linarith only [hgap])
  obtain ⟨q'⟩ := Cardoon.stage_exists D (show 0 ≤ u-δ by linarith only [hδ,hh])
    (sub_lt_self _ hδ) hu
  exact finish P₀ hd hk b₀ hp hh (by linarith only [hδ]) (by linarith only [hu,hδ]) q' he

theorem transfer (P₀ : Acorn.Net) (hd : 0 < d₀) (hk : Depth (k+1)) (b₀ : ℕ)
    (hs : s ≤ 1) (hu : u ≤ 1) (hgap : ζ₀ < s+u) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ r₀ : ℕ, d₀ ∣ r₀.factorial →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Settled (wheel n.factorial*N) d₀ r₀ (k+1) b₀
        (P₀.wide n N-omegaW n.factorial) s u ε i := by
  obtain ⟨a,ha,h₁⟩ := tight_acorn P₀ hd hk.2.1 b₀
  obtain ⟨l,hl⟩ := eventually_atTop.mp (height_grows.eventually h₁)
  filter_upwards [eventually_ge_atTop l,
    (tailCost_tends a).eventually (ge_mem_nhds (half_pos he))] with i hi ht
  intro r₀ hr
  have hr' := Nat.factorial_pos r₀
  obtain ⟨j,hij,hj⟩ := ((eventually_ge_atTop i).and
    (separation P₀ _ hr' hk (b₀*2^r₀.factorial) hs hu hgap
      (by positivity : 0 < ε/4))).exists
  have h₂ := (eventually_all_finset (Ico i j)).mpr fun m hm =>
    hl (m+2) ((hi.trans (mem_Ico.mp hm).1).trans (Nat.le_add_right _ _))
  filter_upwards [P₀.budget,hj,h₂] with n hn₁ hn₂ hn₃
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn₁,hn₂,(eventually_all_finset _).mpr hn₃,
    hdil.eventually (finer_late hd hr (k+1) b₀ j (by positivity : 0 < ε/8)),
    hdil.eventually ((span_grows hd).eventually_ge_atTop 1),
    hdil.eventually ((span_grows hr').eventually_ge_atTop 1)] with N hz hx hy hf h₃ h₄
  intro _
  let : NeZero (span d₀ (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (span r₀.factorial (wheel n.factorial*N)) := ⟨by omega⟩
  exact settle hf hz ha.le ht hij (fun _ hm => hy _ hm) hx

end
end Linnik2.Finch.Fennel
end

/- FennelApprox -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}

def root : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => root n t + (1/2)*(t-root n t*root n t)

def rootFee : ℕ → ℝ
  | 0 => 0
  | n+1 => rootFee n + (1/2)*(1+rootFee n*rootFee n)

lemma root_ok (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ root n (x^2) ∧ root n (x^2) ≤ x ∧
      x-root n (x^2) ≤ x*(1-x/2)^n := by
  induction n with
  | zero => simp [root,hx.1]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    have h₄ := pow_le_pow_left₀ h₁ h₂ 2
    have h₅ := mul_nonneg (sub_nonneg.mpr h₂)
      (show 0 ≤ 1-(x+root n (x^2))/2 by linarith only [hx.2,h₂])
    have h₆ := mul_le_mul_of_nonneg_right h₃ (by linarith only [hx.2] : 0 ≤ 1-x/2)
    rw [root,pow_succ _ n]
    refine ⟨by linarith only [h₁,h₄],by linarith only [h₅],?_⟩
    linarith only [h₆,mul_nonneg h₁ (sub_nonneg.mpr h₂)]

lemma root_close (hx : x ∈ Set.Icc (0:ℝ) 1) (hn : 2 ≤ n*δ) :
    x - root n (x^2) ≤ δ := by
  have h := power_gap (show 1-x/2 ∈ Set.Icc (0:ℝ) 1 from
    ⟨by linarith only [hx.2],by linarith only [hx.1]⟩) n
  have hl : 0 < (n:ℝ) := by
    by_contra! he
    rw [le_antisymm he (Nat.cast_nonneg _)] at hn
    linarith only [hn]
  refine (root_ok hx n).2.2.trans (le_of_mul_le_mul_left ?_ hl)
  linarith only [h,hn]

lemma root_fare (hF : Fare F 1) (n : ℕ) :
    Fare (fun x => root n (F x)) (rootFee n) := by
  have h := Fare.rule N
  induction n with
  | zero => exact h.nn le_rfl
  | succ n ih =>
    exact h.add ih (h.mul (h.nn (by norm_num : (0:ℝ) ≤ 1/2)) (h.sub hF (h.mul ih ih)))

end
end Linnik2.Finch.Fennel
end

/- FennelCurrent -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable [NeZero D]

def current (D n : ℕ) (x : ZMod N) :=
  filterShape.rate (fun i => root n (‖pulse N D x i‖^2)) +
    ∑ i, filterShape.w D i * Violet.mass ‖pulse N D x i‖
omit [NeZero D] in
lemma current_symm (n : ℕ) : Sym (current (N:=N) D n) := by
  intro x
  simp only [current,pulse_neg,Complex.norm_conj]

omit [NeZero D] in
lemma current_fixed {v : ZMod N} (hv : v ∈ Orbit.ann N (wheel D)) (n : ℕ) (x : ZMod N) :
    current D n (x-v) = current D n x := by
  simp only [current,pulse,Complex.norm_conj,Orbit.symb_twist (dvd_refl (wheel D)) hv]

omit [NeZero D] in
lemma pulse_ok (x : ZMod N) (i : Fin D) :
    ‖pulse N D x i‖ ∈ Set.Icc (0:ℝ) 1 := ⟨norm_nonneg _,pulse_bound _ _⟩

lemma current_safe (n : ℕ) (x : ZMod N) :
    current D n x ∈ Set.Icc (0:ℝ) 1 ∧ current D n x ≤ mean D x := by
  have hu : current D n x ≤ mean D x := by
    unfold current mean Pattern.size Pattern.merit
    rw [add_right_comm (filterShape.u*_)]
    refine add_le_add (filterShape.rate_mono (fun i => ?_) (fun i => ?_)) le_rfl
    · exact ⟨(root_ok (pulse_ok x i) n).1, (root_ok (pulse_ok x i) n).2.1.trans
        (pulse_ok x i).2⟩
    exact (root_ok (pulse_ok x i) n).2.1
  refine ⟨⟨add_nonneg (add_nonneg (mul_nonneg filterShape.hu (expect_nonneg ?_))
    (mul_nonneg filterShape.guard.1 (Pattern.move_nn _))) (sum_nonneg ?_),
    hu.trans (mean_le x)⟩,hu⟩
  · exact fun i _ => (root_ok (pulse_ok x i) n).1
  intro i _
  refine mul_nonneg (filterShape.nn D i) ?_
  unfold Violet.mass
  simp only [zero_mul,zero_add]
  positivity

lemma current_close (hn : 2 ≤ n*δ) (x : ZMod N) :
    mean D x - current D n x ≤ δ := by
  have hd : 0 ≤ δ := by
    by_contra! he
    linarith only [hn,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) he.le]
  unfold current mean Pattern.size Pattern.merit
  rw [add_right_comm (filterShape.u*_),add_sub_add_right_eq_sub]
  exact filterShape.rate_close (pulse_ok x) hd (fun i => root_close (pulse_ok x i) hn)

def quoteRoot (n : ℕ) := filterShape.u * rootFee n + (1-filterShape.u) +
  filterShape.edge*(rootFee n+rootFee n)^2

omit [NeZero D] in
lemma mass_fare (i : Fin D) : Fare (fun x : ZMod N => Violet.mass ‖pulse N D x i‖) 1 := by
  have R := Fare.rule N
  have h := Orbit.Binary.Price.symbol (ray N D (1*2^i.val))
  have hf : Fare (fun x => ‖pulse N D x i‖^2) 1 := by
    simpa only [Fare,pulse,Complex.norm_conj,←Complex.normSq_eq_norm_sq,
      ←Complex.mul_conj,one_mul] using h.mul h.conjugate
  simp only [Violet.mass,zero_mul,zero_add,div_eq_mul_inv]
  exact R.mono (R.mul (R.add (R.mul (R.nn zero_le_two) hf) (R.nn zero_le_two))
    (R.nn (by norm_num : (0:ℝ) ≤ 4⁻¹))) (by norm_num)

lemma current_fare (n : ℕ) : Fare (current (N:=N) D n) (quoteRoot n) := by
  have R := Fare.rule N
  have hw := R.sum (f:=fun i x => filterShape.w D i * Violet.mass ‖pulse N D x i‖)
    (v:=filterShape.w D) univ (fun i _ => by
      simpa only [mul_one] using R.mul (R.nn (filterShape.nn D i)) (mass_fare i))
  rw [show ∑ i, filterShape.w D i = 1-filterShape.u by linarith only [filterShape.total D] ] at hw
  have hh (i : Fin D) : Fare (fun x : ZMod N => root n (‖pulse N D x i‖^2)) (rootFee n) := by
    have h := Orbit.Binary.Price.symbol (ray N D (1*2^i.val))
    apply root_fare _ n
    simpa only [Fare,pulse,Complex.norm_conj,←Complex.normSq_eq_norm_sq,
      ←Complex.mul_conj,one_mul] using h.mul h.conjugate
  rw [quoteRoot,add_right_comm]
  refine R.add (R.add (R.mul (R.nn filterShape.hu) (R.avg _ hh))
    (R.mul (R.nn filterShape.guard.1) ?_)) hw
  exact R.avg (fun i x => (root n (‖pulse N D x i‖^2) -
    root n (‖pulse N D x (finRotate D i)‖^2))^2) (fun i => R.pow (R.sub (hh i) (hh _)) 2)

end
end Linnik2.Finch.Fennel
end

/- FennelSeed -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable [NeZero D]

lemma lowFee_tends : Tendsto lowFee atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))

structure Lens (r s ε : ℝ) where
  level : ℕ
  op : ScreenOp
  safe : ∀ x ∈ Set.Icc (0:ℝ) 1, op.poly x ∈ Set.Icc (0:ℝ) 1
  low : ∀ x ∈ Set.Icc (0:ℝ) 1, x ≤ r → op.poly x ≤ 0.1
  high : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y : ℝ, s ≤ y → y-x ≤ (s-r)/2 →
    1-op.poly x ≤ 0.1 ∧ 64*(1-op.poly x) ≤ ε/2
  steps : 2 ≤ level*((s-r)/2)

lemma lens_exists (hr : 0.468 ≤ r) (hs : r < s) (hv : s ≤ 1) (he : 0 < ε) :
    Nonempty (Lens r s ε) := by
  obtain ⟨p,hp⟩ := seed hr (show r < (s+r)/2 by linarith only [hs])
    (by linarith only [hs,hv])
  obtain ⟨n,hn⟩ := exists_nat_gt (2/((s-r)/2))
  have ht := (div_le_iff₀ (by linarith only [hs] : 0 < (s-r)/2)).mp hn.le
  obtain ⟨i,hi⟩ := (lowFee_tends.eventually (ge_mem_nhds
    (lt_min (by norm_num : (0:ℝ)<0.1) (by positivity : 0<ε/128)))).exists
  have ha := (rate_under i).trans hi
  refine ⟨⟨n,p.polish i,(hp.polished i).safe,fun x hx hl => ?_,fun x hx y hy h' => ?_,ht⟩⟩
  · exact ((hp.polished i).low _ hx hl).trans (ha.trans (min_le_left ..))
  have hh := ((hp.polished i).high _ hx
    (by linarith only [hy,h'])).trans ha
  exact ⟨hh.trans (min_le_left ..),by linarith only [hh.trans (min_le_right ..)]⟩

variable (B₀ : Lens r s ε)

def Lens.start (D N : ℕ) [NeZero N] :=
  Cardoon.applyPoly B₀.op (current (N:=N) D B₀.level)

def Lens.form (i D N : ℕ) [NeZero N] := coat i (B₀.start D N)

end
end Linnik2.Finch.Fennel
end

/- FennelLens -/
section
namespace Linnik2.Finch.Fennel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
variable {D : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {p q' : ℕ → ZMod N → ℝ}
variable {P R : ZMod N → ℝ} {d₀ : ℕ}
variable [NeZero D]

namespace Lens
variable (B₀ : Lens r s ε)

def bill := max 1 (B₀.op.expense (quoteRoot B₀.level))

lemma paid (D : ℕ) [NeZero D] (N : ℕ) [NeZero N] :
    Fare (B₀.start D N) B₀.bill :=
  (Fare.rule N).mono (Cardoon.run (Fare.rule N) (current_fare _) B₀.op) (le_max_right ..)

lemma calm (x : ZMod N) : B₀.start D N x ∈ Set.Icc (0:ℝ) 1 :=
  B₀.safe _ (current_safe _ _).1

omit [NeZero D] in
lemma fixed {v : ZMod N} (hv : v ∈ Orbit.ann N (wheel D)) (i : ℕ) (x : ZMod N) :
    B₀.form i D N (x-v) = B₀.form i D N x := by
  simp only [form,coat,start,Cardoon.applyPoly,current_fixed hv]

omit [NeZero D] in
lemma even (i : ℕ) : Sym (B₀.form i D N) := by
  intro x
  simp only [form,coat,start,Cardoon.applyPoly,current_symm (D:=D) _ x]

lemma bounds (i : ℕ) (x : ZMod N) : B₀.form i D N x ∈ Set.Icc (0:ℝ) 1 :=
  tint_safe (B₀.calm x) _

lemma below (i : ℕ) (x : ZMod N) (hx : mean D x ≤ r) :
    B₀.form i D N x ≤ lowFee i := by
  have h := current_safe (D:=D) B₀.level x
  exact tint_low (B₀.calm x) (B₀.low _ h.1 (h.2.trans hx)) _

lemma above (hi : lowFee i ≤ ε/2) (x : ZMod N) (hx : s ≤ mean D x) :
    1-B₀.form i D N x ≤ ε := by
  have h := B₀.high _ (current_safe (D:=D) B₀.level x).1 _ hx (current_close B₀.steps x)
  exact (tint_high (B₀.calm x) h.1 i).trans ((add_le_add h.2 hi).trans_eq (add_halves _))

omit [NeZero D] in
lemma path :
    ∀ᶠ i : ℕ in atTop, ∀ D [NeZero D] N [NeZero N],
      Path D r i (fun j => B₀.form j D N) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (charge_late (show 1 ≤ B₀.bill from le_max_left ..))
  filter_upwards [eventually_ge_atTop m] with i hi
  intro D _ N _
  refine ⟨fun j hj => ⟨B₀.even _,hm j (hi.trans hj) N _ (B₀.paid D N),?_,?_⟩,fun _ _ x =>
    tint_step (B₀.calm x) _⟩
  · intro x
    rw [abs_of_nonneg (B₀.bounds _ _).1]
    exact (B₀.bounds _ _).2
  intro x hx
  rw [abs_of_nonneg (B₀.bounds _ _).1]
  exact B₀.below _ _ hx

end Lens

end
end Linnik2.Finch.Fennel
end

end
