import Mathlib
import Conjectures.TriangleLogSaving.Gf04
import Conjectures.TriangleLogSaving.Gf05

open Finset Filter
open scoped Classical
namespace SparseStarts


private theorem charge {a b d : ℕ} (ha : 1 ≤ a) (hab : a+b=d)
    {r : ℝ} (hr : 0 ≤ r) (hc : (d:ℝ)*r^2 * Real.exp (8*r*d) ≤ 1/8) :
    ((Nat.choose (d-1) (a-1) * b^(a-1) * a^b : ℕ):ℝ) * r^(2*a+b) * 4^d ≤ 1 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hb : (b:ℝ) ≤ d := by exact_mod_cast (show b ≤ d by omega)
  have h1 : (b:ℝ)^(a-1) ≤ (d:ℝ)^a :=
    (pow_le_pow_left₀ (by positivity) hb _).trans (pow_le_pow_right₀ hd (by omega))
  have h2 : (a:ℝ)*r ≤ 1/8 * Real.exp (8*r*a) := by
    linarith [Real.add_one_le_exp (8*r*a)]
  have h3 : (d:ℝ)*r^2 * Real.exp (8*r*b) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8*r))) (by positivity)).trans hc
  have hm : (b:ℝ)^(a-1) * (a:ℝ)^b * r^(2*a+b) ≤ (1/8:ℝ)^d := by
    calc
      _ ≤ (d:ℝ)^a * (a:ℝ)^b * r^(2*a+b) := by gcongr
      _ = ((d:ℝ)*r^2)^a * ((a:ℝ)*r)^b := by rw [pow_add, pow_mul]; ring
      _ ≤ ((d:ℝ)*r^2)^a * (1/8 * Real.exp (8*r*a))^b := by gcongr
      _ = ((d:ℝ)*r^2 * Real.exp (8*r*b))^a * (1/8:ℝ)^b := by
        rw [mul_pow (1/8:ℝ), mul_pow ((d:ℝ)*r^2), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          show (b:ℝ)*(8*r*a) = (a:ℝ)*(8*r*b) by ring]
        ring
      _ ≤ (1/8:ℝ)^a * (1/8:ℝ)^b := by gcongr
      _ = _ := by rw [← pow_add, hab]
  have hk : (Nat.choose (d-1) (a-1):ℝ) ≤ 2^d := by
    exact_mod_cast (Nat.choose_le_two_pow (d-1) (a-1)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d-1 ≤ d))
  push_cast
  rw [mul_assoc (Nat.choose (d-1) (a-1):ℝ),mul_assoc (Nat.choose (d-1) (a-1):ℝ)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hk hm (by positivity) (by positivity))
    (by positivity : (0:ℝ) ≤ 4^d)).trans
  rw [← mul_pow, ← mul_pow]
  norm_num

private theorem collect {d n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hc : (d:ℝ)*r^2 * Real.exp (8*r*d) ≤ 1/8)
    (F : Finset (Finset ℤ × Finset ℤ))
    (hm : ∀ T ∈ F, 0 ∈ T.1 ∧ T.1.card + T.2.card = d)
    (count : ∀ a b : ℕ, 1 ≤ a → a+b=d →
      (F.filter fun T => T.1.card = a).card ≤ Nat.choose (d-1) (a-1) * b^(a-1) * a^b)
    (f : Finset ℤ × Finset ℤ → ℝ)
    (hf : ∀ T ∈ F, f T ≤ n * r^(2*T.1.card+T.2.card)) :
    (∑ T ∈ F, f T) * 2^d ≤ n := by
  have hsplit : ∀ T ∈ F, T.1.card ∈ range (d+1) := by
    intro T hT
    exact mem_range.mpr (by have := (hm T hT).2; omega)
  have group (a : ℕ) (_ha : a ∈ range (d+1)) :
      (∑ T ∈ F with T.1.card = a, f T) * 4^d ≤ n := by
    let G := F.filter fun T => T.1.card = a
    rcases G.eq_empty_or_nonempty with he|⟨T,hT⟩
    · change (∑ U ∈ G, f U) * _ ≤ _
      simp [he]
    obtain ⟨ht,e⟩ := mem_filter.mp hT
    have hp : 1 ≤ a := e ▸ card_pos.mpr ⟨0,(hm T ht).1⟩
    let b := T.2.card
    have hab : a+b=d := by rw [← e];exact (hm T ht).2
    have bound : ∑ U ∈ G, f U ≤ (G.card:ℝ) * (n * r^(2*a+b)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum ?_
      intro U hU
      obtain ⟨hu,eu⟩ := mem_filter.mp hU
      have hb : U.2.card = b := by have := (hm U hu).2;omega
      simpa only [eu,hb] using hf U hu
    have hch := charge hp hab hr hc
    have hG : (G.card:ℝ) * r^(2*a+b) * 4^d ≤ 1 := by
      refine le_trans ?_ hch
      have hcc : (G.card:ℝ) ≤ ((Nat.choose (d-1) (a-1)*b^(a-1)*a^b:ℕ):ℝ) := by
        exact_mod_cast count a b hp hab
      gcongr
    apply (mul_le_mul_of_nonneg_right bound (by positivity : (0:ℝ) ≤ 4^d)).trans
    linarith only [mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α:=ℝ) n)]
  have htotal := sum_le_sum group
  rw [← sum_mul, sum_fiberwise_of_maps_to hsplit f, sum_const, card_range,
    nsmul_eq_mul] at htotal
  have hs : ((d+1:ℕ):ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^d)
  rw [mul_assoc, ← mul_pow, show (2:ℝ)*2 = 4 by norm_num, mul_comm (n:ℝ)]
  exact htotal.trans (mul_le_mul_of_nonneg_right hs (by positivity))

private theorem small (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, 8*C^2 * Real.log L ^ 2 ≤ Real.sqrt (Real.sqrt L) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/4)).const_mul_left (8*C^2)
  filter_upwards [h.def (by norm_num : (0:ℝ) < 1), eventually_ge_atTop (0:ℝ)] with L hx hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hp _),one_mul] at hx
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp,
    show (1/2:ℝ)*(1/2)=1/4 by norm_num]
  rw [show Real.log L ^ (2:ℝ) = Real.log L ^ (2:ℕ) by simp] at hx
  exact (le_abs_self _).trans hx

private theorem cost {d : ℕ} {L C : ℝ} (hL : 1 ≤ L)
    (hd : (d:ℝ) ≤ Real.sqrt L) (hd' : 32*C*d ≤ Real.sqrt L)
    (hs : 8*C^2 * Real.log L ^ 2 ≤ Real.sqrt (Real.sqrt L)) :
    let r := C*Real.log L / Real.sqrt L
    (d:ℝ)*r^2 * Real.exp (8*r*d) ≤ 1/8 := by
  intro r
  have hl := Real.log_nonneg hL
  have hp : 0 < L := by linarith
  have ht : 0 < Real.sqrt L := by positivity
  have hu : 0 < Real.sqrt (Real.sqrt L) := by positivity
  have he : Real.exp (8*r*d) ≤ Real.sqrt (Real.sqrt L) := by
    rw [←Real.le_log_iff_exp_le hu, Real.log_sqrt ht.le, Real.log_sqrt hp.le]
    dsimp [r]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hd' hl]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hd (sq_nonneg r)) he (by positivity)
    (by positivity)).trans ?_
  dsimp [r]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs hu.le, Real.sq_sqrt ht.le]

private theorem rough {n p : ℕ} (hn : 16 ≤ Real.log n) (h : n ≤ 4*p) (hp : p.Prime) :
    Real.sqrt (Real.log n) < Real.log p.minFac := by
  rw [hp.minFac_eq]
  have hn' : 0 < (n:ℝ) := by
    by_contra! h0
    have hn0 := le_antisymm h0 (Nat.cast_nonneg n)
    rw [hn0, Real.log_zero] at hn
    norm_num at hn
  have hh : (n:ℝ) ≤ 4*p := by exact_mod_cast h
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have le := Real.log_le_log hn' hh
  rw [Real.log_mul (by norm_num) hp'.ne'] at le
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  linarith [Real.sq_sqrt (show 0 ≤ Real.log n by linarith),
    sq_nonneg (Real.sqrt (Real.log n)-2)]

private def shifts (n : ℕ) (X Y : Finset ℤ) : Finset ℤ :=
  X ∪ (X ∪ Y).image (fun a => a-(n:ℤ))

set_option maxHeartbeats 900000 in
private theorem pattern {n : ℕ} {x : ℤ} {X Y : Finset ℤ} (hn : 16 ≤ Real.log n)
    (hx : 0 ∈ X)
    (hd : Disjoint X Y)
    (hp : ∀ i ∈ X, ∃ p : ℕ, x+i = p ∧ n ≤ 4*p ∧ 2*p < n ∧ p.Prime ∧ (n-p).Prime)
    (he : ∀ i ∈ Y, ∃ p : ℕ, x+i = p ∧ 2*p < n ∧
      Real.sqrt (Real.log n) < Real.log (n-p).minFac) :
    (shifts n X Y).card = 2*X.card+Y.card ∧
    (∀ i ∈ shifts n X Y, |i| ≤ 2*(n:ℤ)) ∧
    ∃ a : ℕ, (a:ℤ) = x ∧ a ∈ Icc 0 n ∧ ∀ i ∈ shifts n X Y,
      Real.sqrt (Real.log n) < Real.log ((a:ℤ)+i).natAbs.minFac := by
  obtain ⟨a,ha,_,ha',_⟩ := hp 0 hx
  have refl (i : ℤ) (hi : i ∈ X ∪ Y) :
      ∃ p : ℕ, x+i = p ∧ 2*p < n ∧ Real.sqrt (Real.log n) < Real.log (n-p).minFac := by
    rcases mem_union.mp hi with h|h
    · obtain ⟨p,h1,_,h2,_,h3⟩ := hp i h
      exact ⟨p,h1,h2,rough hn (by omega) h3⟩
    exact he i h
  have dis : Disjoint X ((X ∪ Y).image (fun a => a-(n:ℤ))) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨j,hj,e⟩ := mem_image.mp hi'
    obtain ⟨p,hp',_⟩ := hp i hi
    obtain ⟨q,hq,hq',_⟩ := refl _ hj
    omega
  refine ⟨?_,?_,a,by omega,mem_Icc.mpr (by omega),?_⟩
  · unfold shifts
    have inj : Function.Injective (fun i : ℤ => i-(n:ℤ)) := fun _ _ h => sub_left_inj.mp h
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_union_of_disjoint hd]
    omega
  · intro i hi
    rw [abs_le]
    rcases mem_union.mp hi with h|h
    · obtain ⟨p,hp',_,h1,_⟩ := hp _ h
      omega
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    obtain ⟨q,hq,hq',_⟩ := refl _ hj
    omega
  · intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨p,hp',h1,_,h2,_⟩ := hp _ h
      rw [show ((a:ℤ)+i).natAbs = p by omega]
      exact rough hn h1 h2
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    obtain ⟨q,hq,hq',ht⟩ := refl _ hj
    rwa [show ((a:ℤ)+i).natAbs = n-q by omega]

set_option maxHeartbeats 1200000 in
private theorem scales (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ L : ℝ in atTop,
    let r := C*Real.log L / Real.sqrt L
    16 ≤ L ∧ 0 ≤ r ∧ ∃ d : ℕ, 1 ≤ d ∧ (d:ℝ) ≤ Real.sqrt L ∧
      2*(d:ℝ) ≤ c * Real.sqrt L ∧ Real.exp (k*Real.sqrt L) ≤ 2^d ∧
      (d:ℝ)*r^2 * Real.exp (8*r*d) ≤ 1/8 := by
  let u := min 1 (min (c/2) (1/(32*C)))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : u ≤ c/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hu3 : u ≤ 1/(32*C) := (min_le_right _ _).trans (min_le_right _ _)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨u/2*Real.log 2,by positivity,?_⟩
  filter_upwards [small C, eventually_ge_atTop (16:ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (2/u)] with L hs hL hU
  intro r
  let d := ⌊u*Real.sqrt L⌋₊
  have ht := Real.sqrt_nonneg L
  have h2 : 2 ≤ u*Real.sqrt L := by
    rw [mul_comm]
    exact (div_le_iff₀ hu).mp hU
  have hd : (d:ℝ) ≤ u*Real.sqrt L := Nat.floor_le (by positivity)
  have hd' : u*Real.sqrt L < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hd1 : 1 ≤ d := by
    exact_mod_cast (show (1:ℝ) ≤ (d:ℝ) by linarith)
  have hd2 : (d:ℝ) ≤ Real.sqrt L := hd.trans (mul_le_of_le_one_left ht hu1)
  have hd3 : 2*(d:ℝ) ≤ c*Real.sqrt L := by
    linarith only [hd,mul_le_mul_of_nonneg_right hu2 ht]
  have hd4 : 32*C*d ≤ Real.sqrt L := by
    have h' := (le_div_iff₀ (by positivity : (0:ℝ) < 32*C)).mp hu3
    linarith only [mul_le_mul_of_nonneg_right h' ht,
      mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 32*C)]
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  refine ⟨hL,by unfold r; positivity,d,hd1,hd2,hd3,?_,cost (by linarith) hd2 hd4 hs⟩
  rw [show (2:ℝ)^d = Real.exp (d * Real.log 2) by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)], Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (show u/2*Real.sqrt L ≤ (d:ℝ) by linarith) hl2.le]

private theorem castmem {x : ℤ} {S : Finset ℕ} :
    x ∈ (S >>= (fun i => pure (i:ℤ))) ↔ ∃ a ∈ S, (a:ℤ) = x := by
  let _ : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
  change x ∈ S.sup (fun w : ℕ => {(w:ℤ)}) ↔ _
  rw [Finset.sup_eq_biUnion, Finset.mem_biUnion]
  simp only [mem_singleton,eq_comm]

private theorem castimage {x : ℤ} {S : Finset ℕ} (h : x ∈ S.image (fun a => (a:ℤ))) :
    ∃ a ∈ S, (a:ℤ) = x := by
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  exact e ▸ (castmem (x:=y) (S:=S)).mp hy

end SparseStarts
open SparseStarts
set_option maxHeartbeats 1800000 in

theorem Conjectures.TriangleLogSaving.Gf06 : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
∀ p w : ℤ →₀ ℝ, p ≠ 0 → w ≠ 0 →
let mul := fun (h : ℤ →₀ ℝ) (A : Finset ℤ) (z : ℤ) => ∑ i ∈ A, h (z-i)
let eqn := fun (X Y : Finset ℤ) => ∀ z : ℤ, mul w X z = mul p Y z
(∀ X Y : Finset ℤ, X.Nonempty → eqn X Y → Real.sqrt L < X.card + (Y.card:ℝ)) →
let starts := Pz.filter fun x => ∃ X Y : Finset ℤ, X ⊆ Pz ∧ Y ⊆ Ez ∧ x ∈ X ∧
    (∀ u ∈ X, x ≤ u) ∧ eqn X Y
(starts.card:ℝ) * Real.exp (c*Real.sqrt L) ≤ n) := by
  classical
  obtain ⟨c,C,hc,hC,N,hN⟩ := Conjectures.TriangleLogSaving.Gf05
  obtain ⟨k,hk,hsc⟩ := scales c C hc hC
  have grow : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (grow.eventually hsc)
  refine ⟨k,hk,max M N,?_⟩
  intro n hn hn' _ L I A B U P Q _ ha hb _ s _ _ E Pz Ez p w hp hw mul eqn hmin starts
  let r := C*Real.log L / Real.sqrt L
  obtain ⟨h16,hr,d,hd,hd',hds,hex,hcost⟩ := hM n (by omega)
  have hmin' (X Y : Finset ℤ) (hx : X.Nonempty) (h : eqn X Y) :
      d ≤ X.card + Y.card := by
    have hh := hd'.trans (hmin X Y hx h).le
    exact_mod_cast hh
  obtain ⟨F,hF,hcnt,hcov⟩ := Conjectures.TriangleLogSaving.Gf04 p w hp hw d hd hmin'
  let S := fun T : Finset ℤ × Finset ℤ => Pz.filter fun x =>
    (∀ i ∈ T.1, x+i ∈ Pz) ∧ (∀ i ∈ T.2, x+i ∈ Ez)
  have cover : starts ⊆ F.biUnion S := by
    intro x hx
    obtain ⟨hxp,X,Y,hX,hY,hx',hxmin,heq⟩ := mem_filter.mp hx
    obtain ⟨T,ht,h1,h2⟩ := hcov X Y ⟨x,hx'⟩ heq x hx' hxmin
    exact mem_biUnion.mpr ⟨T,ht,mem_filter.mpr
      ⟨hxp,fun i hi => hX (h1 i hi),fun i hi => hY (h2 i hi)⟩⟩
  have bound (T : Finset ℤ × Finset ℤ) (ht : T ∈ F) :
      ((S T).card:ℝ) ≤ n * r^(2*T.1.card+T.2.card) := by
    have hr' : 0 ≤ r := hr
    rcases (S T).eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,card_empty,Nat.cast_zero]
      positivity
    let D := shifts n T.1 T.2
    let R := (Icc 0 n).filter fun a => ∀ i ∈ D,
      Real.sqrt L < Real.log ((a:ℤ)+i).natAbs.minFac
    have step (z : ℤ) (hz : z ∈ S T) :
        D.card = 2*T.1.card+T.2.card ∧ (∀ i ∈ D, |i| ≤ 2*(n:ℤ)) ∧
        ∃ a : ℕ, (a:ℤ) = z ∧ a ∈ Icc 0 n ∧ ∀ i ∈ D,
          Real.sqrt L < Real.log ((a:ℤ)+i).natAbs.minFac := by
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hz
      apply pattern h16 (hF T ht).1
      · apply disjoint_left.mpr
        intro i hi hi'
        obtain ⟨a,ha',ea⟩ := castimage (S:=P) (h1 i hi)
        obtain ⟨b,hb',eb⟩ := castimage (S:=E) (h2 i hi')
        have eq : a = b := Int.ofNat_inj.mp (ea.trans eb.symm)
        exact (Finset.mem_sdiff.mp hb').2 (mem_union_left _ (mem_union_right _ (eq ▸ ha')))
      · intro i hi
        obtain ⟨a,ha',ea⟩ := castimage (S:=P) (h1 i hi)
        obtain ⟨hai,hap⟩ := mem_filter.mp (ha ha')
        exact ⟨a,ea.symm,(mem_filter.mp hai).2.1,(mem_filter.mp hai).2.2,
          hap,(mem_filter.mp (hb (mem_union_left _ ha'))).2⟩
      · intro i hi
        obtain ⟨b,hb',eb⟩ := castimage (S:=E) (h2 i hi)
        obtain ⟨hbi,hbu⟩ := mem_filter.mp (Finset.mem_sdiff.mp hb').1
        exact ⟨b,eb.symm,(mem_filter.mp hbi).2.2,hbu⟩
    obtain ⟨size,lim,_⟩ := step x hx
    have num := (hF T ht).2
    have hs : (D.card:ℝ) ≤ c*Real.sqrt L :=
      le_trans (by exact_mod_cast (show D.card ≤ 2*d by omega)) hds
    have sieve : (R.card:ℝ) ≤ n * r^D.card :=
      hN n (by omega) hn' D (card_pos.mp (by omega)) hs lim
    have hsub : S T ⊆ R := by
      intro z hz
      obtain ⟨a,ea,h1,h2⟩ := (step z hz).2.2
      subst z
      exact mem_filter.mpr ⟨castmem.mpr ⟨a,h1,rfl⟩,h2⟩
    rw [← size]
    exact le_trans (by exact_mod_cast card_le_card hsub) sieve
  have htotal := collect (n:=n) hr hcost F hF hcnt (fun T => ((S T).card:ℝ)) bound
  have hle : starts.card ≤ ∑ T ∈ F, (S T).card :=
    (card_le_card cover).trans card_biUnion_le
  exact (mul_le_mul (by exact_mod_cast hle) hex (Real.exp_pos _).le
    (sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans htotal
