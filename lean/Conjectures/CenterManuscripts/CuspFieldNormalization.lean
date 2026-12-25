import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres


/- The encoding is the verified CuspOddFieldFibres construction. We use its
   explicit jet conductor for birationality, identify its normalization,
   and separate rationality and nonexistence of integral constant points. -/

namespace CFN

open Polynomial NumberField

variable {K : Type} [Field K] [NumberField K]
private def inFrac (A : Subalgebra ℤ (RatFunc K)) (z : RatFunc K) :=
  ∃ x y : RatFunc K, x ∈ A ∧ y ∈ A ∧ z = x/y

set_option maxHeartbeats 3200000 in
private theorem inFrac_mem (A : Subalgebra ℤ (RatFunc K)) {z : RatFunc K} (hz : z ∈ A) :
    inFrac A z := ⟨z,1,hz,A.one_mem,(div_one _).symm⟩

set_option maxHeartbeats 3200000 in
private theorem inFrac_mul (A : Subalgebra ℤ (RatFunc K)) {z w : RatFunc K}
    (h : inFrac A z) (h' : inFrac A w) : inFrac A (z*w) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := h'
  exact ⟨a*c,b*d,A.mul_mem ha hc,A.mul_mem hb hd,div_mul_div_comm _ _ _ _⟩

set_option maxHeartbeats 3200000 in
private theorem inFrac_add (A : Subalgebra ℤ (RatFunc K)) {z w : RatFunc K}
    (h : inFrac A z) (h' : inFrac A w) : inFrac A (z+w) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := h'
  by_cases h₁ : b=0
  · rw [h₁,div_zero,zero_add]; exact ⟨_,_,hc,hd,rfl⟩
  by_cases h₂ : d=0
  · rw [h₂,div_zero,add_zero]; exact ⟨_,_,ha,hb,rfl⟩
  exact ⟨a*d+b*c,b*d,A.add_mem (A.mul_mem ha hd) (A.mul_mem hb hc),A.mul_mem hb hd,
    div_add_div a c h₁ h₂⟩

set_option maxHeartbeats 3200000 in
private theorem frac_full (A : Subalgebra ℤ (RatFunc K))
    (hc : ∀ a : K, IsIntegral ℤ a → algebraMap K (RatFunc K) a ∈ A)
    (hx : inFrac A RatFunc.X) : IsFractionRing A (RatFunc K) := by
  have ic (a : K) : inFrac A (RatFunc.C a) := by
    obtain ⟨b,c,_,hbc⟩ := IsFractionRing.div_surjective (𝓞 K) a
    refine ⟨_,_,hc (b : K) b.property,hc (c : K) c.property,?_⟩
    rw [← hbc,map_div₀]
    rfl
  have ip (p : K[X]) : inFrac A (algebraMap K[X] (RatFunc K) p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact inFrac_add A hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      apply inFrac_mul A (ic _)
      induction n with
      | zero => rw [pow_zero]; exact inFrac_mem A A.one_mem
      | succ j ih => rw [pow_succ]; exact inFrac_mul A ih hx
  haveI : FaithfulSMul A (RatFunc K) := (faithfulSMul_iff_algebraMap_injective A (RatFunc K)).mpr
    (fun _ _ h => Subtype.ext h)
  apply IsFractionRing.of_field
  intro x
  induction x using RatFunc.induction_on with
  | f p q _ =>
    obtain ⟨a,b,ha,hb,h⟩ := ip p
    obtain ⟨c,d,hc,hd,h'⟩ := ip q
    rw [h,h',div_div_div_eq]
    exact ⟨⟨a*d,A.mul_mem ha hd⟩,⟨b*c,A.mul_mem hb hc⟩,rfl⟩

end CFN

namespace CFN
open Polynomial NumberField COF
variable (K : Type) [Field K] [NumberField K] (m : ℕ) (H : Finset (MvPolynomial (Fin (m+1)) ℤ))

noncomputable def small := (ALoc K m H).map (iotaA K m)

set_option maxHeartbeats 3200000 in
theorem mem_small (v : RatFunc K) :
    v ∈ small K m H ↔ ∃ z ∈ ALoc K m H, iota K m z = v :=
  Subalgebra.mem_map

set_option maxHeartbeats 3200000 in
theorem small_le : small K m H ≤ (iotaA K m).range := by
  intro v hv
  obtain ⟨z,_,hz⟩ := (mem_small K m H v).mp hv
  exact ⟨z,hz⟩

set_option maxHeartbeats 3200000 in
theorem small_consts (a : K) :
    algebraMap K (RatFunc K) a ∈ small K m H ↔ IsIntegral ℤ a := by
  rw [mem_small]
  constructor
  · rintro ⟨z, -, hz⟩
    exact const_integral K m z a hz
  · intro ha
    obtain ⟨c,hc⟩ : ∃ c : 𝓞 K, (c : K) = a := ⟨⟨a,ha⟩,rfl⟩
    refine ⟨algebraMap _ _ (C c), const_mem H c, ?_⟩
    rw [iota_algebraMap, ← hc]
    simp [toRF, toKX]

/- The cube of the jet modulus is in the conductor, so X is a quotient in A. -/
set_option maxHeartbeats 3200000 in
theorem fraction_both : IsFractionRing (small K m H) (RatFunc K) ∧
    IsFractionRing (iotaA K m).range (RatFunc K) := by
  let d := (ofZ K m (JJ m))^3
  let t := algebraMap (𝓞 K)[X] (Loc K m) X
  have ht : iota K m t = RatFunc.X := by
    dsimp [t]
    rw [iota_algebraMap]
    simp [toRF,toKX,RatFunc.algebraMap_X]
  have hd : iota K m d ≠ 0 := by
    dsimp [d]
    rw [map_pow,ofZ_apply,iota_algebraMap]
    apply pow_ne_zero
    change algebraMap K[X] (RatFunc K) (toKX K ((JJ m).map (Int.castRingHom (𝓞 K)))) ≠ 0
    rw [toKX_intPoly]
    exact RatFunc.algebraMap_ne_zero (JK_ne (K := K) (m := m))
  have h₀ : psi K m d = 0 := by
    dsimp [d]
    rw [map_pow,psi_ofZ_JJ,jj_cube]
  have h₁ : iota K m d ∈ small K m H :=
    (mem_small K m H _).mpr ⟨_,ker_mem H d h₀,rfl⟩
  have h₂ : iota K m (t*d) ∈ small K m H :=
    (mem_small K m H _).mpr ⟨_,ker_mem H (t*d) (by rw [map_mul,h₀,mul_zero]),rfl⟩
  have hq : RatFunc.X = iota K m (t*d)/iota K m d := by
    rw [map_mul,ht,mul_div_cancel_right₀ _ hd]
  have sub := small_le K m H
  exact ⟨frac_full _ (fun a => (small_consts K m H a).mpr) ⟨_,_,h₂,h₁,hq⟩,
    frac_full _ (fun a h => sub ((small_consts K m H a).mpr h)) ⟨_,_,sub h₂,sub h₁,hq⟩⟩

def eqn (e : ℕ) (x y : RatFunc K) :=
  (166 + 219*y)^2 = (31 + 219*x)^2 * (166 + 219*y) + 2*3^(12*(e+1))*(31 + 219*x)^3

set_option maxHeartbeats 3200000 in
theorem recover (hK : Odd (Module.finrank ℚ K)) (hH : ∀ g ∈ H, g.totalDegree ≤ 2)
    (e : ℕ) (x y : RatFunc K) (hx : x ∈ small K m H) (hy : y ∈ small K m H)
    (hs : eqn K e x y) :
    ∃ n : Fin (m+1) → ℤ, n 0 = (e:ℤ)+1 ∧ (∀ g ∈ H, MvPolynomial.eval n g = 0) ∧
      iota K m (xn K m e n) = x ∧ iota K m (yn K m e n) = y := by
  obtain ⟨a,ha,rfl⟩ := (mem_small K m H _).mp hx
  obtain ⟨b,hb,rfl⟩ := (mem_small K m H _).mp hy
  have h : (166 + 219*b)^2 = (31 + 219*a)^2 * (166 + 219*b) + 2*3^(12*(e+1))*(31 + 219*a)^3 := by
    apply iota_injective K m
    simp only [map_add, map_mul, map_pow, map_ofNat]
    exact hs
  obtain ⟨n,hn,hh,rfl,rfl⟩ := backward K m hK H hH e a b ha hb h
  exact ⟨n,hn,hh,rfl,rfl⟩

/- The inconsistent singleton system excludes every integral constant pair. -/
set_option maxHeartbeats 3200000 in
theorem no_const (hK : Odd (Module.finrank ℚ K)) (e : ℕ) (x y : K)
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    ¬ eqn K e (algebraMap K (RatFunc K) x) (algebraMap K (RatFunc K) y) := by
  intro he
  classical
  let H₀ : Finset (MvPolynomial (Fin (0+1)) ℤ) := {1}
  have hd : ∀ g ∈ H₀, g.totalDegree ≤ 2 := by simp [H₀]
  obtain ⟨n,_,hh,_⟩ := recover K 0 H₀ hK hd e _ _
    ((small_consts K 0 H₀ x).mpr hx) ((small_consts K 0 H₀ y).mpr hy) he
  have : (1:ℤ) = 0 := by simpa using hh 1 (by simp [H₀])
  exact one_ne_zero this

end CFN

namespace CFN
open NumberField Polynomial

set_option maxHeartbeats 3200000 in
private theorem poly_mem_adjoin (K : Type) [Field K] [NumberField K]
    (F : ℤ[X]) (p : (𝓞 K)[X]) :
    algebraMap K[X] (RatFunc K) (p.map (algebraMap (𝓞 K) K)) ∈
      Algebra.adjoin ℤ (insert (RatFunc.X : RatFunc K)
        (insert (Polynomial.aeval (RatFunc.X : RatFunc K) F)⁻¹
          {a | ∃ k : K, IsIntegral ℤ k ∧ algebraMap K (RatFunc K) k = a})) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ ⟨(a : K), RingOfIntegers.isIntegral_coe a, rfl⟩)))
      (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n)

set_option maxHeartbeats 3200000 in
private theorem rangeAway (K : Type) [Field K] [NumberField K] (F : ℤ[X])
    (f : Localization.Away (F.map (Int.castRingHom (𝓞 K))) →ₐ[ℤ] RatFunc K)
    (hf : ∀ p : (𝓞 K)[X], f (algebraMap _ _ p) =
      algebraMap K[X] (RatFunc K) (p.map (algebraMap (𝓞 K) K))) :
    f.range = Algebra.adjoin ℤ (insert (RatFunc.X : RatFunc K)
      (insert (Polynomial.aeval (RatFunc.X : RatFunc K) F)⁻¹
        {a | ∃ k : K, IsIntegral ℤ k ∧ algebraMap K (RatFunc K) k = a})) := by
  let G := F.map (Int.castRingHom (𝓞 K))
  let R := Localization.Away G
  let z : R := IsLocalization.Away.invSelf (S := R) G
  have hG : algebraMap (𝓞 K)[X] R G * z = 1 := IsLocalization.Away.mul_invSelf G
  have hz : f z = (Polynomial.aeval (RatFunc.X : RatFunc K) F)⁻¹ := by
    have he := congrArg f hG
    rw [map_mul, hf, map_one] at he
    have hm : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) = Int.castRingHom K := Subsingleton.elim _ _
    have ha : (algebraMap K (RatFunc K)).comp (Int.castRingHom K) = algebraMap ℤ (RatFunc K) := Subsingleton.elim _ _
    rw [show G = F.map (Int.castRingHom (𝓞 K)) from rfl, Polynomial.map_map, hm] at he
    rw [Polynomial.aeval_eq_aeval_map ha, RatFunc.aeval_X_left_eq_algebraMap]
    exact (inv_eq_of_mul_eq_one_right he).symm
  apply le_antisymm
  · intro y hy
    obtain ⟨u,rfl⟩ := (AlgHom.mem_range f).mp hy
    obtain ⟨⟨p,t⟩,rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers G) u
    obtain ⟨n,hn⟩ := t.prop
    have he : IsLocalization.mk' R p t = algebraMap (𝓞 K)[X] R p * z ^ n := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← hn, map_pow, mul_assoc, ← mul_pow, mul_comm z,
        hG, one_pow, mul_one]
    change f (IsLocalization.mk' R p t) ∈ _
    rw [he, map_mul, hf, map_pow, hz]
    exact mul_mem (poly_mem_adjoin K F p)
      (pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) n)
  · apply Algebra.adjoin_le
    intro y hy
    rcases hy with rfl | rfl | ⟨a,ha,rfl⟩
    · exact ⟨algebraMap (𝓞 K)[X] R X, (hf X).trans (by rw [Polynomial.map_X, RatFunc.algebraMap_X])⟩
    · exact ⟨z,hz⟩
    · let c : 𝓞 K := ⟨a,ha⟩
      exact ⟨algebraMap (𝓞 K)[X] R (C c), (hf (C c)).trans (by rw [Polynomial.map_C, RatFunc.algebraMap_C]; rfl)⟩

set_option maxHeartbeats 3200000 in
theorem range_eq (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (COF.iotaA K m).range = Algebra.adjoin ℤ (insert (RatFunc.X : RatFunc K)
      (insert (Polynomial.aeval (RatFunc.X : RatFunc K) (COF.FF m))⁻¹
        {a | ∃ k : K, IsIntegral ℤ k ∧ algebraMap K (RatFunc K) k = a})) :=
  rangeAway K (COF.FF m) (COF.iotaA K m) (COF.iota_algebraMap K m)

end CFN

namespace CFN

set_option maxHeartbeats 3200000 in
private theorem normalized_aux {S F : Type} [CommRing S] [Field F] [Algebra ℤ S] [Algebra ℤ F] [IsIntegrallyClosed S]
    (A : Subalgebra ℤ S) (f : S →ₐ[ℤ] F) (hf : Function.Injective f)
    (hall : ∀ x : S, IsIntegral A x) (h : IsFractionRing f.range F) (z : F) :
    IsIntegral (A.map f) z ↔ z ∈ f.range := by
  letI : IsFractionRing f.range F := h
  letI : IsIntegrallyClosed f.range :=
    IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective f hf).toRingEquiv
  constructor
  · intro hz
    have hle : A.map f ≤ f.range := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := Subalgebra.mem_map.mp ha
      exact ⟨x,rfl⟩
    have hz' : IsIntegral f.range z :=
      IsIntegral.map_of_comp_eq (Subalgebra.inclusion hle).toRingHom (RingHom.id F)
        (RingHom.ext fun _ => rfl) hz
    obtain ⟨y,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz'
    exact y.property
  · rintro ⟨x,rfl⟩
    exact IsIntegral.map_of_comp_eq (f.subalgebraMap A).toRingHom f.toRingHom
      (RingHom.ext fun _ => rfl) (hall x)

end CFN
namespace CFN

set_option maxHeartbeats 3200000 in
theorem normalized (K : Type) [Field K] [NumberField K] (m : ℕ)
    (H : Finset (MvPolynomial (Fin (m+1)) ℤ))
    (h : IsFractionRing (COF.iotaA K m).range (RatFunc K)) (z : RatFunc K) :
    IsIntegral ((COF.ALoc K m H).map (COF.iotaA K m)) z ↔ z ∈ (COF.iotaA K m).range := by
  exact normalized_aux (S := COF.Loc K m) (F := RatFunc K) (COF.ALoc K m H) (COF.iotaA K m) (COF.iota_injective K m)
    (COF.integral_all K m H) h z

end CFN

namespace CFN
open Polynomial NumberField COF

set_option maxHeartbeats 3200000 in
theorem rational_xy (K : Type) [Field K] [NumberField K] (m e : ℕ)
    (n : Fin (m+1) → ℤ) :
    (∃ f g : Polynomial ℤ, g ≠ 0 ∧
      COF.iota K m (COF.xn K m e n) =
        Polynomial.aeval (RatFunc.X : RatFunc K) f / Polynomial.aeval (RatFunc.X : RatFunc K) g) ∧
    (∃ f g : Polynomial ℤ, g ≠ 0 ∧
      COF.iota K m (COF.yn K m e n) =
        Polynomial.aeval (RatFunc.X : RatFunc K) f / Polynomial.aeval (RatFunc.X : RatFunc K) g) := by
  let φ : ℤ[X] →+* RatFunc K := (aeval (RatFunc.X : RatFunc K)).toRingHom
  have hev (f : ℤ[X]) : φ f = algebraMap K[X] (RatFunc K) (f.map (Int.castRingHom K)) := by
    change aeval (RatFunc.X : RatFunc K) f = _
    rw [← aeval_map_algebraMap K, RatFunc.aeval_X_left_eq_algebraMap]
    rfl
  have hφ : Function.Injective φ := by
    intro a b h
    rw [hev, hev] at h
    exact Polynomial.map_injective _ (RingHom.injective_int _) (RatFunc.algebraMap_injective K h)
  let ψ : FractionRing ℤ[X] →+* RatFunc K := IsFractionRing.lift hφ
  let S := ψ.fieldRange
  have rep (x : RatFunc K) (hx : x ∈ S) : ∃ f g : ℤ[X], g ≠ 0 ∧
      x = aeval (RatFunc.X : RatFunc K) f / aeval (RatFunc.X : RatFunc K) g := by
    obtain ⟨v, rfl⟩ := RingHom.mem_fieldRange.mp hx
    obtain ⟨f,g,hg,rfl⟩ := IsFractionRing.div_surjective ℤ[X] v
    refine ⟨f,g,nonZeroDivisors.ne_zero hg,?_⟩
    unfold ψ
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    rfl
  have src (f : ℤ[X]) : toRF K (f.map (Int.castRingHom (𝓞 K))) ∈ S := by
    apply RingHom.mem_fieldRange.mpr
    refine ⟨algebraMap ℤ[X] (FractionRing ℤ[X]) f,?_⟩
    unfold ψ
    rw [IsFractionRing.lift_algebraMap, hev, toRF, RingHom.comp_apply, toKX_intPoly]
  have hu : iota K m (UU K m 1 n : Loc K m) ∈ S := by
    rw [iota_UU]
    exact S.mul_mem (S.zpow_mem (src (gg m)) 1)
      (S.prod_mem fun i _ => S.zpow_mem (src (ff m i.val)) (n i))
  have hd : iota K m (DL K m e) ∈ S := by
    unfold DL
    rw [map_mul, map_pow, map_ofNat, map_ofNat]
    exact S.mul_mem (ofNat_mem S 2) (S.pow_mem (ofNat_mem S 3) _)
  have hX : iota K m (Xn K m e n) ∈ S := by
    rw [Xn, map_mul, map_pow, map_sub, map_units_inv]
    exact S.mul_mem (S.pow_mem (S.sub_mem hu hd) 2) (S.inv_mem hu)
  have hY : iota K m (Yn K m e n) ∈ S := by
    rw [Yn, map_mul, map_sub]
    exact S.mul_mem hX (S.sub_mem hu hd)
  have hx := congrArg (iota K m) (xn_spec K m e n)
  have hy := congrArg (iota K m) (yn_spec K m e n)
  simp only [map_add, map_mul, map_ofNat] at hx hy
  constructor
  · apply rep
    have h1 := S.div_mem (S.sub_mem hX (ofNat_mem S 31)) (ofNat_mem S 219)
    rw [hx, add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (219 : RatFunc K) ≠ 0)] at h1
    exact h1
  · apply rep
    have h1 := S.div_mem (S.sub_mem hY (ofNat_mem S 166)) (ofNat_mem S 219)
    rw [hy, add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (219 : RatFunc K) ≠ 0)] at h1
    exact h1

end CFN

open CFN COF in
set_option maxHeartbeats 3200000 in
theorem Conjectures.CenterManuscripts.CuspFieldNormalization : (by
  classical
  exact ∀ (m : ℕ) (H : Finset (MvPolynomial (Fin (m+1)) ℤ)), (∀ g ∈ H, g.totalDegree ≤ 2) → ∀ p : ℕ, Nat.Prime p → ∃ F : Polynomial ℤ, F ≠ 0 ∧ ∀ (K : Type) [Field K] [NumberField K], let h := Module.finrank ℚ K; Odd h → ¬ p ∣ h → let T := (RatFunc.X : RatFunc K); let inc := algebraMap K (RatFunc K); let int := fun a : RatFunc K => ∃ k : K, IsIntegral ℤ k ∧ inc k = a; let rat := fun a : RatFunc K => ∃ f g : Polynomial ℤ, g ≠ 0 ∧ a = Polynomial.aeval T f / Polynomial.aeval T g; let B := Algebra.adjoin ℤ (insert T (insert (Polynomial.aeval T F)⁻¹ {a | int a})); let sol := fun (e : ℕ) (x y : RatFunc K) => let X := 31 + 219*x; let Y := 166 + 219*y; Y^2 = X^2*Y + 2*3^(12*(e+1))*X^3; ∃ A : Subalgebra ℤ (RatFunc K), A.FG ∧ (∀ k : K, inc k ∈ A ↔ IsIntegral ℤ k) ∧ IsFractionRing A (RatFunc K) ∧ A ≤ B ∧ (∀ z : RatFunc K, IsIntegral A z ↔ z ∈ B) ∧ (∀ e : ℕ, ∃ x ∈ B, ∃ y ∈ B, sol e x y) ∧ (∀ e : ℕ, ∀ x y, int x → int y → ¬ sol e x y) ∧ (∀ e : ℕ, ∀ x ∈ A, ∀ y ∈ A, sol e x y → rat x ∧ rat y) ∧ ∀ e : ℕ, Nonempty ({n : Fin (m+1) → ℤ // n 0 = (e:ℤ)+1 ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0} ≃ {v : RatFunc K × RatFunc K // v.1 ∈ A ∧ v.2 ∈ A ∧ sol e v.1 v.2})) := by
  classical
  intro m H hH p _
  refine ⟨FF m,FF_ne m,?_⟩
  intro K _ _ h hK _ T inc int rat B sol
  have hr : (iotaA K m).range = B := range_eq K m
  have hfr := fraction_both K m H
  refine ⟨small K m H,(ALoc_fg K m H).map _,small_consts K m H,hfr.1,?_,?_,?_,?_,?_,?_⟩
  · rw [← hr]
    exact small_le K m H
  · intro z
    rw [← hr]
    exact normalized K m H hfr.2 z
  · intro e
    let n : Fin (m+1) → ℤ := fun _ => 0
    rw [← hr]
    exact ⟨iota K m (xn K m e n),⟨_,rfl⟩,iota K m (yn K m e n),⟨_,rfl⟩,
      iota_sol K m e _ _ (sol_xy K m e n)⟩
  · rintro e _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact no_const K hK e x y hx hy
  · intro e x hx y hy hs
    obtain ⟨n,_,_,hn,hn'⟩ := recover K m H hK hH e x y hx hy hs
    rw [← hn,← hn']
    exact rational_xy K m e n
  · intro e
    let S := {n : Fin (m+1) → ℤ // n 0 = (e:ℤ)+1 ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0}
    let V := {v : RatFunc K × RatFunc K // v.1 ∈ small K m H ∧ v.2 ∈ small K m H ∧ sol e v.1 v.2}
    let f : S → V := fun n =>
      ⟨(iota K m (xn K m e n.val),iota K m (yn K m e n.val)),by
        obtain ⟨h₁,h₂⟩ := forward_mem K m H hH e n.val n.property.1 n.property.2
        exact ⟨(mem_small K m H _).mpr ⟨_,h₁,rfl⟩,(mem_small K m H _).mpr ⟨_,h₂,rfl⟩,
          iota_sol K m e _ _ (sol_xy K m e n.val)⟩⟩
    refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
    · intro n u hu
      have hv := congrArg Subtype.val hu
      exact Subtype.ext (forward_inj K m e n.val u.val n.property.1 u.property.1
        (iota_injective K m (congrArg Prod.fst hv)) (iota_injective K m (congrArg Prod.snd hv)))
    · rintro ⟨⟨x,y⟩,hx,hy,hs⟩
      obtain ⟨n,ha,hb,hc,hd⟩ := recover K m H hK hH e x y hx hy hs
      exact ⟨⟨n,ha,hb⟩,Subtype.ext (Prod.ext hc hd)⟩
