import Mathlib
import Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.StableLang
import Conjectures.LanglandsBridges.V4InnerSeparableEnvelopeBases
open Filter Topology TMA ResearchSupport.Defs.Ramanujan
namespace ITw
noncomputable section
open EnvB
section Lang
variable {K A T : Type} [Field K] [CommRing A] [Algebra K A]
open Polynomial in
lemma integralPowers [Nontrivial A] (D : Subalgebra K A) (W : Submodule D A) [IsNoetherian D W]
    (q : ℕ) (h : 1 < q) (x : A) (hx : ∀ n : ℕ, x ^ (q ^ n) ∈ W) :
    IsIntegral D x := by
  let u : ℕ → W := fun i => ⟨_,hx i⟩
  let Y : ℕ → Submodule D W := fun m => Submodule.span D (Set.range fun i : Fin m => u i)
  have hy : Monotone Y := by
    intro i j e
    apply Submodule.span_mono
    rintro _ ⟨t,rfl⟩
    exact ⟨t.castLE e,rfl⟩
  obtain ⟨m,hm⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian D W) ⟨Y,hy⟩
  have hu : u m ∈ Y m := by
    rw [show Y m = Y (m+1) from hm _ (Nat.le_succ _)]
    exact Submodule.subset_span ⟨Fin.last m,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hu
  let P := ∑ i : Fin m, C (c i) * X ^ (q ^ i.val)
  have hl : P.natDegree ≤ q ^ m - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    have e := Nat.pow_lt_pow_right h i.isLt
    omega
  have hp : 0 < q ^ m := pow_pos (by omega) _
  have hd : P.degree < ↑(q ^ m) := degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : P.natDegree < q ^ m))
  refine ⟨X ^ (q ^ m) - P, monic_X_pow_sub hd, ?_⟩
  change aeval x (X ^ (q ^ m) - P) = 0
  rw [map_sub,sub_eq_zero,map_pow,aeval_X]
  dsimp [P]
  rw [map_sum]
  calc
    x ^ (q ^ m) = (u m).val := rfl
    _ = _ := by
      rw [←hc,Submodule.coe_sum]
      simp only [Submodule.coe_smul,map_mul,map_pow,aeval_X,aeval_C,Algebra.smul_def,u]

lemma integralCoords [Nontrivial A] [Finite T] (D : Subalgebra K A) [IsNoetherianRing D]
    (p n : ℕ) [ExpChar A p] (hq : 1 < p ^ n)
    (u : T → A) (hu : ∀ i, u i ^ (p ^ n) ∈ Submodule.span D (Set.range u)) (i : T) :
    IsIntegral D (u i) := by
  let W := Submodule.span D (Set.range u)
  haveI : IsNoetherian D W := isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range u))
  have closed (a : A) (ha : a ∈ W) : a ^ (p ^ n) ∈ W := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact hu j
    | zero => rw [zero_pow (by omega : p ^ n ≠ 0)]; exact W.zero_mem
    | add x y _ _ hx hy => rw [add_pow_expChar_pow]; exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def,mul_pow,←map_pow,←Algebra.smul_def]
      exact W.smul_mem _ hx
  apply integralPowers D W _ hq
  intro m
  induction m with
  | zero =>
    rw [pow_zero,pow_one]
    exact Submodule.subset_span (Set.mem_range_self i)
  | succ m hm =>
    rw [pow_succ,pow_mul]
    exact closed _ hm

variable [IsDomain A] [IsNoetherianRing A]

lemma intInj (f : A →ₐ[K] A) [Algebra.IsIntegral f.range A] : Function.Injective f := by
  have aux (P : Ideal A) : P.IsPrime → ¬ P < Ideal.comap f P := by
    induction P using IsNoetherian.induction with
    | hgt P ih =>
      intro hp h
      have ht := Ideal.IsIntegral.under_lt_under (R:=f.range) h
      apply ih (Ideal.comap f P) h (Ideal.comap_isPrime f P)
      refine lt_of_le_of_ne (Ideal.comap_mono h.le) ?_
      intro e
      apply ht.not_ge
      intro x hx
      obtain ⟨u,rfl⟩ := f.rangeRestrict_surjective x
      change u ∈ Ideal.comap f P
      rw [e]
      exact hx
  rw [RingHom.injective_iff_ker_eq_bot]
  exact not_ne_iff.mp (fun h => aux ⊥ inferInstance (bot_lt_iff_ne_bot.mpr h))

lemma extendPoint [IsAlgClosed K] [Algebra.FiniteType K A]
    (f : A →ₐ[K] A) [Algebra.IsIntegral f.range A] (e : A →ₐ[K] K) :
    ∃ η : A →ₐ[K] K, ∀ t : A, η (f t) = e t := by
  let v : A ≃ₐ[K] f.range := AlgEquiv.ofBijective _ ⟨fun _ _ h => intInj f (congrArg Subtype.val h),
    f.rangeRestrict_surjective⟩
  let e' := e.comp v.symm.toAlgHom
  have h : RingHom.ker (algebraMap f.range A) ≤ RingHom.ker e' := by
    intro x hx
    have : x = 0 := Subtype.ext hx
    rw [this]
    exact zero_mem _
  haveI : (RingHom.ker e').IsPrime := Ideal.comap_isPrime e' ⊥
  obtain ⟨Q,hQ,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ h
  obtain ⟨g⟩ := pointK (K:=K) (A:=A ⧸ Q)
  let η := g.comp (Ideal.Quotient.mkₐ K Q)
  refine ⟨η,fun t => ?_⟩
  have he : t - algebraMap K A (e t) ∈ Q.comap f := by
    change v (t - algebraMap K A (e t)) ∈ Q.under f.range
    rw [hc]
    change e (v.symm (v _)) = 0
    rw [v.symm_apply_apply,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hz : η (f (t - algebraMap K A (e t))) = 0 := by
    change g (Ideal.Quotient.mk Q _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show f _ ∈ Q from he),map_zero]
  rw [map_sub,map_sub,AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_eq_zero] at hz
  exact hz

open MvPolynomial
variable [Finite T] {Y : Set (T → K)} [(vanI Y).IsPrime]
set_option maxHeartbeats 950000 in
lemma langAux [IsAlgClosed K] (p n : ℕ) [ExpChar K p] (hq : 1 < p ^ n)
    (P : T → R T K) (hp : ∀ x ∈ Y, (fun i => aeval x (P i)) ∈ Y)
    (h : ∀ i, ∃ (J : Type) (_ : Fintype J) (r s : J → T),
      ∀ x ∈ Y, x i ^ (p ^ n) = ∑ j, x (r j) * aeval x (P (s j)))
    (d : T → K) (hd : d ∈ Y) :
    ∃ x : T → K, (∀ f ∈ vanI Y, aeval x f = 0) ∧ (fun i => aeval x (P i)) = d := by
  let D := R T K ⧸ vanI Y
  let f : D →ₐ[K] D := opQ P hp
  let w := Ideal.Quotient.mkₐ K (vanI Y)
  let u : T → D := fun i => w (X i)
  haveI : IsNoetherianRing D := by unfold D; infer_instance
  haveI : IsNoetherianRing f.range := isNoetherianRing_of_surjective D _ f.rangeRestrict.toRingHom
    f.rangeRestrict_surjective
  haveI : ExpChar D p := by
    exact expChar_of_injective_ringHom (algebraMap K D).injective p
  have hpow (i : T) : u i ^ (p ^ n) ∈ Submodule.span f.range (Set.range u) := by
    obtain ⟨J,fin,r,s,h⟩ := h i
    have e : u i ^ (p ^ n) = ∑ j, f.rangeRestrict (u (s j)) • u (r j) := by
      have hw : ∀ t, f (u t) = w (P t) := by
        intro t
        change w (aeval P (X t)) = _
        rw [aeval_X]
      calc
        _ = w (∑ j, X (r j) * P (s j)) := by
          change w _ ^ _ = w _
          rw [←map_pow]
          apply Ideal.Quotient.eq.mpr
          apply memV.mpr
          intro x hx
          simp only [map_sub,map_pow,aeval_X,map_sum,map_mul,h x hx,sub_self]
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_mul,mul_comm]
          change _ = f (u (s j)) * u (r j)
          rw [hw]
    rw [e]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
  haveI : Algebra.IsIntegral f.range D := by
    constructor
    intro x
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (vanI Y) x
    change IsIntegral f.range (w t)
    induction t using MvPolynomial.induction_on with
    | C c =>
      change IsIntegral f.range (w (algebraMap K _ c))
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K f.range D]
      exact isIntegral_algebraMap
    | add a b ia ib =>
      rw [map_add]
      exact ia.add ib
    | mul_X a i ia =>
      rw [map_mul]
      exact ia.mul (integralCoords f.range p n hq u hpow i)
  obtain ⟨e,he⟩ := extendPoint f (evQ d hd)
  obtain ⟨x,hx,he'⟩ := zeroQ e
  refine ⟨x,hx,funext fun i => ?_⟩
  have hw := he (u i)
  change e (Ideal.Quotient.mk _ (aeval P (X i))) = aeval d (X i) at hw
  rw [aeval_X,aeval_X,he'] at hw
  exact hw
end Lang
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
def rotU {D : Type} [CommRing D] (ρ : Equiv.Perm I) : U I D →* U I D :=
  Units.map (Matrix.reindexRingEquiv D ρ).toMonoidHom

def sh {D : Type} [CommRing D] (ρ : Equiv.Perm I) (e : D →+* D) : U I D →* U I D :=
  (rotU ρ).comp (ICv.mp e)
lemma sh_val {D : Type} [CommRing D] (ρ : Equiv.Perm I) (e : D →+* D)
    (x : U I D) (i j : I) : (sh ρ e x).val i j = e (x.val (ρ.symm i) (ρ.symm j)) := rfl
lemma sh_inv {D : Type} [CommRing D] (ρ : Equiv.Perm I) (e : D →+* D)
    (x : U I D) (i j : I) : (sh ρ e x).inv i j = e (x.inv (ρ.symm i) (ρ.symm j)) := rfl
open MvPolynomial
def lpoly (ρ : Equiv.Perm I) (q : ℕ) : Z I → R (Z I) K := fun z =>
  if z.1 then ∑ k : I, X (false,z.2.1,k) * X (true,ρ.symm k,ρ.symm z.2.2) ^ q
  else ∑ k : I, X (false,ρ.symm z.2.1,ρ.symm k) ^ q * X (true,k,z.2.2)
lemma lpolyEval (ρ : Equiv.Perm I) (p n : ℕ) [ExpChar K p] (x : U I K) :
    (fun i => aeval (ICv.coord x) (lpoly ρ (p ^ n) i : R _ K)) =
      ICv.coord (x⁻¹ * sh ρ (iterateFrobenius K p n) x) := by
  funext ⟨b,i,j⟩
  cases b
  · change _ = ((sh ρ (iterateFrobenius K p n) x).inv * x.val) i j
    rw [Matrix.mul_apply]
    simp only [lpoly, Bool.false_eq_true, if_false, map_sum, map_mul, map_pow, aeval_X]
    rfl
  · change _ = (x.inv * (sh ρ (iterateFrobenius K p n) x).val) i j
    rw [Matrix.mul_apply]
    simp only [lpoly, if_true, map_sum, map_mul, map_pow, aeval_X]
    rfl

variable {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I K)}
set_option maxHeartbeats 1500000 in
lemma langC [IsAlgClosed K] [(vanI (pts H)).IsPrime]
    (hg : ∀ x, x ∈ H ↔ ICv.good S x) (p n : ℕ) [ExpChar K p] (hq : 1 < p ^ n)
    (ρ : Equiv.Perm I)
    (hs : ∀ x ∈ H, sh ρ (iterateFrobenius K p n) x ∈ H) (d : U I K) (hd : d ∈ H) :
    ∃ a ∈ H, sh ρ (iterateFrobenius K p n) a = a * d := by
  let P := lpoly (K:=K) ρ (p ^ n)
  let F := sh ρ (iterateFrobenius K p n)
  have hp : ∀ x ∈ pts H, (fun i => aeval x (P i)) ∈ pts H := by
    rintro _ ⟨x,hx,rfl⟩
    rw [show P = _ from rfl,lpolyEval]
    exact ⟨_,H.mul_mem (H.inv_mem hx) (hs x hx),rfl⟩
  have hj : ∀ z : Z I, ∃ (J : Type) (_ : Fintype J) (r s : J → Z I),
      ∀ x ∈ pts H, x z ^ (p ^ n) = ∑ j, x (r j) * aeval x (P (s j)) := by
    rintro ⟨b,i,j⟩
    cases b
    · refine ⟨I,inferInstance,fun k => (false,k,ρ j),fun k => (false,ρ i,k),?_⟩
      rintro _ ⟨x,hx,rfl⟩
      let y := x⁻¹ * F x
      have e : F x = x * y := (mul_inv_cancel_left _ _).symm
      have w := lpolyEval ρ p n x
      have ew : (F x).inv (ρ i) (ρ j) = x.inv i j ^ p ^ n := by
        rw [sh_inv,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
        rfl
      change x.inv i j ^ _ = _
      rw [←ew,e]
      change (y.inv * x.inv) _ _ = _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm]
      exact congrArg (fun z => x.inv k (ρ j) * z) (congrFun w (false,ρ i,k)).symm
    · refine ⟨I,inferInstance,fun k => (true,ρ i,k),fun k => (true,k,ρ j),?_⟩
      rintro _ ⟨x,hx,rfl⟩
      let y := x⁻¹ * F x
      have e : F x = x * y := (mul_inv_cancel_left _ _).symm
      have w := lpolyEval ρ p n x
      have ew : (F x).val (ρ i) (ρ j) = x.val i j ^ p ^ n := by
        rw [sh_val,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
        rfl
      change x.val i j ^ _ = _
      rw [←ew,e]
      change (x.val * y.val) _ _ = _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun z => x.val (ρ i) k * z) (congrFun w (true,k,ρ j)).symm
  obtain ⟨x,hx,he⟩ := langAux p n hq P hp hj (ICv.coord d) ⟨_,hd,rfl⟩
  obtain ⟨a,ha,rfl⟩ := isPoint hg x hx
  have e : a⁻¹ * F a = d := by
    have w := (lpolyEval ρ p n a).symm.trans he
    apply Units.ext
    ext i j
    exact congrFun w (true,i,j)
  exact ⟨a,(hg a).mpr ha,by rw [←e,mul_inv_cancel_left]⟩

open Polynomial in
lemma addLang [IsAlgClosed K] {D : Type} [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] {q : ℕ} (hq : 1 < q) (F : D →+ D)
    (hf : ∀ (a : K) (x : D), F (a • x) = (a ^ q) • F x)
    (hi : Function.Injective F) (x : D) : ∃ y, F y - y = x := by
  let e := AddEquiv.ofBijective F ⟨hi,GD.semi_surj q hq F hf hi⟩
  have hx : x ∈ Submodule.span K {t | e t = t} := by rw [DGL.lang q hq e hf];trivial
  suffices ∀ a : K, ∃ y, F y - y = a • x by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem t ht =>
    change F t = t at ht
    intro a
    have hd : (Polynomial.X ^ q - (Polynomial.X + Polynomial.C a)).degree ≠ 0 := by
      rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
      · exact_mod_cast (by omega : q ≠ 0)
      rw [degree_X_pow,degree_X_add_C]
      exact_mod_cast hq
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_root _ hd
    rw [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] at hb
    exact ⟨b • t,by rw [hf,ht,hb,add_smul,add_sub_cancel_left]⟩
  | zero => exact fun _ => ⟨0,by simp⟩
  | add u v _ _ hu hv =>
    intro a
    obtain ⟨b,hb⟩ := hu a
    obtain ⟨c,hc⟩ := hv a
    exact ⟨b+c,by rw [map_add,smul_add,←hb,←hc];abel⟩
  | smul c u _ hu =>
    intro a
    rw [smul_smul]
    exact hu _
abbrev PS (K : Type) [Field K] := PowerSeries K
section Series
open PowerSeries
abbrev Jm (K : Type) [Field K] (m : ℕ) := Ideal.span ({(PowerSeries.X : PS K)^m} : Set (PS K))
abbrev bar (K : Type) [Field K] (m : ℕ) := Ideal.Quotient.mk (Jm K m)
abbrev bx (K I : Type) [Field K] [Fintype I] [DecidableEq I] (m : ℕ) :=
  ICv.mp (I:=I) (R:=PS K) (T:=PS K ⧸ Jm K m) (bar K m)
lemma barEq (m : ℕ) (x y : PS K) :
    bar K m x = bar K m y ↔ ∀ n < m, coeff n x = coeff n y := by
  simp only [bar,Jm,Ideal.Quotient.eq,Ideal.mem_span_singleton,X_pow_dvd_iff,map_sub,sub_eq_zero]
lemma bxEq (m : ℕ) (x y : U I (PS K)) :
    bx K I m x = bx K I m y ↔ ∀ i j, bar K m (x.val i j) = bar K m (y.val i j) := by
  constructor
  · exact fun h i j => congrArg (fun z => z.val i j) h
  · exact fun h => Units.ext (Matrix.ext h)

def layer (m : ℕ) (x : U I (PS K)) := Matrix.of fun i j => coeff m (x.val i j)
lemma layerId {m : ℕ} (hm : 0 < m) : layer m (1 : U I (PS K)) = 0 := by
  ext i j
  simp [layer,Matrix.one_apply,PowerSeries.coeff_one,hm.ne',apply_ite]
lemma layerMul {m : ℕ} (hm : 0 < m) {x y : U I (PS K)}
    (hx : bx K I m x = 1) (hy : bx K I m y = 1) :
    layer m (x * y) = layer m x + layer m y := by
  have aux (a b : PS K) (ha : bar K m a = 0) (hb : bar K m b = 0) :
      coeff m (a*b) = 0 := by
    have ea : PowerSeries.X ^ m ∣ a := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    have eb : PowerSeries.X ^ m ∣ b := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hb)
    exact X_pow_dvd_iff.mp (by rw [pow_add];exact mul_dvd_mul ea eb : PowerSeries.X ^ (m+m) ∣ a*b)
      _ (by omega)
  have sub {z : U I (PS K)} (hz : bx K I m z = 1) (i j : I) :
      bar K m ((z.val - 1) i j) = 0 := by
    rw [Matrix.sub_apply,map_sub,sub_eq_zero]
    exact (bxEq m z 1).mp (hz.trans (map_one (bx K I m)).symm) i j
  have he : (x*y).val = x.val + y.val - 1 + ((x.val - 1)*(y.val - 1)) := by
    rw [Units.val_mul]
    rw [sub_mul,mul_sub,one_mul,mul_one];abel
  ext i j
  change coeff m ((x*y).val i j) = coeff m (x.val i j) + coeff m (y.val i j)
  rw [he,Matrix.add_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,map_add,map_sub,map_add,map_sum,
    Finset.sum_eq_zero (fun k _ => aux _ _ (sub hx i k) (sub hy k j))]
  have h := congrArg (fun z => z i j) (layerId (I:=I) (K:=K) hm)
  change coeff m ((1 : M I (PS K)) i j) = 0 at h
  rw [h,sub_zero,add_zero]

variable {A : Subgroup (U I (PS K))} {m : ℕ}
def sStable (A : Subgroup (U I (PS K))) :=
  ∀ (c : K) x, x ∈ A → ICv.mp (PowerSeries.rescale c) x ∈ A
def fStable (A : Subgroup (U I (PS K))) (ρ : Equiv.Perm I) (f : K →+* K) :=
  ∀ x ∈ A, sh ρ (PowerSeries.map f) x ∈ A
lemma rescaleLayer (c : K) (x : U I (PS K)) (m : ℕ) :
    layer m (ICv.mp (PowerSeries.rescale c) x) = (c ^ m) • layer m x := by
  ext i j
  exact PowerSeries.coeff_rescale _ c m

lemma reduceScale (c : K) {x : U I (PS K)} (hx : bx K I m x = 1) :
    bx K I m (ICv.mp (PowerSeries.rescale c) x) = 1 := by
  let r := ICv.mp (I:=I) (PowerSeries.rescale c)
  change bx K I m (r x) = 1
  rw [←map_one (bx K I m),←map_one r,bxEq]
  intro i j
  apply (barEq _ _ _).mpr
  intro l hl
  rw [show (r x).val i j = PowerSeries.rescale c (x.val i j) from rfl,
    show (r 1).val i j = PowerSeries.rescale c ((1 : U I (PS K)).val i j) from rfl,
    PowerSeries.coeff_rescale,PowerSeries.coeff_rescale]
  exact congrArg _ ((barEq _ _ _).mp ((bxEq m x 1).mp (hx.trans (map_one (bx K I m)).symm) i j) l hl)
def spaceW [IsAlgClosed K] (hs : sStable A) (hm : 0 < m) : Submodule K (M I K) := by
  refine ⟨⟨⟨{y | ∃ x ∈ A, bx K I m x = 1 ∧ layer m x = y},?_⟩,?_⟩,?_⟩
  ·
    rintro u v ⟨x,hx,ex,rfl⟩ ⟨y,hy,ey,rfl⟩
    exact ⟨x*y,A.mul_mem hx hy,by rw [map_mul,ex,ey,one_mul],layerMul hm ex ey⟩
  · exact ⟨1,A.one_mem,map_one _,layerId hm⟩
  · rintro c u ⟨x,hx,ex,rfl⟩
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq c hm
    exact ⟨_,hs t x hx,reduceScale t ex,by rw [rescaleLayer,ht]⟩
def semi (ρ : Equiv.Perm I) (f : K →+* K) : M I K →+ M I K :=
  ((Matrix.reindexRingEquiv K ρ).toRingHom.comp f.mapMatrix).toAddMonoidHom
lemma semiLayer (ρ : Equiv.Perm I) (f : K →+* K) (x : U I (PS K)) (m : ℕ) :
    layer m (sh ρ (PowerSeries.map f) x) = semi ρ f (layer m x) := by
  ext i j
  exact PowerSeries.coeff_map f m _
lemma bxLayer {x y : U I (PS K)} :
    bx K I m x = bx K I m y ↔ ∀ l < m, layer l x = layer l y := by
  rw [bxEq]
  constructor
  · intro h l hl
    apply Matrix.ext
    intro i j
    exact (barEq _ _ _).mp (h i j) l hl
  · intro h i j
    exact (barEq _ _ _).mpr fun l hl => congrArg (fun z => z i j) (h l hl)
lemma semiB (ρ : Equiv.Perm I) (f : K →+* K) {x y : U I (PS K)}
    (h : bx K I m x = bx K I m y) :
    bx K I m (sh ρ (PowerSeries.map f) x) = bx K I m (sh ρ (PowerSeries.map f) y) := by
  apply bxLayer.mpr
  intro l hl
  rw [semiLayer,semiLayer,bxLayer.mp h l hl]
lemma semiOne (ρ : Equiv.Perm I) (f : K →+* K) {x : U I (PS K)}
    (h : bx K I m x = 1) : bx K I m (sh ρ (PowerSeries.map f) x) = 1 := by
  have w := semiB ρ f (h.trans (map_one (bx K I m)).symm)
  rwa [map_one,map_one] at w
lemma liftSemi [IsAlgClosed K] (hs : sStable A) (hm : 0 < m)
    (ρ : Equiv.Perm I) (p n : ℕ) [ExpChar K p] (hq : 1 < p ^ n)
    (hf : fStable A ρ (iterateFrobenius K p n)) (e : U I (PS K)) (he : e ∈ A) (ee : bx K I m e = 1) :
    ∃ z ∈ A, bx K I m z = 1 ∧ layer m (sh ρ (PowerSeries.map (iterateFrobenius K p n)) z)
      + layer m e = layer m z := by
  let f := iterateFrobenius K p n
  let W := spaceW hs hm
  have h (x : M I K) (hx : x ∈ W) : semi ρ f x ∈ W := by
    obtain ⟨u,hu,eu,rfl⟩ := hx
    exact ⟨_,hf u hu,semiOne _ _ eu,semiLayer ρ f u _⟩
  let F : W →+ W := ((semi ρ f).comp W.subtype.toAddMonoidHom).codRestrict W.toAddSubmonoid
    fun x => h x.val x.property
  have hF (a : K) (x : W) : F (a • x) = (a ^ (p ^ n)) • F x := by
    apply Subtype.ext
    ext i j
    exact map_mul f a (x.val (ρ.symm i) (ρ.symm j))
  have hI : Function.Injective F := by
    intro x y heq
    apply Subtype.ext
    ext i j
    have heq' := congrArg (fun u : W => u.val (ρ i) (ρ j)) heq
    change f (x.val (ρ.symm (ρ i)) (ρ.symm (ρ j))) = f (y.val (ρ.symm (ρ i)) (ρ.symm (ρ j))) at heq'
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at heq'
    exact f.injective heq'
  let a : W := ⟨layer m e,e,he,ee,rfl⟩
  obtain ⟨b,hb⟩ := addLang hq F hF hI (-a)
  obtain ⟨z,hz,ez,lz⟩ := b.property
  refine ⟨z,hz,ez,?_⟩
  rw [semiLayer,lz]
  have h' : F b + a = b := by rw [sub_eq_iff_eq_add.mp hb]; abel
  exact congrArg Subtype.val h'

lemma bxSub {x y : U I (PS K)} (h : bx K I m x = bx K I m y) {l : ℕ} (hl : l ≤ m) :
    bx K I l x = bx K I l y :=
  bxLayer.mpr fun _ e => bxLayer.mp h _ (e.trans_le hl)

lemma bxSucc {x y : U I (PS K)} (h : bx K I m x = bx K I m y)
    (e : layer m x = layer m y) : bx K I (m+1) x = bx K I (m+1) y := by
  refine bxLayer.mpr fun t ht => ?_
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hl|rfl
  · exact bxLayer.mp h _ hl
  exact e
lemma bxOne {x y : U I (PS K)} :
    bx K I 1 x = bx K I 1 y ↔ ICv.mp PowerSeries.constantCoeff x = ICv.mp PowerSeries.constantCoeff y := by
  rw [bxLayer]
  have e : ∀ z : U I (PS K), layer 0 z = (ICv.mp PowerSeries.constantCoeff z).val := by
    intro z
    ext i j
    exact congrFun PowerSeries.coeff_zero_eq_constantCoeff (z.val i j)
  constructor
  · intro h
    exact Units.ext ((e x).symm.trans ((h 0 (by decide)).trans (e y)))
  · intro h l hl
    rw [show l = 0 from by omega,e,h,e]

lemma liftStep [IsAlgClosed K] (hs : sStable A) (hm : 0 < m)
    (ρ : Equiv.Perm I) (p n : ℕ) [ExpChar K p] (hq : 1 < p ^ n)
    (hf : fStable A ρ (iterateFrobenius K p n)) {d : U I (PS K)} (hd : d ∈ A)
    (a : U I (PS K)) (ha : a ∈ A)
    (e0 : bx K I m (sh ρ (PowerSeries.map (iterateFrobenius K p n)) a) = bx K I m (a * d)) :
    ∃ b ∈ A, bx K I (m+1) (sh ρ (PowerSeries.map (iterateFrobenius K p n)) b) =
      bx K I (m+1) (b * d) ∧ bx K I m b = bx K I m a := by
  let f := iterateFrobenius K p n
  let F := sh ρ (PowerSeries.map f)
  let e := F a * (a * d)⁻¹
  have he : e ∈ A := A.mul_mem (hf a ha) (A.inv_mem (A.mul_mem ha hd))
  have ee : bx K I m e = 1 := by
    rw [show e = _ from rfl,map_mul,map_inv,show bx K I m (F a) = _ from e0,mul_inv_cancel]
  obtain ⟨z,hz,ez,lz⟩ := liftSemi hs hm ρ p n hq hf e he ee
  refine ⟨z*a,A.mul_mem hz ha,?_,by rw [map_mul,ez,one_mul]⟩
  have ez' := semiOne ρ f ez
  have t : bx K I (m+1) (F z * e) = bx K I (m+1) z :=
    bxSucc (by rw [map_mul,ez',ee,one_mul,ez]) ((layerMul hm ez' ee).trans lz)
  have u : F a = e * (a*d) := (inv_mul_cancel_right (F a) (a*d)).symm
  change bx K I (m+1) (F (z*a)) = _
  rw [map_mul F,u,←mul_assoc,map_mul,t,mul_assoc z a d,map_mul _ z]

lemma sepBar {x y : PS K} (h : ∀ n : ℕ, bar K (n+1) x = bar K (n+1) y) : x = y := by
  ext n
  exact (barEq _ _ _).mp (h n) n (Nat.lt_succ_self _)

lemma sepBx {x y : U I (PS K)} (h : ∀ n : ℕ, bx K I (n+1) x = bx K I (n+1) y) : x = y := by
  apply Units.ext
  apply Matrix.ext; intro i j
  exact sepBar fun n => (bxEq _ _ _).mp (h n) i j
lemma completeBx (a : ℕ → U I (PS K))
    (ha : ∀ n, bx K I (n+1) (a (n+1)) = bx K I (n+1) (a n)) :
    ∃ x, ∀ n, bx K I (n+1) x = bx K I (n+1) (a n) := by
  have hab (n t : ℕ) (h : n ≤ t) :
      bx K I (n+1) (a t) = bx K I (n+1) (a n) := by
    induction t, h using Nat.le_induction with
    | base => rfl
    | succ t h ih => exact (bxSub (ha t) (by omega : n + 1 ≤ t + 1)).trans ih
  let b (s : Bool) := Matrix.of fun i j =>
    PowerSeries.mk fun m => coeff m (ICv.coord (a m) (s,i,j))
  have eb (s : Bool) (n : ℕ) : (bar K (n+1)).mapMatrix (b s) =
      (bar K (n+1)).mapMatrix (mat (ICv.coord (a n)) s) := by
    apply Matrix.ext
    intro i j
    apply (barEq _ _ _).mpr
    intro t ht
    have e := hab t n (by omega)
    change coeff t (PowerSeries.mk fun r => coeff r (ICv.coord (a r) (s,i,j))) = _
    rw [PowerSeries.coeff_mk]
    cases s
    · have e' : bx K I (t+1) (a n)⁻¹ = bx K I (t+1) (a t)⁻¹ := by rw [map_inv,map_inv,e]
      exact congrArg (fun z => z i j) (bxLayer.mp e'.symm _ (Nat.lt_succ_self t))
    · exact congrArg (fun z => z i j) (bxLayer.mp e.symm _ (Nat.lt_succ_self t))
  have prod (s : Bool) : b s * b (!s) = 1 := by
    apply Matrix.ext
    intro i j
    apply sepBar
    intro n
    have ex : mat (ICv.coord (a n)) s * mat (ICv.coord (a n)) (!s) = 1 := by
      cases s
      · exact (a n).inv_val
      · exact (a n).val_inv
    let f := (bar K (n+1)).mapMatrix (m:=I)
    have e : f (b s * b (!s)) = f 1 := by rw [map_mul,eb,eb,←map_mul,ex]
    exact congrArg (fun z => z i j) e
  refine ⟨⟨b true,b false,prod true,prod false⟩,fun n => Units.ext (eb true n)⟩

def closedA (A : Subgroup (U I (PS K))) :=
  ∀ x, (∀ n : ℕ, ∃ y ∈ A, bx K I (n+1) x = bx K I (n+1) y) → x ∈ A
set_option maxHeartbeats 1200000 in
lemma seriesLang [IsAlgClosed K] [(vanI (pts H)).IsPrime]
    (hg : ∀ x, x ∈ H ↔ ICv.good S x) (ρ : Equiv.Perm I)
    (p n : ℕ) [ExpChar K p] (hq : 1 < p ^ n)
    (hc : ∀ x ∈ H, sh ρ (iterateFrobenius K p n) x ∈ H)
    (hs : sStable A) (hf : fStable A ρ (iterateFrobenius K p n)) (hl : closedA A)
    (hb : ∀ x ∈ H, ICv.mp PowerSeries.C x ∈ A)
    (d : U I (PS K)) (hd : d ∈ A) (hd0 : ICv.mp PowerSeries.constantCoeff d ∈ H) :
    ∃ x ∈ A, sh ρ (PowerSeries.map (iterateFrobenius K p n)) x = x * d := by
  let f := iterateFrobenius K p n
  let F := sh ρ (PowerSeries.map f)
  let ok (t : ℕ) (x : U I (PS K)) := x ∈ A ∧ bx K I (t+1) (F x) = bx K I (t+1) (x*d)
  have init : ∃ x, ok 0 x := by
    obtain ⟨x,hx,ex⟩ := langC hg p n hq ρ hc _ hd0
    refine ⟨_,hb x hx,bxOne.mpr ?_⟩
    have e : ICv.mp PowerSeries.constantCoeff (ICv.mp PowerSeries.C x) = x := by
      apply Units.ext
      ext i j
      exact PowerSeries.constantCoeff_C _
    rw [map_mul,e,←ex]
    apply Units.ext
    ext i j
    change PowerSeries.constantCoeff ((PowerSeries.map f) (PowerSeries.C _)) = _
    rw [PowerSeries.map_C,PowerSeries.constantCoeff_C]
    rfl
  have step (t : ℕ) (x : {x // ok t x}) : ∃ y : {x // ok (t+1) x},
      bx K I (t+1) y.val = bx K I (t+1) x.val := by
    obtain ⟨y,hy,ey,ey'⟩ := liftStep hs (Nat.succ_pos t) ρ p n hq hf hd x.val x.property.1 x.property.2
    exact ⟨⟨y,hy,ey⟩,ey'⟩
  let a : ∀ t : ℕ, {x // ok t x} := Nat.rec (motive:=fun t => {x // ok t x})
    (⟨init.choose,init.choose_spec⟩) fun t x => (step t x).choose
  obtain ⟨x,hx⟩ := completeBx (fun t => (a t).val) (fun t => (step t (a t)).choose_spec)
  refine ⟨x,hl x (fun t => ⟨_,(a t).property.1,hx t⟩),sepBx fun t => ?_⟩
  exact (semiB ρ f (hx t)).trans ((a t).property.2.trans (by rw [map_mul,map_mul,hx]))
end Series

section Transfer
variable {L : Type} [Field L] [IsAlgClosed K]
set_option maxHeartbeats 1200000 in
lemma vanK [Algebra K L] (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (x : U I L) (hx : ICv.good S x) (f : R (Z I) K) (hf : f ∈ vanI (pts H)) :
    aeval (ICv.coord x) f = 0 := by
  classical
  by_contra he
  let t := aeval (ICv.coord x) f
  let D := insert t⁻¹ (Set.range (ICv.coord x))
  let A := Algebra.adjoin K D
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  let i := A.val.toRingHom
  obtain ⟨a,ha⟩ := ICv.lift A x (fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Set.mem_range_self z)))
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  have aa : ICv.good S a := fun p hp => inj (by rw [ICv.evmap,show ICv.mp i a = x from ha,hx p hp,map_zero])
  obtain ⟨φ⟩ := pointK (K:=K) (A:=A)
  have h₀ : φ (aeval (ICv.coord a) f) = 0 := by
    rw [pointEv]
    exact memI.mp hf _ ((hg _).mpr (ICv.go _ aa))
  let u : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have m : aeval (ICv.coord a) f * u = 1 := by
    apply inj
    rw [map_mul,map_one]
    change A.val (aeval (ICv.coord a) f) * t⁻¹ = 1
    rw [pointEv,ha]
    exact mul_inv_cancel₀ he
  have e := congrArg φ m
  rw [map_mul,h₀,zero_mul,map_one] at e
  exact zero_ne_one e
variable {D D' : Type} [CommRing D] [CommRing D']
lemma goodOfMap (e : D →+* D') (hi : Function.Injective e) (x : U I D) :
    ICv.good S (ICv.mp e x) ↔ ICv.good S x := by
  refine ⟨fun h f hf => hi ?_,ICv.go e⟩
  rw [map_zero,ICv.evmap,h _ hf]
lemma pull (e : D →+* K) (H : Subgroup (U I K)) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (hi : Function.Injective e) (x : U I D) : x ∈ H.comap (ICv.mp e) ↔ ICv.good S x :=
  (hg _).trans (goodOfMap e hi x)
lemma mpInj (e : D →+* D') (hi : Function.Injective e) : Function.Injective (ICv.mp (I:=I) e) := by
  intro x y h
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact hi (congrArg (fun z => z.val i j) h)
lemma mpComp {L : Type} [CommRing L] (e : D →+* D') (f : D' →+* L) (x : U I D) :
    ICv.mp f (ICv.mp e x) = ICv.mp (f.comp e) x := by
  apply Units.ext
  rfl
lemma rotGood (ρ : Equiv.Perm I) (e : D →+* D') (hi : Function.Injective e)
    (h : ∀ x : U I D', ICv.good S x → ICv.good S (rotU ρ x))
    (x : U I D) (hx : ICv.good S x) : ICv.good S (rotU ρ x) := by
  apply (goodOfMap e hi _).mp
  rw [show ICv.mp e (rotU ρ x) = rotU ρ (ICv.mp e x) by apply Units.ext; rfl]
  exact h _ (ICv.go e hx)

lemma primeK {G : Subgroup (U I L)} [(vanI (pts G)).IsPrime]
    (e : K →+* L) (hg : ∀ x, x ∈ G ↔ ICv.good S x)
    (h : ∀ x, x ∈ H ↔ ICv.good S x) : (vanI (pts H)).IsPrime := by
  letI := e.toAlgebra
  have v (P : R (Z I) K) : P ∈ vanI (pts H) ↔ MvPolynomial.map e P ∈ vanI (pts G) := by
    rw [memI (H:=G)]
    have eq (x : U I L) : aeval (ICv.coord x) (MvPolynomial.map e P) = aeval (ICv.coord x) P := by
      rw [aeval_eq_eval,eval_map]
      rfl
    simp only [eq]
    refine ⟨fun hp x hx => vanK h x ((hg x).mp hx) _ hp,fun hp => memI.mpr ?_⟩
    intro x hx
    apply e.injective
    rw [map_zero]
    let u := IsScalarTower.toAlgHom K K L
    exact (pointEv u x P).trans (hp _ ((hg _).mpr (ICv.go e ((h _).mp hx))))
  apply Ideal.isPrime_iff.mpr
  refine ⟨?_,?_⟩
  · intro he
    have t : (1 : R (Z I) K) ∈ vanI (pts H) := by rw [he];trivial
    exact one_ne_zero ((map_one _).symm.trans (memI.mp t 1 H.one_mem))
  intro a b
  rw [v,v,v,map_mul]
  exact Ideal.IsPrime.mem_or_mem inferInstance

def rotZ' (ρ : Equiv.Perm I) (z : Z I) : Z I := (z.1,ρ.symm z.2.1,ρ.symm z.2.2)
lemma rotField (ρ : Equiv.Perm I) (e : K →+* L) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (h : ∀ x ∈ H, rotU ρ x ∈ H)
    (x : U I L) (hx : ICv.good S x) : ICv.good S (rotU ρ x) := by
  letI := e.toAlgebra
  intro f hf
  let P := rename (rotZ' ρ) (MvPolynomial.map (algebraMap ℤ K) f)
  have ev {L : Type} [Field L] [Algebra K L] (y : U I L) :
      aeval (ICv.coord y) P = ICv.ev (rotU ρ y) f := by
    unfold P
    have ej : (ICv.coord y ∘ rotZ' ρ) = ICv.coord (rotU ρ y) := by
      funext ⟨b,i,j⟩
      cases b <;> rfl
    rw [aeval_rename,ej,aeval_map_algebraMap]
    rfl
  rw [←ev]
  apply vanK hg x hx P
  refine memI.mpr fun y hy => ?_
  rw [ev]
  exact ((hg _).mp (h _ hy)) _ hf

variable {J : Type} [Fintype J]
structure Rec (H : Subgroup (U I K)) (b l : J → M I K) : Prop where
  images : ∀ t, ∃ x ∈ H, x.val = b t
  sum : ∀ x ∈ H, lin b (fun t => proj (l t) x.val) = x.val

lemma makeRec (H : Subgroup (U I K)) :
    ∃ (J : Type) (_ : Fintype J) (b l : J → M I K), Rec H b l := by
  classical
  obtain ⟨J,hJ,hsp,hi⟩ := exists_linearIndependent K (Set.range (fun x : H => x.val.val))
  letI := hi.finite
  letI : Fintype J := Fintype.ofFinite _
  let b : J → M I K := Subtype.val
  let u := Fintype.linearCombination K b
  have hu : Function.Injective u := linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  obtain ⟨r,he⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let l : J → M I K := fun q => Matrix.of fun s t => r (Matrix.single s t 1) q
  refine ⟨J,inferInstance,b,l,⟨?_,?_⟩⟩
  · intro t
    obtain ⟨x,ex⟩ := hJ t.property
    exact ⟨_,x.property,ex⟩
  intro x hx
  have hm : x.val ∈ Submodule.span K (Set.range b) := by
    rw [show Set.range b = J from Subtype.range_val,hsp]
    exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  have ec : u c = x.val := hc
  have hr : r x.val = c := ec ▸ LinearMap.congr_fun he c
  rw [show (fun t => proj (l t) x.val) = c by rw [←hr]; exact funext fun t => projs r _ _]
  exact hc

variable {b l : J → M I K}
lemma Rec.gen (h : Rec H b l) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (e : K →+* L) (x : U I L) (hx : ICv.good S x) :
    lin (e.mapMatrix ∘ b) (fun t => proj (e.mapMatrix (l t)) x.val) = x.val := by
  classical
  letI := e.toAlgebra
  ext i j
  have he : recon b l i j ∈ vanI (pts H) := by
    refine memI.mpr fun y hy => ?_
    rw [evalRecon]
    change lin b (fun t => proj (l t) y.val) i j - y.val i j = 0
    rw [h.sum y hy,sub_self]
  have he' := vanK hg x hx _ he
  rw [evalRecon,sub_eq_zero] at he'
  exact he'

lemma Rec.span {F : Type} [Field F] {H' : Subgroup (U I (B F))} (h : Rec H b l)
    (hg : ∀ x, x ∈ H ↔ ICv.good S x) (hg' : ∀ x, x ∈ H' ↔ ICv.good S x)
    (e : K →+* B F) (x : M I (B F)) (hx : x ∈ alg H') :
    lin (e.mapMatrix ∘ b) (fun t => proj (e.mapMatrix (l t)) x) = x := by
  induction hx using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨y,rfl⟩ := h'
    exact h.gen hg e _ ((hg' _).mp y.property)
  | zero => simp [lin,proj]
  | add x y _ _ ex ey =>
    simp only [lin,proj,Matrix.add_apply,add_mul,Finset.sum_add_distrib,add_smul] at ex ey ⊢
    rw [ex,ey]
  | smul a x _ ex =>
    simp only [lin,proj,Matrix.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,←smul_smul,←Finset.smul_sum] at ex ⊢
    rw [ex]
end Transfer

section Test
open PowerSeries
variable {e : ℕ} {L : Type} [Field L] {D : Type} [CommRing D]
abbrev spr (K : Type) [Field K] {e : ℕ} (he : e ≠ 0) : Subring (PS K) :=
  (PowerSeries.expand (R:=K) e he).toRingHom.range
lemma sparse {x : PS K} (he : e ≠ 0) :
    x ∈ spr K he ↔ ∀ m : ℕ, ¬ e ∣ m → coeff m x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩ m h
    exact PowerSeries.coeff_expand_of_not_dvd e he z h
  · intro h
    let z := PowerSeries.mk fun n => coeff (e*n) x
    refine ⟨z,?_⟩
    change PowerSeries.expand e he z = x
    ext m
    by_cases hm : e ∣ m
    · obtain ⟨n,rfl⟩ := hm
      rw [PowerSeries.coeff_expand_mul]
      exact PowerSeries.coeff_mk _ _
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hm,h m hm]

def liftK (u : PS K →+* L) := u.comp PowerSeries.C
abbrev rootRing (u : PS K →+* L) {e : ℕ} (he : e ≠ 0) := (spr K he).map u
def rm (R : Subring D) (z : M I D) := ∀ i j, z i j ∈ R
variable {u : PS K →+* L}
lemma rm.mul {R : Subring D} {x y : M I D} (hx : rm R x) (hy : rm R y) :
    rm R (x*y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact R.sum_mem fun k _ => R.mul_mem (hx i k) (hy k j)
lemma rm.map (he : e ≠ 0) (u : PS K →+* L) {x : M I (PS K)}
    (h : rm (spr K he) x) : rm (rootRing u he) (u.mapMatrix x) :=
  fun i j => ⟨_,h i j,rfl⟩
lemma rm.ofmap (he : e ≠ 0) (hu : Function.Injective u) {x : M I (PS K)}
    (h : rm (rootRing u he) (u.mapMatrix x)) : rm (spr K he) x := by
  intro i j
  obtain ⟨_,hz,he'⟩ := h i j
  exact (hu he') ▸ hz
lemma constSparse (he : e ≠ 0) (x : K) : PowerSeries.C x ∈ spr K he :=
  (sparse he).mpr fun m h => by
    rw [PowerSeries.coeff_C,if_neg (show m ≠ 0 from fun hm => h (hm ▸ dvd_zero _))]
lemma rm.const (he : e ≠ 0) (x : M I K) :
    rm (spr K he) (PowerSeries.C.mapMatrix x) := fun i j => constSparse he (x i j)
lemma rm.const' (he : e ≠ 0) (u : PS K →+* L) (x : M I K) :
    rm (rootRing u he) ((liftK u).mapMatrix x) :=
  (rm.const he x).map he u

variable {J : Type} [Fintype J] {b l : J → M I K}
lemma rm.proj {R : Subring L} {x y : M I L} (hx : rm R x) (hy : rm R y) :
    TMA.proj x y ∈ R :=
  R.sum_mem fun i _ => R.sum_mem fun j _ => R.mul_mem (hy i j) (hx i j)
lemma rm.lin {R : Subring L} {z : J → M I L} {c : J → L}
    (hz : ∀ j, rm R (z j)) (hc : ∀ t, c t ∈ R) : rm R (TMA.lin z c) := by
  intro i j
  simp only [TMA.lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact R.sum_mem fun k _ => R.mul_mem (hc k) (hz k i j)
def Test (H : Subgroup (U I K)) {e : ℕ} (he : e ≠ 0) (a : U I (PS K)) :=
  ∀ x ∈ H, rm (spr K he) (a⁻¹ * ICv.mp PowerSeries.C x * a).val

lemma recCj (he : e ≠ 0) (u : PS K →+* L) (a : U I L)
    (h : ∀ j, rm (rootRing u he) (cj a ((liftK u).mapMatrix (b j))))
    (z : M I L) (hz : rm (rootRing u he) z)
    (h' : lin ((liftK u).mapMatrix ∘ b) (fun t => proj ((liftK u).mapMatrix (l t)) z) = z) :
    rm (rootRing u he) (cj a z) := by
  rw [←h',cj_lin]
  exact rm.lin h (fun t => (rm.const' he u (l t)).proj hz)

lemma Test.base {he : e ≠ 0} {a : U I (PS K)} (h : Test H he a)
    (r : Rec H b l) (u : PS K →+* L) (t : J) :
    rm (rootRing u he) (cj (ICv.mp u a) ((liftK u).mapMatrix (b t))) := by
  obtain ⟨y,hy,ey⟩ := r.images t
  rw [←ey]
  have h' := (h y hy).map he u
  change rm _ (ICv.mp u _).val at h'
  rw [map_mul,map_mul,map_inv,mpComp] at h'
  exact h'
lemma goodClosed {x : U I (PS K)}
    (h : ∀ n, ∃ y : U I (PS K), ICv.good S y ∧ bx K I (n+1) x = bx K I (n+1) y) :
    ICv.good S x := by
  intro f hf
  apply sepBar
  intro n
  obtain ⟨y,hy,ey⟩ := h n
  unfold bx at ey
  rw [ICv.evmap,ey,←ICv.evmap,hy _ hf]
lemma testClosed {x : U I (PS K)} (he : e ≠ 0)
    (h : ∀ n, ∃ y : U I (PS K), Test H he y ∧ bx K I (n+1) x = bx K I (n+1) y) :
    Test H he x := by
  intro z hz i j
  apply (sparse he).mpr
  intro n hn
  obtain ⟨y,hy,ey⟩ := h n
  let q := ICv.mp PowerSeries.C z
  have hq : bx K I (n+1) (x⁻¹*q*x) = bx K I (n+1) (y⁻¹*q*y) := by
    simp only [map_mul,map_inv,ey]
  have eq := (barEq _ _ _).mp ((bxEq _ _ _).mp hq i j) n (Nat.lt_succ_self _)
  exact eq.trans ((sparse he).mp (hy _ hz _ _) n hn)

variable [IsAlgClosed K]
lemma testOfBase (he : e ≠ 0) (r : Rec H b l)
    (hg : ∀ x, x ∈ H ↔ ICv.good S x) (hu : Function.Injective u) (a : U I (PS K))
    (h : ∀ t, rm (rootRing u he) (cj (ICv.mp u a) ((liftK u).mapMatrix (b t))))
    (z : U I (PS K)) (hz : ICv.good S z) (hs : rm (spr K he) z.val) :
    rm (spr K he) (a⁻¹ * z * a).val := by
  apply rm.ofmap he hu
  change rm _ (ICv.mp u (a⁻¹*z*a)).val
  rw [map_mul,map_mul,map_inv]
  exact recCj he u _ h _ (hs.map he u) (r.gen hg (liftK u) _ (ICv.go u hz))
lemma restricted (he : e ≠ 0) (r : Rec H b l)
    (hg : ∀ x, x ∈ H ↔ ICv.good S x) (hu : Function.Injective u)
    {P : Subgroup (U I (PS K))} (hp : ∀ x, x ∈ P ↔ ICv.good S x) :
    ∃ A : Subgroup (U I (PS K)), ∀ x, x ∈ A ↔ ICv.good S x ∧ Test H he x ∧ Test H he x⁻¹ := by
  have mul {x y : U I (PS K)} (hx : x ∈ P) (tx : Test H he x) (ty : Test H he y) : Test H he (x*y) := by
    intro z hz
    let q := ICv.mp PowerSeries.C z
    have hq : q ∈ P := (hp _).mpr (ICv.go _ ((hg _).mp hz))
    have h := testOfBase he r hg hu y (ty.base r u) _
      ((hp _).mp (P.mul_mem (P.mul_mem (P.inv_mem hx) hq) hx)) (tx z hz)
    rw [mul_inv_rev]
    simpa only [q,mul_assoc] using h
  have one : Test H he 1 := by
    intro z _
    rw [inv_one,one_mul,mul_one]
    exact rm.const he z.val
  refine ⟨{ carrier := {x | x ∈ P ∧ Test H he x ∧ Test H he x⁻¹}
            one_mem' := ⟨P.one_mem,one,by rw [inv_one];exact one⟩
            mul_mem' := ?_
            inv_mem' := ?_ },fun x => and_congr_left fun _ => hp x⟩
  · rintro x y ⟨hx,tx,tx'⟩ ⟨hy,ty,ty'⟩
    exact ⟨P.mul_mem hx hy,mul hx tx ty,by rw [mul_inv_rev];exact mul (P.inv_mem hy) ty' tx'⟩
  · rintro x ⟨hx,tx,tx'⟩
    exact ⟨P.inv_mem hx,tx',by rw [inv_inv];exact tx⟩

lemma testScale (he : e ≠ 0) (c : K) {x : U I (PS K)} (hx : Test H he x) :
    Test H he (ICv.mp (PowerSeries.rescale c) x) := by
  intro z hz
  let f := PowerSeries.rescale c
  have e0 : f.comp PowerSeries.C = PowerSeries.C := by
    ext x n
    change coeff n (PowerSeries.rescale c (PowerSeries.C x)) = _
    rw [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
    split <;> simp_all
  have eq : (ICv.mp f x)⁻¹ * ICv.mp PowerSeries.C z * ICv.mp f x =
      ICv.mp f (x⁻¹ * ICv.mp PowerSeries.C z * x) := by
    rw [map_mul,map_mul,map_inv,mpComp,e0]
  rw [eq]
  intro i j
  apply (sparse he).mpr
  intro m hm
  change coeff m (PowerSeries.rescale c ((x⁻¹ * ICv.mp PowerSeries.C z * x).val i j)) = _
  rw [PowerSeries.coeff_rescale,(sparse he).mp (hx z hz i j) m hm,mul_zero]

lemma onConst (ρ : Equiv.Perm I) (f : K →+* K) (z : U I K) :
    sh ρ (PowerSeries.map f) (ICv.mp PowerSeries.C z) =
      ICv.mp PowerSeries.C (sh ρ f z) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact PowerSeries.map_C f _
lemma testSemi (he : e ≠ 0) (ρ : Equiv.Perm I) (f : K →+* K)
    (hs : ∀ z ∈ H, ∃ a ∈ H, sh ρ f a = z) {x : U I (PS K)} (hx : Test H he x) :
    Test H he (sh ρ (PowerSeries.map f) x) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := hs z hz
  rw [←onConst,←map_inv,←map_mul,←map_mul]
  intro i j
  apply (sparse he).mpr
  intro m hm
  rw [sh_val,PowerSeries.coeff_map,(sparse he).mp (hx a ha _ _) m hm,map_zero]

lemma semiSurj (hg : ∀ x, x ∈ H ↔ ICv.good S x) (ρ : Equiv.Perm I)
    (hr : ∀ x ∈ H, rotU ρ⁻¹ x ∈ H) (p n : ℕ) [ExpChar K p] (hq : 1 < p ^ n) :
    ∀ z ∈ H, ∃ a ∈ H, sh ρ (iterateFrobenius K p n) a = z := by
  let f := iterateFrobenius K p n
  have hs : Function.Surjective f := fun x => IsAlgClosed.exists_pow_nat_eq x (by omega : 0 < p ^ n)
  let v := RingEquiv.ofBijective f ⟨f.injective,hs⟩
  intro z hz
  refine ⟨_,(hg _).mpr (ICv.go v.symm.toRingHom ((hg _).mp (hr _ hz))),?_⟩
  apply Units.ext
  ext i j
  change v (v.symm (z.val (ρ (ρ.symm i)) (ρ (ρ.symm j)))) = _
  rw [v.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma restrictedLang {A : Subgroup (U I (PS K))} (he : e ≠ 0)
    (hA : ∀ x, x ∈ A ↔ ICv.good S x ∧ Test H he x ∧ Test H he x⁻¹)
    (hg : ∀ x, x ∈ H ↔ ICv.good S x) [(vanI (pts H)).IsPrime]
    (ρ : Equiv.Perm I) (hr : ∀ x ∈ H, rotU ρ x ∈ H) (hr' : ∀ x ∈ H, rotU ρ⁻¹ x ∈ H)
    (p n : ℕ) [ExpChar K p] (hq : 1 < p ^ n) (hu : Function.Injective u)
    (d : U I (PS K)) (hd : d ∈ A) :
    ∃ x ∈ A, sh ρ (PowerSeries.map (iterateFrobenius K p n)) x = x * d := by
  let f := iterateFrobenius K p n
  have hc : ∀ x ∈ H, sh ρ f x ∈ H :=
    fun x hx => hr _ ((hg _).mpr (ICv.go _ ((hg x).mp hx)))
  have hs : sStable A := by
    intro c x hx
    obtain ⟨h,t,t'⟩ := (hA x).mp hx
    exact (hA _).mpr ⟨ICv.go _ h,testScale he c t,by rw [←map_inv];exact testScale he c t'⟩
  have ht : fStable A ρ f := by
    intro x hx
    obtain ⟨h,t,t'⟩ := (hA x).mp hx
    have hr0 := rotGood ρ u hu (rotField ρ (liftK u) hg hr)
    have hi := semiSurj hg ρ hr' p n hq
    exact (hA _).mpr ⟨hr0 _ (ICv.go _ h),testSemi he ρ f hi t,
      by rw [←map_inv];exact testSemi he ρ f hi t'⟩
  have hl : closedA A := by
    intro x hx
    choose y hy ey using hx
    exact (hA _).mpr ⟨goodClosed (fun n => ⟨_,((hA _).mp (hy n)).1,ey n⟩),
      testClosed he (fun n => ⟨_,((hA _).mp (hy n)).2.1,ey n⟩),
      testClosed he (fun n => ⟨_,((hA _).mp (hy n)).2.2,by rw [map_inv,map_inv,ey]⟩)⟩
  have hb (x : U I K) (hx : x ∈ H) : ICv.mp PowerSeries.C x ∈ A := by
    have t (z : U I K) : Test H he (ICv.mp PowerSeries.C z) := by
      intro y _
      rw [←map_inv,←map_mul,←map_mul]
      exact rm.const he _
    exact (hA _).mpr ⟨ICv.go _ ((hg _).mp hx),t _,by rw [←map_inv];exact t _⟩
  exact seriesLang hg ρ p n hq hc hs ht hl hb d hd
    ((hg _).mpr (ICv.go _ ((hA _).mp hd).1))
end Test

section Evaluation
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
def valId {T : Type} [LinearOrderedCommGroupWithZero T] (W : ValuationSubring L)
    (v : Valuation L T) (h : ∀ x : W, v x.val ≤ 1) (γ : Tˣ) : Ideal W := by
  refine ⟨⟨⟨{x | v x.val < γ.val},?_⟩,?_⟩,?_⟩
  · exact fun hx hy => v.map_add_lt hx hy
  ·
    change v 0 < _
    rw [map_zero]
    exact γ.zero_lt
  · intro a x hx
    change v (a.val*x.val) < _
    rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (h a) zero_le).trans_eq (one_mul _)) hx

lemma linearV (L : Type) [Field L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Valued L Γ] :
    IsLinearTopology (ov L) (ov L) := by
  let J := valId (ov L) (Valued.v (R:=L)).restrict
    (fun a => Valuation.restrict_le_one_iff _ |>.mpr a.property)
  apply IsLinearTopology.mk_of_hasBasis (ov L) (p:=fun _ => True) (s:=J)
  rw [nhds_induced]
  exact (Valued.hasBasis_nhds_zero L Γ).comap Subtype.val

lemma psInj (u : PS K →+* L) (h : u PowerSeries.X ≠ 0) : Function.Injective u := by
  apply (injective_iff_map_eq_zero u).mpr
  intro x hx
  by_contra he
  obtain ⟨n,a,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible he PowerSeries.X_irreducible
  rw [map_mul,map_pow] at hx
  exact mul_ne_zero (a.isUnit.map u).ne_zero (pow_ne_zero n h) hx

lemma getEv [CompleteSpace L] [T2Space L] (c : K →+* L) (hc : ∀ a, c a ∈ ov L) {t : L}
    (ht : t ∈ ov L) (ht' : Tendsto (fun n : ℕ => t ^ n) atTop (𝓝 0)) :
    ∃ u : PS K →+* L, liftK u = c ∧ u PowerSeries.X = t ∧ ∀ x, u x ∈ ov L := by
  letI : UniformSpace K := ⊥
  haveI : DiscreteTopology K := ⟨rfl⟩
  haveI : IsUniformAddGroup K := by infer_instance
  haveI : IsClosed (ov L : Set L) := Valued.isClosed_valuationSubring L
  haveI : CompleteSpace (ov L) := IsClosed.completeSpace_coe
  haveI : IsUniformAddGroup (ov L) := IsUniformAddGroup.comap (ov L).subtype
  haveI : IsTopologicalRing (ov L) := (inferInstance : IsTopologicalRing ((ov L).toSubring))
  haveI : IsLinearTopology (ov L) (ov L) := linearV L
  let f := c.codRestrict (ov L) hc
  let a : ov L := ⟨t,ht⟩
  have h : PowerSeries.HasEval a := tendsto_subtype_rng.mpr ht'
  let z := PowerSeries.eval₂Hom (show Continuous f from continuous_of_discreteTopology) h
  refine ⟨(ov L).subtype.comp z,?_,?_,fun x => (z x).property⟩
  · ext x
    change (z (PowerSeries.C x)).val = (f x).val
    unfold z
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  change (z PowerSeries.X).val = a.val
  unfold z
  rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

end Evaluation

section Hensel
open IsLocalRing
variable {D L : Type} [CommRing D] [IsDomain D] [Field L]

lemma algRoot [IsAlgClosed K] (e : K →+* L) (P : Polynomial K) (hp : P.Monic)
    (a : L) (ha : P.eval₂ e a = 0) : ∃ c, e c = a := by
  letI := e.toAlgebra
  let z : integralClosure K L := ⟨a,P,hp,ha⟩
  obtain ⟨w,hw⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=K) (K:=integralClosure K L)).2 z
  exact ⟨w,congrArg Subtype.val hw⟩

lemma rootUniq (r : D →+* L) (P : Polynomial D) (x y : D) (hx : P.eval x = 0)
    (hy : P.eval y = 0) (h : r x = r y) (hd : r (P.derivative.eval x) ≠ 0) : y = x := by
  obtain ⟨Q,e⟩ := Polynomial.dvd_iff_isRoot.mpr (show P.IsRoot y from hy)
  rw [e,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hx
  rcases mul_eq_zero.mp hx with q|q
  · exact (sub_eq_zero.mp q).symm
  apply (hd _).elim
  rw [e,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,q,mul_zero,zero_add,
      Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,map_mul,map_sub,h,sub_self,zero_mul]

lemma henselPS [IsAlgClosed K] (r : D →+* L) (u : PS K →+* D)
    (hu : r (u PowerSeries.X) = 0) (P : Polynomial (PS K)) (hp : P.Monic)
    (a : D) (ha : P.eval₂ u a = 0) (hd : r (P.derivative.eval₂ u a) ≠ 0) :
    ∃ x, u x = a := by
  let h := r.comp u
  let c := h.comp PowerSeries.C
  have he : h = c.comp PowerSeries.constantCoeff := by
    ext f
    have hf : PowerSeries.X ∣ (f - PowerSeries.C (PowerSeries.constantCoeff f)) := by
      rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_self]
    obtain ⟨y,hy⟩ := hf
    have hz := congrArg h hy
    rw [map_sub,map_mul,show h PowerSeries.X = 0 from hu,zero_mul,sub_eq_zero] at hz
    exact hz
  have red (Q : Polynomial (PS K)) :
      r (Q.eval₂ u a) = (Q.map PowerSeries.constantCoeff).eval₂ c (r a) := by
    rw [Polynomial.hom_eval₂,show r.comp u = _ from he,Polynomial.eval₂_eq_eval_map,
        Polynomial.eval₂_eq_eval_map,Polynomial.map_map]
  have ea := red P
  rw [ha,map_zero] at ea
  obtain ⟨t,ht⟩ := algRoot c _ (hp.map _) _ ea.symm
  have ap (Q : Polynomial (PS K)) :
      c (PowerSeries.constantCoeff (Q.eval (PowerSeries.C t))) = r (Q.eval₂ u a) := by
    rw [red,←ht,Polynomial.eval₂_at_apply,Polynomial.eval_map]
    rw [←Polynomial.eval₂_at_apply,PowerSeries.constantCoeff_C]
  let I := Ideal.span ({PowerSeries.X} : Set (PS K))
  have ha' : P.eval (PowerSeries.C t) ∈ I := by
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    apply c.injective
    rw [ap,ha,map_zero,map_zero]
  have hd' : IsUnit (P.derivative.eval (PowerSeries.C t)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    exact fun hz => hd ((ap _).symm.trans (by rw [hz,map_zero]))
  obtain ⟨x,hx,ex⟩ := HenselianRing.is_henselian (I:=I) P hp _ ha' (hd'.map _)
  refine ⟨x,rootUniq r (P.map u) a (u x) ?_ ?_ ?_ ?_⟩
  · rw [Polynomial.eval_map,ha]
  · rw [Polynomial.eval_map,Polynomial.eval₂_at_apply,show P.eval x = 0 from hx,map_zero]
  · change r a = h x
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_eq_zero] at ex
    rw [he,RingHom.comp_apply,ex,ht]
  rw [Polynomial.derivative_map,Polynomial.eval_map]
  exact hd
end Hensel

section Digits
open IsLocalRing
variable {L : Type} [Field L]
lemma resFixed [Finite K] (c : K →+* L) (x : L) (h : x ^ Nat.card K = x) :
    ∃ y, c y = x := by
  classical
  letI := Fintype.ofFinite K
  let q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  let P : Polynomial L := Polynomial.X ^ q - Polynomial.X
  have eq (a : L) : a ∈ P.roots.toFinset ↔ a ^ q = a := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hq),
      Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,sub_eq_zero]
  have hsub : Finset.univ.image c ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    rw [eq,←map_pow,show q = _ from Nat.card_eq_fintype_card,FiniteField.pow_card]
  have hcard : P.roots.toFinset.card ≤ (Finset.univ.image c).card := by
    rw [Finset.card_image_of_injective _ c.injective,Finset.card_univ,←Nat.card_eq_fintype_card]
    exact P.roots.toFinset_card_le.trans ((Polynomial.card_roots' _).trans_eq
      (Polynomial.natDegree_X_pow_sub_X hq))
  have hmem := (eq x).mpr h
  rw [←Finset.eq_of_subset_of_card_le hsub hcard] at hmem
  obtain ⟨y,_,e⟩ := Finset.mem_image.mp hmem
  exact ⟨y,e⟩
lemma algFixed [IsAlgClosed K] (c : K →+* L) {q : ℕ} (hq : 1 < q) (x : L) (h : x ^ q = x) :
    ∃ y, c y = x ∧ y ^ q = y := by
  obtain ⟨y,ey⟩ := algRoot c (Polynomial.X ^ q - Polynomial.X)
    (Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X];exact_mod_cast hq)) x
    (by rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,h,sub_self])
  exact ⟨y,ey,c.injective (by rw [map_pow,ey,h])⟩

variable {R D : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing D]
  [IsLocalRing D] {t : R} {p n : ℕ}
lemma dvrResidue (h : Irreducible t) (w : R →+* D) (hw : residue D (w t) = 0) :
    ∃ f : ResidueField R →+* ResidueField D, ∀ x : R, f (residue R x) = residue D (w x) := by
  let z := (residue D).comp w
  have hz : ∀ a ∈ maximalIdeal R, z a = 0 := by
    intro a ha
    rw [h.maximalIdeal_eq,Ideal.mem_span_singleton] at ha
    obtain ⟨b,rfl⟩ := ha
    rw [map_mul,show z t = 0 from hw,zero_mul]
  exact ⟨Ideal.Quotient.lift (maximalIdeal R) z hz,fun _ => rfl⟩

lemma dvrDiv [Finite (ResidueField R)] (h : Irreducible t) (w : R →+* D) (x : R) :
    w t ∣ (w x) ^ Nat.card (ResidueField R) - w x := by
  letI := Fintype.ofFinite (ResidueField R)
  rw [←map_pow,←map_sub]
  apply map_dvd
  rw [←Ideal.mem_span_singleton,←h.maximalIdeal_eq,←residue_eq_zero_iff,map_sub,map_pow,
    Nat.card_eq_fintype_card,FiniteField.pow_card,sub_self]

lemma simpleDiv [ExpChar D p] {s a b : D} (hq : 1 < p ^ n) (ha : s ∣ a ^ (p ^ n) - a)
    (hb : b ^ (p ^ n) = b) (he : residue D a = residue D b) : s ∣ a - b := by
  let d := a-b
  let z := d ^ (p^n-1)-1
  have h0 : residue D d = 0 := by rw [show d = _ from rfl,map_sub,he,sub_self]
  have hz : IsUnit z := by
    rw [←residue_ne_zero_iff_isUnit]
    unfold z
    rw [map_sub,map_pow,map_one,h0,zero_pow (by omega : p^n-1 ≠ 0),zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have h : s ∣ z*d := by
    unfold z
    rw [sub_mul,one_mul,←pow_succ,Nat.sub_add_cancel (by omega)]
    unfold d
    rw [sub_pow_expChar_pow,hb,sub_sub_sub_cancel_right]
    exact ha
  exact hz.dvd_mul_left.mp h

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]

lemma approxDig [Finite (ResidueField R)] [ExpChar (ov L) p]
    (h : Irreducible t) (w : R →+* ov L) (hw : residue (ov L) (w t) = 0)
    (he : Nat.card (ResidueField R) = p ^ n) (q : 1 < p ^ n)
    (b : ov L) (hb : b ^ (p ^ n) = b) :
    ∃ a : R, small (ov L) (w t).val ((w a).val - b.val) := by
  obtain ⟨r,hr⟩ := dvrResidue h w hw
  obtain ⟨z,ez⟩ := resFixed r (residue (ov L) b) (by rw [he,←map_pow,hb])
  obtain ⟨a,rfl⟩ := residue_surjective z
  rw [hr] at ez
  have hd := dvrDiv h w a
  rw [he] at hd
  obtain ⟨u,hu⟩ := simpleDiv q hd hb ez
  exact ⟨a,u.val,u.property,congrArg Subtype.val hu⟩

lemma fixedDig [Finite (ResidueField R)] [ExpChar (ov L) p] [ExpChar L p]
    (h : Irreducible t) (w : R →+* ov L) (hw : residue (ov L) (w t) = 0)
    (ht : Tendsto (fun m : ℕ => (w t).val ^ m) atTop (𝓝 0))
    (he : Nat.card (ResidueField R) = p ^ n) (q : 1 < p ^ n)
    (A : Subfield L) (ha : IsClosed (A : Set L)) (hwA : ∀ a, (w a).val ∈ A)
    (b : ov L) (hb : b ^ (p ^ n) = b) : b.val ∈ A := by
  obtain ⟨a,ha'⟩ := approxDig h w hw he q b hb
  have e (m : ℕ) : b.val ^ (p^n)^m = b.val := by
    induction m with
    | zero => rw [pow_zero,pow_one]
    | succ m ih =>
      rw [pow_succ,pow_mul,ih]
      exact congrArg Subtype.val hb
  have hl : Tendsto (fun m : ℕ => (w a).val ^ (p^n)^m - b.val) atTop (𝓝 0) := by
    apply tendSmall (ht.comp (tendsto_pow_atTop_atTop_of_one_lt q))
    refine Eventually.of_forall fun m => ?_
    have h' := ha'.pow ((p^n)^m)
    have eq : ((w a).val - b.val) ^ (p^n)^m = (w a).val ^ (p^n)^m - b.val := by
      conv_rhs => rw [←e m]
      rw [←pow_mul,sub_pow_expChar_pow]
    rw [eq] at h'
    exact h'
  have hl' : Tendsto (fun m : ℕ => (w a).val ^ (p^n)^m) atTop (𝓝 b.val) := by
    simpa using hl.add_const b.val
  apply ha.mem_of_tendsto hl'
  exact Eventually.of_forall fun m => A.pow_mem (hwA _) _

lemma nextDig [IsAlgClosed K] [Finite (ResidueField R)] [ExpChar (ov L) p]
    (h : Irreducible t) (w : R →+* ov L) (hw : residue (ov L) (w t) = 0)
    (he : Nat.card (ResidueField R) = p ^ n) (q : 1 < p ^ n)
    (k : K →+* ov L) (a : R) :
    ∃ c : K, c ^ (p ^ n) = c ∧ small (ov L) (w t).val ((w a).val - (k c).val) := by
  have hd := dvrDiv h w a
  rw [he] at hd
  have z := map_dvd (residue (ov L)) hd
  rw [hw,zero_dvd_iff,map_sub,map_pow,sub_eq_zero] at z
  obtain ⟨c,hc,ec⟩ := algFixed ((residue (ov L)).comp k) q _ z
  obtain ⟨u,hu⟩ := simpleDiv q hd (show k c ^ (p^n) = k c by rw [←map_pow,ec]) hc.symm
  exact ⟨c,ec,u.val,u.property,congrArg Subtype.val hu⟩
end Digits

section Develop
open PowerSeries
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
    {u : PS K →+* L}
def part (w : K →+* L) (t : L) (x : PS K) (n : ℕ) :=
  ∑ i ∈ Finset.range n, w (coeff i x) * t^i
lemma tailP (hu : ∀ z, u z ∈ ov L) (x : PS K) (n : ℕ) :
    small (ov L) (u PowerSeries.X ^ n) (u x - part (liftK u) (u PowerSeries.X) x n) := by
  let P := ∑ i ∈ Finset.range n, PowerSeries.C (coeff i x) * PowerSeries.X ^ i
  have h : PowerSeries.X ^ n ∣ x - P := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro m hm
    simp only [P,map_sub,map_sum,PowerSeries.coeff_C_mul_X_pow,Finset.sum_ite_eq,
      Finset.mem_range,if_pos hm,sub_self]
  obtain ⟨y,hy⟩ := h
  refine ⟨_,hu y,?_⟩
  simpa only [P,map_sub,map_sum,map_mul,map_pow,part,liftK,RingHom.comp_apply] using congrArg u hy

lemma limitPart [T2Space L] (ht : Tendsto (fun n : ℕ => u PowerSeries.X ^ n) atTop (𝓝 0))
    (x : PS K) {y : L} (h : ∀ n, small (ov L) (u PowerSeries.X ^ n)
      (y - part (liftK u) (u PowerSeries.X) x n)) :
    Tendsto (part (liftK u) (u PowerSeries.X) x) atTop (𝓝 y) := by
  have he : Tendsto (fun n => y - part (liftK u) (u PowerSeries.X) x n) atTop (𝓝 0) :=
    tendSmall ht (Eventually.of_forall h)
  simpa using he.const_sub y

lemma psDigits [T2Space L] (hu : ∀ z, u z ∈ ov L)
    (ht : Tendsto (fun n : ℕ => u PowerSeries.X ^ n) atTop (𝓝 0))
    (A : Set L) (ha : ∀ a ∈ A, a ∈ ov L)
    (hd : ∀ a ∈ A, ∃ c : K, ∃ b ∈ A, a = liftK u c + u PowerSeries.X * b)
    (x : L) (hx : x ∈ A) : ∃ z, u z = x := by
  choose c b hb he using fun a : A => hd a a.property
  let v : ℕ → A := Nat.rec (motive:=fun _ => A) ⟨x,hx⟩ fun _ t => ⟨b t,hb t⟩
  let z := PowerSeries.mk fun i => c (v i)
  have eq (n : ℕ) : x = part (liftK u) (u PowerSeries.X) z n + u PowerSeries.X ^ n * (v n).val := by
    induction n with
    | zero => simp [part,v]
    | succ n ih =>
      have e : (v n).val = liftK u (c (v n)) + u PowerSeries.X * (v (n+1)).val := he (v n)
      refine ih.trans ?_
      simp only [part,Finset.sum_range_succ,z,PowerSeries.coeff_mk,pow_succ]
      rw [e];ring
  refine ⟨z,tendsto_nhds_unique (limitPart ht z (tailP hu z)) (limitPart ht z ?_)⟩
  intro n
  exact ⟨_,ha _ (v n).property,sub_eq_iff_eq_add'.mpr (eq n)⟩

lemma psFix [T2Space L] (hu : ∀ z, u z ∈ ov L)
    (ht : Tendsto (fun n : ℕ => u PowerSeries.X ^ n) atTop (𝓝 0))
    (A : Subfield L) (ha : IsClosed (A : Set L)) (hx : u PowerSeries.X ∈ A)
    (f : K →+* K) (hf : ∀ a : K, f a = a → liftK u a ∈ A)
    {z : PS K} (hz : PowerSeries.map f z = z) : u z ∈ A := by
  apply ha.mem_of_tendsto (limitPart ht z (tailP hu z))
  refine Eventually.of_forall fun n => A.sum_mem fun i _ => A.mul_mem (hf _ ?_) (A.pow_mem hx _)
  rw [← PowerSeries.coeff_map,hz]
end Develop

variable {F : Type} [Field F] {v : Place F} {V : ValuationSubring (B F)}
section Local
open IsLocalRing
def wloc (v : Place F) (V : ValuationSubring (B F))
    (h : V.comap (algebraMap F (B F)) = v.val) : v.val →+* O V :=
  ((emb V).comp v.val.subtype).codRestrict (O V) fun x => (TMA.memV v V h _).mpr x.property
lemma wlocN (h : V.comap (algebraMap F (B F)) = v.val)
    {t : v.val} (ht : Irreducible t) : residue (O V) (wloc v V h t) = 0 := by
  rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
  change Valued.v (emb V t.val) < 1
  rw [←map_one (Valued.v (R:=E V)),←map_one (emb V),TMA.cmp v V h,map_one]
  exact (v.val.valuation_lt_one_iff t).mp ht.not_isUnit
lemma memEmb (V : ValuationSubring (B F)) (x : F) : emb V x ∈ ground (coeV V) :=
  subset_closure (Set.mem_range_self x)
lemma nearEmb (h : V.comap (algebraMap F (B F)) = v.val)
    {a : E V} (ha : a ∈ O V) (hz : a ∈ ground (coeV V)) (t : v.val) (ht : t ≠ 0) :
    ∃ b : v.val, small (O V) (wloc v V h t).val (a - (wloc v V h b).val) := by
  have h0 : emb V t.val ≠ 0 := (map_ne_zero (emb V)).mpr fun he => ht (Subtype.ext he)
  let D := {y : E V | (a - y) / emb V t.val ∈ O V}
  have ho : IsOpen D := (Valued.isOpen_valuationSubring _).preimage
    (f:=fun y : E V => (a-y)/emb V t.val) ((continuous_const.sub continuous_id).div_const _)
  have hh : a ∈ D := by
    change (a-a)/_ ∈ O V
    rw [sub_self,zero_div]
    exact zero_mem _
  change a ∈ closure (Set.range (emb V)) at hz
  obtain ⟨_,hy,b,rfl⟩ := mem_closure_iff.mp hz D ho hh
  have he : small (O V) (emb V t.val) (a - emb V b) :=
    ⟨_,hy,(mul_div_cancel₀ _ h0).symm⟩
  have hv := he.mem ((TMA.memV v V h _).mpr t.property)
  have hb : b ∈ v.val := (TMA.memV v V h b).mp (by simpa using sub_mem ha hv)
  exact ⟨⟨b,hb⟩,he⟩
variable {p n : ℕ} {u : PS K →+* E V} {t : v.val}

structure IntegralPS (v : Place F) (V : ValuationSubring (B F)) (u : PS K →+* E V) : Prop where
  inj : Function.Injective u
  mem : ∀ x, u x ∈ O V
  ini : Valued.v (u PowerSeries.X) < 1
  base : ∀ a ∈ v.val, ∃ z, u z = emb V a
lemma basicExpansion [IsAlgClosed K] [ExpChar K p] [Finite (ResidueField v.val)] [ExpChar (E V) p]
    [ExpChar (O V) p] (h : V.comap (algebraMap F (B F)) = v.val)
    (ht : Irreducible t) (hx : u PowerSeries.X = emb V t.val)
    (hu : ∀ x, u x ∈ O V)
    (hlt : Tendsto (fun m : ℕ => emb V t.val ^ m) atTop (𝓝 0))
    (he : Nat.card (ResidueField v.val) = p ^ n) (hq : 1 < p ^ n) :
    IntegralPS v V u ∧ (∀ z, PowerSeries.map (iterateFrobenius K p n) z = z →
        u z ∈ ground (coeV V)) := by
  haveI : IsDiscreteValuationRing v.val := v.property
  let w := wloc v V h
  have hw := wlocN h ht
  have hl : Tendsto (fun m : ℕ => u PowerSeries.X ^ m) atTop (𝓝 0) := by rw [hx];exact hlt
  let k := (liftK u).codRestrict (O V) (fun x => hu _)
  have cl : IsClosed (ground (coeV V) : Set (E V)) := isClosed_closure
  have fixed (c : K) (hc : c ^ p ^ n = c) : liftK u c ∈ ground (coeV V) :=
    fixedDig ht w hw hlt he hq _ cl (fun a => memEmb V a.val) (k c) (by rw [←map_pow,hc])
  have hz : u PowerSeries.X ≠ 0 := by
    rw [hx]
    exact (map_ne_zero (emb V)).mpr (fun e => ht.ne_zero (Subtype.ext e))
  have hi : Valued.v (u PowerSeries.X) < 1 := by
    rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff] at hw
    rw [hx]
    exact hw
  have hg : u PowerSeries.X ∈ ground (coeV V) := hx ▸ memEmb V t.val
  refine ⟨⟨psInj u hz,hu,hi,?_⟩,fun z eq => psFix hu hl _ cl hg _ fixed eq⟩
  let A := {z : E V | z ∈ O V ∧ z ∈ ground (coeV V)}
  intro a ha
  refine psDigits hu hl A (fun _ hh => hh.1) ?_ _ ⟨(TMA.memV _ _ h a).mpr ha,memEmb V a⟩
  intro x hp
  obtain ⟨b,hb⟩ := nearEmb h hp.1 hp.2 t ht.ne_zero
  obtain ⟨c,hc,ec⟩ := nextDig ht w hw he hq k b
  have e0 := hb.add ec
  rw [sub_add_sub_cancel] at e0
  obtain ⟨y,hy,ey⟩ := e0
  have ey' : x - liftK u c = u PowerSeries.X * y := by rw [hx];exact ey
  have hy' : y ∈ ground (coeV V) := by
    rw [←mul_div_cancel_left₀ y hz,←ey']
    exact div_mem (sub_mem hp.2 (fixed c hc)) hg
  exact ⟨c,y,⟨hy,hy'⟩,sub_eq_iff_eq_add'.mp ey'⟩

def Unram (K : Type) [Field K] (v : Place F) (V : ValuationSubring (B F)) (x : B F) :=
  ∀ (u : PS K →+* E V), IntegralPS v V u → ∃ z, u z = coeV V x
lemma fromSep [IsAlgClosed K] (x : B F) (hx : IsSeparable F x) (h : x ∈ V)
    (hc : ∀ i ∈ (minpoly F x).support, (minpoly F x).coeff i ∈ v.val)
    (hd : (Polynomial.aeval x (minpoly F x).derivative)⁻¹ ∈ V) : Unram K v V x := by
  intro w hw
  let P := minpoly F x
  have hP : P.Separable := hx
  have h0 : Polynomial.aeval x P = 0 := minpoly.aeval _ _
  have h1 := hP.aeval_derivative_ne_zero h0
  have hp : P.map (emb V) ∈ (Polynomial.mapRingHom w).range := by
    rw [Polynomial.mem_map_range]
    intro n
    rw [Polynomial.coeff_map]
    by_cases hn : n ∈ P.support
    · exact hw.base _ (hc n hn)
    rw [not_iff_not.mpr Polynomial.mem_support_iff,not_ne_iff] at hn
    rw [hn,map_zero]
    exact zero_mem _
  obtain ⟨Q,hq⟩ := hp
  change Q.map w = P.map (emb V) at hq
  have hQ : Q.Monic := hw.inj.monic_map_iff.mpr (hq.symm ▸
    (minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral F x)).map (emb V))
  let a : O V := ⟨coeV V x,(memO V x).mpr h⟩
  let r := w.codRestrict (O V) hw.mem
  have hr : residue (O V) (r PowerSeries.X) = 0 := by
    rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
    exact hw.ini
  have ev (f : Polynomial (PS K)) (g : Polynomial F) (e : f.map w = g.map (emb V)) :
      (f.eval₂ r a).val = coeV V (Polynomial.aeval x g) := by
    change (O V).subtype (f.eval₂ r a) = coeV V (g.eval₂ (algebraMap F (B F)) x)
    rw [Polynomial.hom_eval₂,Polynomial.hom_eval₂,Polynomial.eval₂_eq_eval_map,
      Polynomial.eval₂_eq_eval_map,show (O V).subtype.comp r = w from rfl,e]
    rfl
  have ht : Q.eval₂ r a = 0 := by
    apply Subtype.ext
    rw [ev _ _ hq,h0,map_zero]
    rfl
  have hu : residue (O V) (Q.derivative.eval₂ r a) ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit,isUnit_iff_exists_inv]
    refine ⟨⟨_,(memO V _).mpr hd⟩,Subtype.ext ?_⟩
    have e : Q.derivative.map w = P.derivative.map (emb V) := by
      rw [←Polynomial.derivative_map,←Polynomial.derivative_map,hq]
    change (Q.derivative.eval₂ r a).val * coeV V (Polynomial.aeval x P.derivative)⁻¹ = 1
    rw [ev _ _ e,←map_mul,mul_inv_cancel₀ h1,map_one]
  obtain ⟨z,hz⟩ := henselPS (residue _) r hr Q hQ a ht hu
  exact ⟨z,congrArg Subtype.val hz⟩

lemma oftenUn [IsAlgClosed K] (hf : ∀ x : F, ∀ᶠ v : Place F in cofinite, x ∈ v.val)
    (W : Place F → ValuationSubring (B F)) (h : ∀ v, (W v).comap (algebraMap F (B F)) = v.val)
    (x : B F) (hx : IsSeparable F x) : ∀ᶠ v in cofinite, Unram K v (W v) x := by
  have hc : ∀ᶠ v : Place F in cofinite,
      ∀ i ∈ (minpoly F x).support, (minpoly F x).coeff i ∈ v.val := by
    have h0 := eventually_all.mpr fun i : (minpoly F x).support => hf ((minpoly F x).coeff i.val)
    filter_upwards [h0] with v hv
    exact fun i hi => hv ⟨i,hi⟩
  filter_upwards [Exc4.almost hf x,hc,Exc4.almost hf
    (Polynomial.aeval x (minpoly F x).derivative)⁻¹] with v hv hc hd
  exact fromSep x hx (hv _ (h v)) hc (hd _ (h v))

end Local
section Constant
open IsLocalRing IntermediateField
def finiteOver (K : Type) [Field K] (p : ℕ) :=
  ∀ x : K, ∃ m : ℕ, 1 < p ^ m ∧ x ^ p ^ m = x
lemma finiteOverB (p : ℕ) [Fact p.Prime] : finiteOver (B (ZMod p)) p := by
  intro x
  let k := ZMod p
  let L := B k
  letI : FiniteDimensional k k⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  letI : Finite k⟮x⟯ := Module.finite_of_finite k
  letI := Fintype.ofFinite k⟮x⟯
  have e : p ^ Module.finrank k k⟮x⟯ = Fintype.card k⟮x⟯ := by
    rw [Module.card_eq_pow_finrank (K:=k),←Nat.card_eq_fintype_card,Nat.card_zmod]
  exact ⟨Module.finrank k k⟮x⟯,by rw [e];exact Fintype.one_lt_card,by
    rw [e]
    have eq := congrArg (algebraMap k⟮x⟯ L) (FiniteField.pow_card (AdjoinSimple.gen k x))
    rw [map_pow] at eq
    exact eq⟩

lemma unitFinite {K : Type} [Field K] (V : ValuationSubring K) {x : K}
    {q : ℕ} (hq : 1 < q) (h : x ^ q = x) (hx : x ≠ 0) : V.valuation x = 1 := by
  have e : V.valuation x ^ (q - 1) * V.valuation x = 1 * V.valuation x := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega),←map_pow,h,one_mul]
  exact (pow_eq_one_iff_of_nonneg zero_le (by omega : q-1 ≠ 0)).mp (mul_right_cancel₀
    (by simp [hx] : V.valuation x ≠ 0) e)
lemma cMem {p : ℕ} (hk : finiteOver K p) (ι : K →+* B F) (V : ValuationSubring (B F))
    (x : K) : ι x ∈ V := by
  obtain ⟨m,hq,he⟩ := hk x
  by_cases h : ι x = 0
  · rw [h];exact zero_mem _
  exact (V.valuation_le_one_iff _).mp (unitFinite V hq (by rw [←map_pow,he]) h).le
lemma cSep {p : ℕ} [Fact p.Prime] [CharP F p] (hk : finiteOver K p) (ι : K →+* B F)
    (x : K) : IsSeparable F (ι x) := by
  obtain ⟨m,hq,he⟩ := hk x
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (RadA.sepHigh (F:=F) p (ι x))
  have hz := hn (m*n) (Nat.le_mul_of_pos_left _ hm)
  have hv (a : ℕ) : x ^ (p^m)^a = x := by
    induction a with
    | zero => simp
    | succ t ih => rw [pow_succ,pow_mul,ih,he]
  rw [iterateFrobenius_def,pow_mul,←map_pow,hv] at hz
  exact mem_separableClosure_iff.mp hz

open C3.FrobWork in
lemma localFrob (p : ℕ) [Fact p.Prime] [CharP F p] (hk : finiteOver K p)
    (ι : K →+* B F) [Finite (ResidueField v.val)]
    (h : V.comap (algebraMap F (B F)) = v.val) :
    ∃ (n : ℕ) (g : G F), Nat.card (ResidueField v.val) = p ^ n ∧ 1 < p ^ n ∧
      (∀ z ∈ V, g z ∈ V) ∧ ∀ a, g (ι a) = ι (a ^ (p ^ n)) := by
  letI := Fintype.ofFinite (ResidueField v.val)
  have hp : (ringChar F).Prime := by rw [ringChar.eq F p];exact Fact.out
  haveI : CharP (ResidueField v.val) p := CharP.congr _ ((residue_characteristic v.val hp).trans
    (ringChar.eq F p))
  obtain ⟨n',_,hn⟩ := FiniteField.card (ResidueField v.val) p
  let n : ℕ := n'
  have he : Nat.card (ResidueField v.val) = p ^ n := Nat.card_eq_fintype_card.trans hn
  obtain ⟨φ,eφ,fix⟩ := make_phi (v:=v) (A:=V) h hp
  obtain ⟨g,hg⟩ := by_compact V φ
    (simultaneous_all V φ (fun _ hx => (hx.map φ).ne_zero) fix (fraction_all V))
  refine ⟨n,g,he,he ▸ (Finite.one_lt_card (α:=ResidueField v.val)),?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,_⟩ := hg ⟨z,hz⟩
    exact (show y.val = g z from hy) ▸ y.property
  intro a
  obtain ⟨m,hq,ea⟩ := hk a
  let x : V := ⟨ι a,cMem hk ι V a⟩
  obtain ⟨b,hb,eb⟩ := hg x
  rw [eφ,he,←map_pow] at eb
  let d : V := b-x^(p^n)
  have e0 : residue V d = 0 := by unfold d;rw [map_sub,eb,sub_self]
  have h0 : V.valuation d.val < 1 := (V.valuation_lt_one_iff d).mp ((residue_eq_zero_iff d).mp e0)
  have e1 : d.val ^ (p ^ m) = d.val := by
    change (b.val-x.val^(p^n)) ^ (p ^ m) = b.val - x.val^(p^n)
    rw [sub_pow_expChar_pow,hb,←map_pow,←pow_mul,mul_comm,pow_mul,show x.val = ι a from rfl,
      ←map_pow,ea]
  have h1 : d.val = 0 := by
    by_contra hn
    exact h0.ne (unitFinite V hq e1 hn)
  change b.val - x.val ^ (p^n) = 0 at h1
  rw [sub_eq_zero,hb,show x.val = ι a from rfl,←map_pow] at h1
  exact h1
end Constant

section PSEmb
lemma genUniform (v : Place F) (V : ValuationSubring (B F)) (hv : V.comap (algebraMap F (B F)) = v.val)
    (a : v.val) (ha : Irreducible a) : Tendsto (fun n : ℕ => emb V a.val ^ n) atTop (𝓝 0) := by
  letI : IsDiscreteValuationRing v.val := v.property
  have hlt : v.val.valuation a.val < 1 := (v.val.valuation_lt_one_iff a).mp ha.not_isUnit
  have ha' : a.val ≠ 0 := fun h => ha.ne_zero (Subtype.ext h)
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff]
  intro γ _
  obtain ⟨r,s,hr,hs,he⟩ := Valuation.restrict_exists_div_eq (Valued.v (R:=E V)) γ
  let z := r/s
  have hp : 0 < Valued.v z := by rw [show z = _ from rfl,map_div₀]; exact div_pos hr hs
  have ez : Valued.v.restrict z = γ.val := (map_div₀ _ r s).trans he
  obtain ⟨b,hb,he⟩ := TMA.clear v V hv z⁻¹
  have le : Valued.v (emb V b.val) ≤ Valued.v z := by
    change Valued.v (emb V b.val * z⁻¹) ≤ 1 at he
    rwa [map_mul,map_inv₀,←div_eq_mul_inv,div_le_one₀ hp] at he
  obtain ⟨m,u,eu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb ha
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  change Valued.v.restrict (emb V a.val ^ n) < γ.val
  rw [←ez,Valuation.restrict_lt_iff,←map_pow]
  apply lt_of_lt_of_le _ le
  rw [TMA.cmp v V hv ,eu]
  change _ < v.val.valuation ((u.val).val * a.val^m)
  rw [
    map_mul,map_pow,map_pow,(v.val.valuation_eq_one_iff _).mp u.isUnit,one_mul]
  refine lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hlt.le hn) ?_
  rw [pow_succ]
  exact (mul_lt_mul_of_pos_left hlt (by simp [pos_iff_ne_zero,ha'])).trans_eq (mul_one _)
lemma powRoot {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
    {x : L} {m : ℕ} (hm : x ∈ ov L) (h : Tendsto (fun n : ℕ => (x^m)^n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) := by
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at h ⊢
  intro γ _
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h γ trivial)
  have he : Valued.v.restrict ((x^m)^k) < γ.val := hk _ le_rfl
  rw [←pow_mul] at he
  filter_upwards [eventually_ge_atTop (m*k)] with n hn
  exact lt_of_le_of_lt (small_le ((small.self (ov L) (x^n)).powDrop hm hn)) he

lemma backSmall {a x : B F} (h : small (O V) (coeV V a) (coeV V x)) : small V a x := by
  by_cases ha : a = 0
  · obtain ⟨y,_,e⟩ := h
    rw [ha,map_zero,zero_mul, map_eq_zero] at e
    rw [e];exact small.zero _ _
  obtain ⟨y,hy,e⟩ := h
  refine ⟨x/a,(memO V _).mp ?_,(mul_div_cancel₀ _ ha).symm⟩
  rw [map_div₀,e,mul_div_cancel_left₀ _ ((map_ne_zero (coeV V)).mpr ha)]
  exact hy

lemma partMap {L D : Type} [Field L] [Field D] (u : K →+* L) (v : L →+* D) (a : L)
    (x : PS K) (n : ℕ) : v (part u a x n) = part (v.comp u) (v a) x n := by
  simp only [part,map_sum,map_mul,map_pow,RingHom.comp_apply]
lemma partF (f : K →+* K) (ι : K →+* B F) (g : G F)
    (h : ∀ c, g (ι c) = ι (f c)) (a : B F) (ha : g a = a) (x : PS K) (n : ℕ) :
    g (part ι a x n) = part ι a (PowerSeries.map f x) n := by
  simp only [part,map_sum,map_mul,map_pow,PowerSeries.coeff_map,ha,h]

lemma commutePower {u : PS K →+* E V} (hm : ∀ z, u z ∈ O V)
    (ht : Tendsto (fun n : ℕ => u PowerSeries.X ^ n) atTop (𝓝 0))
    {ι : K →+* B F} (hi : liftK u = (coeV V).comp ι)
    {a : B F} (hx : u PowerSeries.X = coeV V a)
    (f : K →+* K) (g : G F) (h : ∀ c, g (ι c) = ι (f c)) (ha : g a = a)
    (hg : ∀ x ∈ V, g x ∈ V) (x : PS K) (z : B F) (he : u x = coeV V z) :
    u (PowerSeries.map f x) = coeV V (g z) := by
  apply tendsto_nhds_unique (limitPart ht _ (tailP hm _))
  apply limitPart ht
  intro n
  have e := tailP hm x n
  rw [he,hx,hi,←partMap,←map_sub,←map_pow] at e
  have ne := ((backSmall e).hom (O:=V) g.toRingEquiv.toRingHom hg).hom (O:=O V) (coeV V)
    (fun t ht => (memO V _).mpr ht)
  change small (O V) (coeV V (g (a^n))) (coeV V (g (z - part ι a x n))) at ne
  rw [map_pow g,ha,map_sub g,partF f ι g h _ ha,map_pow,map_sub,partMap] at ne
  rw [hx,hi]
  exact ne

abbrev little {L : Type} [Field L] (u : PS K →+* L) {m : ℕ} (he : m ≠ 0) :=
  u.comp (PowerSeries.expand m he).toRingHom
abbrev fr (K : Type) [Field K] (p n : ℕ) [ExpChar K p] := iterateFrobenius K p n
structure Chart (v : Place F) (V : ValuationSubring (B F)) (ι : K →+* B F)
    {e : ℕ} (he : e ≠ 0) (f : K →+* K) (g : G F) (u : PS K →+* E V) : Prop where
  inj : Function.Injective u
  mem : ∀ x, u x ∈ O V
  base : liftK u = (coeV V).comp ι
  sub : IntegralPS v V (little u he)
  act : ∀ x z, u x = coeV V z → u (PowerSeries.map f x) = coeV V (g z)
  fix : ∀ z ∈ spr K he, PowerSeries.map f z = z → u z ∈ ground (coeV V)

variable [IsAlgClosed K] {ι : K →+* B F} {u : PS K →+* E V} {g : G F}
    {p m : ℕ} {he : p^m ≠ 0} {f : K →+* K}

lemma Chart.un {e : ℕ} {he : e ≠ 0} (h : Chart v V ι he f g u) {z : B F}
    (hz : Unram K v V z) : coeV V z ∈ rootRing u he := by
  obtain ⟨a,ha⟩ := hz _ h.sub
  exact ⟨_,⟨a,rfl⟩,ha⟩
lemma Chart.high [Fact p.Prime] [ExpChar K p] [ExpChar (E V) p] (h : Chart v V ι he f g u)
    {z : B F} (hz : Unram K v V (z ^ (p^m))) : ∃ x, u x = coeV V z := by
  obtain ⟨a,ha⟩ := hz _ h.sub
  choose t ht using fun i : ℕ => IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff i a) (Nat.pos_of_ne_zero he)
  let x := PowerSeries.mk t
  have e : PowerSeries.map (fr K p m) x = a := by
    ext i
    rw [PowerSeries.coeff_map,show x = _ from rfl,PowerSeries.coeff_mk]
    exact ht _
  refine ⟨x,iterateFrobenius_inj (E V) p m ?_⟩
  rw [iterateFrobenius_def,iterateFrobenius_def,←map_pow,←map_pow,←ha,
    ←PowerSeries.map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero x m,PowerSeries.map_expand,
    show PowerSeries.map (iterateFrobenius K p m) x = _ from e]
  rfl

lemma makeChart (p m : ℕ) [Fact p.Prime] [CharP F p] [CharP K p]
    (hk : finiteOver K p) (ι : K →+* B F)
    [Finite (IsLocalRing.ResidueField v.val)] (h : V.comap (algebraMap F (B F)) = v.val)
    (he : p^m ≠ 0) :
    ∃ n : ℕ, 1 < p ^ n ∧ ∃ (g : G F) (u : PS K →+* E V), Chart v V ι he (fr K p n) g u := by
  have hp := (Fact.out : p.Prime).ne_zero
  haveI : CharP (E V) p := CharP.of_ringHom_of_ne_zero (emb V) p hp
  haveI : ExpChar (O V) p := (O V).subtype.expChar (fun x y e => Subtype.ext e) p
  obtain ⟨n,g,hq,q,hg,hc⟩ := localFrob p hk ι h
  haveI : IsDiscreteValuationRing v.val := v.property
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (B F) t.val) (Nat.pos_of_ne_zero he)
  let b := coeV V a
  have eb : b ^ p ^ m = emb V t.val := by
    unfold b
    rw [←map_pow,ha]
    rfl
  have hb : b ∈ O V := by
    change Valued.v (R:=E V) b ≤ 1
    apply (pow_le_one_iff_of_nonneg zero_le he).mp
    rw [←map_pow,eb]
    exact (TMA.memV _ _ h _).mpr t.property
  have hpw := genUniform v V h t ht
  have htb : Tendsto (fun n : ℕ => b ^ n) atTop (𝓝 0) :=
    powRoot (m:=p^m) hb (by rw [eb];exact hpw)
  obtain ⟨u,hi,hx,hu⟩ := getEv ((coeV V).comp ι)
    (fun z => (memO V _).mpr (cMem hk ι V z)) hb htb
  have h0 : b ≠ 0 := by
    intro h0
    rw [h0,zero_pow he] at eb
    exact ht.ne_zero (Subtype.ext ((map_eq_zero _).mp eb.symm))
  have ga : g a = a := (iterateFrobenius_inj (B F) p m) (by
    rw [iterateFrobenius_def,iterateFrobenius_def,←map_pow,ha,g.commutes])
  have es : little u he PowerSeries.X = emb V t.val := by
    change u (PowerSeries.expand _ he PowerSeries.X) = _
    rw [PowerSeries.expand_X,map_pow,hx,eb]
  obtain ⟨hs,hs'⟩ := basicExpansion h ht es (fun z => hu _) hpw hq q
  refine ⟨n,q,g,u,psInj u (hx ▸ h0),hu,hi,hs,
    commutePower hu (by rw [hx];exact htb) hi hx _ _ hc ga hg,?_⟩
  rintro _ ⟨z,rfl⟩ hz
  change PowerSeries.map (fr K p n) (PowerSeries.expand _ he z) = PowerSeries.expand _ he z at hz
  rw [PowerSeries.map_expand] at hz
  exact hs' z (hs.inj (congrArg u hz))
end PSEmb

variable {J : Type} [Fintype J] {H' : Subgroup (U I (B F))}
    {σ : G F →* Equiv.Perm I} {d : G F → U I (B F)} {b c : J → M I (B F)}
section Basis
lemma sepDual [DecidableEq J] (hc : Frame H' d σ c) :
    ∃ l, bi l c ∧ ∀ t, sep F (l t) := by
  let K := separableClosure F (B F)
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K (B F))
    (LinearMap.ker_eq_bot.mpr (algebraMap K (B F)).injective)
  let v := (Algebra.linearMap K (B F)).comp q
  have kv (x : K) : v (x:B F) = x := congrArg (Algebra.linearMap K (B F)) (LinearMap.congr_fun hq x)
  obtain ⟨l,hl,_⟩ := hc.dual
  refine ⟨fun t => Matrix.of fun i j => v (l t i j),?_,
    fun t i j => mem_separableClosure_iff.mp (q (l t i j)).property⟩
  intro i j
  have eq : v (proj (l i) (c j)) = proj (Matrix.of fun a b => v (l i a b)) (c j) := by
    simp only [proj,Matrix.of_apply,map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    let z : K := ⟨_,mem_separableClosure_iff.mpr ((hc.fix j).1 a b)⟩
    exact v.map_smul z (l i a b)
  rw [←eq,hl i j,apply_ite v,show v 1 = 1 from kv 1,map_zero]

lemma sepCj (hg : ∀ x, x ∈ H' ↔ ICv.good S x) (hs : stable H' σ)
    (hm : Multi H' d σ) (hb : Frame H' (splitD F I) σ b) (hc : Frame H' d σ c)
    (g : G F) (x : M I (B F)) (hx : x ∈ alg H') (he : sep F x) :
    sep F (cj (d g) x) ∧ sep F (cj (d g)⁻¹ x) := by
  constructor
  · have h : tw d σ g (tw d σ g⁻¹ x) = x := by
      rw [←multiA hm _ _ _ hx,mul_inv_cancel,idAct hm _ hx]
    have e : cj (d g) x = tw (splitD F I) σ g (tw d σ g⁻¹ x) := by
      conv_lhs => rw [← h]
      rw [muEq,cj,←mul_assoc,←mul_assoc,Units.inv_val,one_mul,mul_assoc,Units.inv_val,mul_one]
    rw [e]
    intro i j
    rw [spEq,Matrix.of_apply]
    exact (hc.sepTw g⁻¹ _ hx he _ _).map g.toAlgHom g.injective
  · have h : tw (splitD F I) σ g (tw (splitD F I) σ g⁻¹ x) = x := by
      rw [←multiA (splitM H' σ) _ _ _ hx,mul_inv_cancel,idAct (splitM H' σ) _ hx]
    have e : tw d σ g (tw (splitD F I) σ g⁻¹ x) = cj (d g)⁻¹ x := by rw [muEq,h];rfl
    rw [←e]
    exact hc.sepTw g _ (inA hg hs (d:=splitD F I) (fun _ => H'.one_mem) _ _ hx)
      (hb.sepTw _ _ hx he)

lemma conjMap {L : Type} [Field L] (e : B F →+* L) (a : U I (B F)) (x : M I (B F)) :
    e.mapMatrix (cj a x) = cj (ICv.mp e a) (e.mapMatrix x) := by
  rw [cj,map_mul,map_mul]
  rfl

lemma ringLift {L D : Type} [Field L] [CommRing D] (w : D →+* L) (hw : Function.Injective w)
    (z : U I L) (h : ∀ i j, (∃ x, w x = z.val i j) ∧ ∃ x, w x = z.inv i j) :
    ∃ y : U I D, ICv.mp w y = z := by
  choose a ha using fun i j => (h i j).1
  choose b hb using fun i j => (h i j).2
  have ea : w.mapMatrix (Matrix.of a) = z.val := Matrix.ext ha
  have eb : w.mapMatrix (Matrix.of b) = z.inv := Matrix.ext hb
  have inj : Function.Injective (w.mapMatrix (m:=I)) := by
    intro x y h
    exact Matrix.ext fun i j => hw (congrArg (fun z => z i j) h)
  have ex : Matrix.of a * Matrix.of b = 1 := inj (by rw [map_mul,ea,eb,z.val_inv,map_one])
  have ey : Matrix.of b * Matrix.of a = 1 := inj (by rw [map_mul,ea,eb,z.inv_val,map_one])
  exact ⟨⟨_,_,ex,ey⟩,Units.ext ea⟩
end Basis

section Pair
variable {D L : Type} [CommRing D] [Field L] {u r : D →+* L} {ρ : Equiv.Perm I}
def link (u r : D →+* L) (x y : L) := ∃ z, u z = x ∧ r z = y
def linked (u r : D →+* L) (ρ : Equiv.Perm I) (x y : M I L) :=
  ∀ i j, link u r (x (ρ.symm i) (ρ.symm j)) (y i j)
lemma link.unique (hu : Function.Injective u) {x y z : L}
    (h : link u r x y) (h' : link u r x z) : y = z := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  rw [hu hb]
lemma link.mul {a b c d : L} (ha : link u r a b) (hc : link u r c d) :
    link u r (a*c) (b*d) := by
  obtain ⟨x,rfl,rfl⟩ := ha
  obtain ⟨y,rfl,rfl⟩ := hc
  exact ⟨x*y,map_mul ..,map_mul ..⟩
lemma link.sum {s t : J → L} (h : ∀ i, link u r (s i) (t i)) :
    link u r (∑ i, s i) (∑ i,t i) := by
  choose z hz h' using h
  refine ⟨∑ i, z i,?_,?_⟩ <;> simp only [map_sum,hz,h']
lemma linked.unique (hu : Function.Injective u) {x y z : M I L}
    (h : linked u r ρ x y) (h' : linked u r ρ x z) : y = z :=
  Matrix.ext fun i j => link.unique hu (h i j) (h' i j)
lemma linked.mul {x y z w : M I L} (h : linked u r ρ x y) (h' : linked u r ρ z w) :
    linked u r ρ (x*z) (y*w) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,←Equiv.sum_comp ρ.symm]
  exact link.sum fun a => (h i a).mul (h' a j)
lemma linked.lin {x y : J → M I L} {s t : J → L}
    (h : ∀ i, linked u r ρ (x i) (y i)) (h' : ∀ i, link u r (s i) (t i)) :
    linked u r ρ (TMA.lin x s) (TMA.lin y t) := by
  intro i j
  simp only [TMA.lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact link.sum fun a => (h' a).mul (h a i j)
lemma linked.shift {w : D →+* D} (x : U I D) :
    linked u (u.comp w) ρ (ICv.mp u x).val (ICv.mp u (sh ρ w x)).val ∧
    linked u (u.comp w) ρ (ICv.mp u x).inv (ICv.mp u (sh ρ w x)).inv :=
  ⟨fun i j => ⟨_,rfl,rfl⟩,fun i j => ⟨_,rfl,rfl⟩⟩
end Pair

section Compare
variable {u : PS K →+* E V} {f : K →+* K} {g : G F} {ι : K →+* B F}
    {e : ℕ} {he : e ≠ 0} {L : Type} [Field L]
lemma cjMul (a b : U I L) (x : M I L) : cj (a*b) x = cj b (cj a x) := by
  change b.inv*a.inv*x*(a.val*b.val) = b.inv*(a.inv*x*a.val)*b.val
  simp only [mul_assoc]
lemma cjInv {x y : M I L} {d : U I L} (h : d.val*x*d.inv = y) : x = cj d y := by
  rw [←h,cj,←mul_assoc,←mul_assoc,d.inv_val,one_mul,mul_assoc,d.inv_val,mul_one]
lemma Chart.linkedBase (h : Chart v V ι he f g u) (σ : G F →* Equiv.Perm I) (x : M I (B F))
    (hx : ∀ i j, Unram K v V (x i j)) :
    linked u (u.comp (PowerSeries.map f)) (σ g) ((coeV V).mapMatrix x)
      ((coeV V).mapMatrix (tw (splitD F I) σ g x)) := by
  intro i j
  obtain ⟨t,ht⟩ := hx ((σ g).symm i) ((σ g).symm j) _ h.sub
  rw [spEq]
  exact ⟨_,ht,h.act _ _ ht⟩

set_option maxHeartbeats 1600000 in
lemma Chart.groundLin (h : Chart v V ι he f g u)
    (hc : Frame H' d σ c) (hC : ∀ t i j, Unram K v V (c t i j))
    (a y : U I (PS K)) (hy : ICv.mp u y = ICv.mp (coeV V) (d g))
    (eq : sh (σ g) (PowerSeries.map f) a = a*y)
    (x : M I (B F)) (hx : fixM (splitD F I) σ x) (hB : ∀ i j, Unram K v V (x i j))
    (q : J → E V)
    (hq : cj (ICv.mp u a) ((coeV V).mapMatrix x) = lin ((coeV V).mapMatrix ∘ c) q)
    (r : ∀ j, q j ∈ rootRing u he) :
    ∀ j, q j ∈ ground (coeV V) := by
  classical
  let D := ICv.mp (coeV V) (d g)
  let C := (coeV V).mapMatrix ∘ c
  let t := u.comp (PowerSeries.map f)
  choose z hz ez using r
  have hc' (i : J) : linked u t (σ g) (C i) (cj D (C i)) := by
    have heq : tw (splitD F I) σ g (c i) = cj (d g) (c i) :=
      cjInv ((muEq (d:=d) (σ:=σ) g _).symm.trans ((hc.fix i).2 g))
    have hs := h.linkedBase σ _ (hC i)
    rw [heq,conjMap] at hs
    exact hs
  have h1 := h.linkedBase σ _ hB
  rw [show tw (splitD F I) σ g x = x from hx.2 g] at h1
  obtain ⟨ha,ha'⟩ := linked.shift (u:=u) (w:=PowerSeries.map f) (ρ:=σ g) a
  rw [eq,map_mul,hy] at ha ha'
  have h2 := (ha'.mul h1).mul ha
  change linked u t (σ g) (cj (ICv.mp u a) ((coeV V).mapMatrix x))
    (cj ((ICv.mp u a)*D) ((coeV V).mapMatrix x)) at h2
  rw [cjMul,hq] at h2
  have h3 : linked u t (σ g) (lin C q) (lin (cj D ∘ C) (t ∘ z)) :=
    linked.lin hc' (fun i => ⟨z i,ez i,rfl⟩)
  have h4 : lin C q = lin C (t ∘ z) := cjInj D (by rw [cj_lin D C (t ∘ z)];exact h2.unique h.inj h3)
  have h5 : q = t ∘ z := funext (Fintype.linearIndependent_iffₛ.mp (hc.li (coeV V)) _ _ h4)
  intro i
  rw [←ez i]
  apply h.fix _ (hz i)
  exact h.inj ((congrFun h5 i).symm.trans (ez i).symm)

variable {T : Type} [Fintype T] {b₀ l₀ : T → M I K}
def UnM (K : Type) [Field K] (v : Place F) (V : ValuationSubring (B F))
    (x : M I (B F)) := ∀ i j, Unram K v V (x i j)
lemma Chart.mun [IsAlgClosed K] (h : Chart v V ι he f g u) {x : M I (B F)}
    (hx : UnM K v V x) : rm (rootRing u he) ((coeV V).mapMatrix x) :=
  fun i j => h.un (hx i j)
lemma Chart.test [IsAlgClosed K] (h : Chart v V ι he f g u)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (r : Rec H b₀ l₀)
    {y : U I (PS K)} {z : U I (B F)} (ey : ICv.mp u y = ICv.mp (coeV V) z)
    (hz : ∀ t, UnM K v V (cj z (ι.mapMatrix (b₀ t)))) : Test H he y := by
  have hw (t : T) : rm (rootRing u he) (cj (ICv.mp u y) ((liftK u).mapMatrix (b₀ t))) := by
    rw [ey,h.base]
    have e := h.mun (hz t)
    rw [conjMap] at e
    exact e
  intro x hx
  exact testOfBase he r hH h.inj y hw _ (ICv.go _ ((hH _).mp hx)) (rm.const he x.val)
lemma Chart.conj [IsAlgClosed K] (h : Chart v V ι he f g u)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hg : ∀ x, x ∈ H' ↔ ICv.good S x)
    (r : Rec H b₀ l₀) {a : U I (PS K)} (ha : Test H he a)
    (x : M I (B F)) (hx : UnM K v V x) (hm : x ∈ alg H') :
    rm (rootRing u he) (cj (ICv.mp u a) ((coeV V).mapMatrix x)) := by
  apply recCj (l:=l₀) he u _ (ha.base r u) _ (h.mun hx)
  have e := congrArg (coeV V).mapMatrix (r.span hH hg ι x hm)
  rw [lin_mp] at e
  simp only [Function.comp_def,proj_mp] at e
  rw [h.base]
  exact e
lemma rotGlobal (hs : stable H' σ) (g : G F) (x : U I (B F)) (hx : x ∈ H') :
    rotU (σ g) x ∈ H' := by
  obtain ⟨z,hz,ez⟩ := hs g x hx
  suffices rotU (σ g) x = z by rwa [this]
  apply Units.ext
  ext i j
  change x.val ((σ g).symm i) ((σ g).symm j) = z.val i j
  rw [←ez,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma rotRes (hs : stable H' σ) (ι : K →+* B F)
    (hg : ∀ x, x ∈ H' ↔ ICv.good S x) (hH : ∀ x, x ∈ H ↔ ICv.good S x) (g : G F) :
    ∀ x ∈ H, rotU (σ g) x ∈ H := by
  intro x hx
  have h : ∀ z : U I (B F), ICv.good S z → ICv.good S (rotU (σ g) z) :=
    fun z hz => (hg _).mp (rotGlobal hs g z ((hg _).mpr hz))
  exact (hH _).mpr (rotGood (σ g) ι ι.injective h x ((hH _).mp hx))

variable {p n m : ℕ} [Fact p.Prime] [CharP K p] [CharP F p] [IsAlgClosed K]
    {ep : p^m ≠ 0}
set_option maxHeartbeats 1600000 in
lemma Chart.solution [(vanI (pts H')).IsPrime] (h : Chart v V ι ep (fr K p n) g u)
    (hq : 1 < p ^ n)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hg : ∀ x, x ∈ H' ↔ ICv.good S x)
    (hs : stable H' σ) (r : Rec H b₀ l₀)
    (z : U I (B F)) (hz : z ∈ H')
    (hd : ∀ i j, Unram K v V (z.val i j ^ p^m) ∧ Unram K v V (z.inv i j ^ p^m))
    (ht : ∀ t, UnM K v V (cj z (ι.mapMatrix (b₀ t))) ∧
      UnM K v V (cj z⁻¹ (ι.mapMatrix (b₀ t)))) :
    ∃ a y : U I (PS K), ICv.good S a ∧ Test H ep a ∧ ICv.mp u y = ICv.mp (coeV V) z ∧
      sh (σ g) (PowerSeries.map (fr K p n)) a = a*y := by
  letI := (coeV V).toAlgebra
  haveI : CharP (E V) p := CharP.of_ringHom_of_ne_zero (emb V) p (Fact.out : p.Prime).ne_zero
  haveI : (vanI (pts H)).IsPrime := primeK ι hg hH
  obtain ⟨U₀,hU⟩ := ICv.groupE (coeV V) S H' hg
  obtain ⟨A,hA⟩ := restricted ep r hH h.inj (P:=U₀.comap (ICv.mp u)) (fun x => (hU _).trans (goodOfMap u h.inj x))
  obtain ⟨y,hy⟩ := ringLift u h.inj (ICv.mp (coeV V) z) (fun i j =>
    ⟨h.high (hd i j).1,h.high (hd i j).2⟩)
  have ha : y ∈ A := by
    apply (hA _).mpr
    have h0 : ICv.good S y := (goodOfMap u h.inj _).mp (hy.symm ▸ ICv.go _ ((hg _).mp hz))
    have hi : ICv.mp u y⁻¹ = ICv.mp (coeV V) z⁻¹ := by rw [map_inv,hy,map_inv]
    exact ⟨h0,h.test hH r hy (fun t => (ht t).1),h.test hH r hi (fun t => (ht t).2)⟩
  have hr : ∀ x ∈ H, rotU (σ g)⁻¹ x ∈ H := by rw [←map_inv];exact rotRes hs ι hg hH g⁻¹
  obtain ⟨a,ha,ea⟩ := restrictedLang ep hA hH (σ g) (rotRes hs ι hg hH g) hr p n hq h.inj y ha
  exact ⟨a,y,((hA _).mp ha).1,((hA _).mp ha).2.1,hy,ea⟩

set_option maxHeartbeats 1900000 in
lemma Chart.qs [Infinite F] [DecidableEq J] [(vanI (pts H')).IsPrime]
    (h : Chart v V ι ep (fr K p n) g u)
    (hq : 1 < p ^ n)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hg : ∀ x, x ∈ H' ↔ ICv.good S x)
    (ho : IsOpen (σ.ker : Set (G F))) (hs : stable H' σ) (r : Rec H b₀ l₀)
    (hb : Frame H' (splitD F I) σ b) (hc : Frame H' d σ c)
    {l : J → M I (B F)} (hl : bi l c)
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (hB : ∀ j, UnM K v V (b j)) (hC : ∀ j, UnM K v V (c j)) (hL : ∀ j, UnM K v V (l j))
    (hz : d g ∈ H')
    (hd : ∀ i j, Unram K v V ((d g).val i j ^ p^m) ∧ Unram K v V ((d g).inv i j ^ p^m))
    (ht : ∀ t, UnM K v V (cj (d g) (ι.mapMatrix (b₀ t))) ∧
      UnM K v V (cj (d g)⁻¹ (ι.mapMatrix (b₀ t)))) :
    ∃ z : U I (E V), qs S d σ (coeV V) z ∧ ∀ i j, z.val i j ∈ O V ∧ z.inv i j ∈ O V := by
  obtain ⟨a,y,ha,ta,ey,ea⟩ := h.solution hq hH hg hs r (d g) hz hd ht
  obtain ⟨q,⟨eq,wq,_⟩,_⟩ := hb.change p ho hg hs hc v V hv _ (ICv.go u ha)
  refine ⟨ICv.mp u a,wq.mpr ?_,fun i j => ⟨h.mem _,h.mem _⟩⟩
  intro i j
  refine h.groundLin hc hC a y ey ea _ (hb.fix j) (hB j) _ (eq j) ?_ i
  intro t
  have ht := (hl.map (coeV V)).read (fun k => q.val k j) t
  rw [←eq] at ht
  rw [←ht]
  exact (h.mun (hL t)).proj (h.conj hH hg r ta _ (hB j) (hb.mem j))
end Compare

section Global
variable {W : Place F → ValuationSubring (B F)}
set_option maxHeartbeats 2600000 in
lemma almostCharts (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p] [IsAlgClosed K] [Infinite F]
    [DecidableEq J] [(vanI (pts H')).IsPrime] (hk : finiteOver K p) (ι : K →+* B F)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (hg : ∀ x, x ∈ H' ↔ ICv.good S x) (ho : IsOpen (σ.ker : Set (G F)))
    (hs : stable H' σ) (hd : ∀ g, d g ∈ H') (hl : IsLocallyConstant d) (hm : Multi H' d σ)
    (hb : Frame H' (splitD F I) σ b) (hc : Frame H' d σ c)
    (hv : ∀ v, (W v).comap (algebraMap F (B F)) = v.val) :
    ∀ᶠ v in cofinite, ∃ z : U I (E (W v)), qs S d σ (coeV (W v)) z ∧
        ∀ i j, z.val i j ∈ O (W v) ∧ z.inv i j ∈ O (W v) := by
  have hf (a : F) : ∀ᶠ v : Place F in cofinite, a ∈ v.val := by
    filter_upwards [integralAlmostEverywhere k a] with v h
    change Valued.v (embedLocal v a) ≤ 1 at h
    rwa [localValue,ValuationSubring.valuation_le_one_iff] at h
  have hu (x : M I (B F)) (hx : sep F x) : ∀ᶠ v in cofinite, UnM K v (W v) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => oftenUn hf W hv _ (hx i j)
  let H := H'.comap (ICv.mp ι)
  have hH : ∀ x, x ∈ H ↔ ICv.good S x := pull ι H' hg ι.injective
  obtain ⟨T,ft,b₀,l₀,r⟩ := makeRec H
  obtain ⟨l,hlc,hls⟩ := sepDual hc
  have hB := eventually_all.mpr fun t => hu _ ((hb.fix t).1)
  have hC := eventually_all.mpr fun t => hu _ ((hc.fix t).1)
  have hL := eventually_all.mpr fun t => hu _ (hls t)
  let R := Set.range d
  haveI : CompactSpace (G F) := PL.aut_compact F (B F)
  letI : Finite R := hl.range_finite.to_subtype
  have hd0 : ∀ᶠ m : ℕ in atTop, ∀ z : R, ∀ i j, IsSeparable F (z.val.val i j ^ p ^ m) ∧
      IsSeparable F (z.val.inv i j ^ p ^ m) := by
    refine eventually_all.mpr fun z => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [RadA.sepHigh p (z.val.val i j),RadA.sepHigh p (z.val.inv i j)] with m h₁ h₂
    exact ⟨mem_separableClosure_iff.mp h₁,mem_separableClosure_iff.mp h₂⟩
  obtain ⟨m,hme⟩ := hd0.exists
  have hD := eventually_all.mpr fun z : R => eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (oftenUn (K:=K) hf W hv _ (hme z i j).1).and (oftenUn (K:=K) hf W hv _ (hme z i j).2)
  have hT : ∀ᶠ v in cofinite, ∀ z : R, ∀ t : T, UnM K v (W v) (cj z.val (ι.mapMatrix (b₀ t))) ∧
      UnM K v (W v) (cj z.val⁻¹ (ι.mapMatrix (b₀ t))) := by
    refine eventually_all.mpr fun z => eventually_all.mpr fun t => ?_
    obtain ⟨g,eg⟩ := z.property
    obtain ⟨x,hx,ex⟩ := r.images t
    have hmem : ι.mapMatrix (b₀ t) ∈ alg H' := by
      rw [←ex]
      exact gmem ⟨ICv.mp ι x,hx⟩
    have hsep : sep F (ι.mapMatrix (b₀ t)) := fun i j => cSep hk ι _
    have h := sepCj hg hs hm hb hc g _ hmem hsep
    rw [eg] at h
    exact (hu _ h.1).and (hu _ h.2)
  filter_upwards [hB,hC,hL,hD,hT] with v huB huC huL huD huT
  haveI : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F k v
  obtain ⟨n,hq,g,u,h⟩ := makeChart p m hk ι (hv v) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let z : R := ⟨d g,Set.mem_range_self g⟩
  exact h.qs hq hH hg ho hs r hb hc hlc (hv v) huB huC huL (hd g) (huD z) (huT z)

lemma finalCharts (p : ℕ) [Fact p.Prime] [CharP F p] [Infinite F]
    [DecidableEq J] [(vanI (pts H')).IsPrime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hg : ∀ x, x ∈ H' ↔ ICv.good S x) (ho : IsOpen (σ.ker : Set (G F)))
    (hs : stable H' σ) (hd : ∀ g, d g ∈ H') (hl : IsLocallyConstant d) (hm : Multi H' d σ)
    (hb : Frame H' (splitD F I) σ b) (hc : Frame H' d σ c)
    (hv : ∀ v, (W v).comap (algebraMap F (B F)) = v.val) :
    ∀ᶠ v in cofinite, ∃ z : U I (E (W v)), qs S d σ (coeV (W v)) z ∧
        ∀ i j, z.val i j ∈ O (W v) ∧ z.inv i j ∈ O (W v) := by
  letI : Algebra (ZMod p) (B F) := ZMod.algebra _ _
  let ι : B (ZMod p) →ₐ[ZMod p] B F := IsAlgClosed.lift
  exact almostCharts p (finiteOverB p) ι.toRingHom (ZMod p) hg ho hs hd hl hm hb hc hv
end Global


end
end ITw
open ITw EnvB

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4IntegralInnerTwistTrivialization : (by
  classical
  exact
    ∀ (p n r:ℕ) [Fact p.Prime]
      (F:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F],
    let I:=Fin n
    let J:=Fin r
    let X:=J→ ℤ
    let M:=fun R:Type=>Matrix I I R
    let pair:=fun a b:X=>∑ i,a i * b i
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (d:Γ→ G)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val * (Matrix.of fun i j =>
      g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
    let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
    let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w D→ (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * u i j) →
    (∀ d∈D,pair d.1 h≠0) →
    IsOpen (σ.ker:Set Γ)→ fix h →
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) →
    IsLocallyConstant d →
    (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val)) →
    (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val)) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x →
      (a.inv*x.val*a.val∈loc d v↔x.val∈loc (fun _=>1) v)
    (∀ v,eqs (1 : (M (E v))ˣ)) ∧
    ∀ᶠ v in Filter.cofinite, (∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      ∃ a:(M (E v))ˣ,qs v a ∧ ∀ i j,a.val i j∈O v ∧ a.inv i j∈O v) := by
  classical
  intro p n r hp F _ _ _ I J X M pair ev T Z coord pin model B Γ P S w u D h G d V σ τ
    E O inc tw sep desc loc C eqs deg pos fix simple hn hg hmodel _ _ ho _ hs _ hl hsep hact hv qs
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  change Place F → ValuationSubring (TMA.B F) at V
  let ρ : (Γ → G) → Γ → TMA.U I B := fun e g => (e g).val
  have eq (e : Γ → G) (g : Γ) (x : M B) : tw (e g) g x = EnvB.tw (ρ e) σ g x := by
    rw [EnvB.tw,TMA.twist_eq,←map_inv]
  have locDesc (e : Γ → G) (x : M B) : desc e x ↔ TMA.fixM (ρ e) σ x := by
    apply and_congr_right
    intro _
    apply forall_congr'
    intro g
    rw [eq]
    rfl
  have locEq (e : Γ → G) (v : P) : loc e v = Loc (ρ e) σ (coeV (V v)) := by
    apply congrArg closure
    ext a
    apply exists_congr
    intro y
    rw [locDesc]
    exact and_congr_right fun _ => Matrix.ext_iff
  have hg' : ∀ x, x ∈ G ↔ ICv.good S x := hg
  have hs' : stable G σ := fun g => (hs g).2.1
  haveI : (vanI (pts G)).IsPrime := primeI hmodel.1
  have hd : ∀ g, ρ d g ∈ G := fun g => (d g).property
  have hl' : IsLocallyConstant (ρ d) := hl.comp Subtype.val
  have hm : Multi G (ρ d) σ := by
    intro g h x hx
    rw [←eq,←eq,←eq]
    exact hact g h x hx
  have ha : SAct G (ρ d) σ := by
    intro g x hx h
    rw [←eq]
    exact hsep g x hx h
  obtain ⟨b,hb⟩ := getFrame p ho hg' hs' (d:=splitD F I) (IsLocallyConstant.const _)
    (fun _ => G.one_mem) (splitS G σ) (splitM G σ)
  obtain ⟨c,hc⟩ := getFrame p ho hg' hs' hl' hd ha hm
  constructor
  · intro v
    have hh := ICv.go (coeV (V v)) ((hg' 1).mp G.one_mem)
    rw [map_one] at hh
    exact hh
  have hi := (Conjectures.LanglandsBridges.V4SlFiniteInertiaExceptions (ZMod p) F).2.2.2 V hv
    σ.ker ho
  have he := finalCharts p hg' ho hs' hd hl' hm hb hc hv
  filter_upwards [eventually_cofinite.mpr hi,he] with v hv' hvv
  obtain ⟨z,hz,hin⟩ := hvv
  refine ⟨fun g h => hv' (Subgroup.mem_map_of_mem _ h),z,⟨hz.1,?_⟩,hin⟩
  intro x hx
  rw [locEq,locEq]
  exact hz.2 x hx
