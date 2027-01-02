-- Adapted from the community proof Conjectures.LanglandsBridges.V4MarkedTorusPinnedDescent.Chamber in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob de89da2bb83dec8e13170798dd0f730895c89607.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Weyl
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism

noncomputable section
namespace MDesc
open MvPolynomial SatakeData LiuWeyl.WY
variable (F : Type) [Field F] {B : Type} [Field B] [Algebra F B] {n : ℕ}
set_option maxHeartbeats 800000 in
lemma stable (H : Subgroup (M B n)ˣ)
    (hcl : ∀ x : (M B n)ˣ, (∀ f, vanish H f →
      eval (coord x.val x.inv) f = 0) → x ∈ H)
    (hrat : ∀ f, vanish H f → f ∈ Ideal.span {q | vanish H q ∧
      ∃ a : MvPolynomial (Bi n) F, MvPolynomial.map (algebraMap F B) a = q}) :
    ∀ g : B ≃ₐ[F] B, ∀ x : (M B n)ˣ, x ∈ H ↔ ICv.mp g.toRingEquiv.toRingHom x ∈ H := by
  have hf (g : B ≃ₐ[F] B) (x : (M B n)ˣ) (hx : x ∈ H) :
      ICv.mp g.toRingEquiv.toRingHom x ∈ H := by
    let y := ICv.mp g.toRingEquiv.toRingHom x
    apply hcl
    intro f hv
    have hl : Ideal.span {q | vanish H q ∧
        ∃ a : MvPolynomial (Bi n) F, MvPolynomial.map (algebraMap F B) a = q} ≤
        RingHom.ker (eval (coord y.val y.inv)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨ha,a,rfl⟩
      rw [SetLike.mem_coe,RingHom.mem_ker,eval_map]
      have h := ha x hx
      rw [eval_map] at h
      have hz := congrArg g.toRingEquiv.toRingHom h
      change g.toRingEquiv.toRingHom
        (eval₂Hom (algebraMap F B) (coord x.val x.inv) a) = _ at hz
      have he : (fun i => g.toRingEquiv.toRingHom (coord x.val x.inv i)) = coord y.val y.inv := by
        funext i
        rcases i with ⟨_|_,i,j⟩ <;> rfl
      rw [map_eval₂Hom, show g.toRingEquiv.toRingHom.comp (algebraMap F B) =
        algebraMap F B from RingHom.ext g.commutes,he,map_zero] at hz
      exact hz
    exact hl (hrat f hv)
  intro g x
  refine ⟨hf g x,fun hx => ?_⟩
  have h := hf g.symm _ hx
  have he : ICv.mp g.symm.toRingEquiv.toRingHom (ICv.mp g.toRingEquiv.toRingHom x) = x := by
    apply Units.ext
    ext i j
    exact g.symm_apply_apply _
  rwa [he] at h

variable [Algebra.IsIntegral F B]

lemma localEntry (x : B) : IsLocallyConstant (fun g : B ≃ₐ[F] B => g x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  let E := IntermediateField.adjoin F {x}
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  have op := E.fixingSubgroup_isOpen
  have e : Continuous (fun h : B ≃ₐ[F] B => g⁻¹*h) := continuous_const.mul continuous_id
  have mem := (op.preimage e).mem_nhds (x:=g) (show g⁻¹*g ∈ E.fixingSubgroup by simp)
  refine Filter.Eventually.mono mem fun h hh => ?_
  change g⁻¹*h ∈ E.fixingSubgroup at hh
  rw [IntermediateField.mem_fixingSubgroup_iff] at hh
  have he := hh x
    (IntermediateField.mem_adjoin_simple_self F x)
  change g.symm (h x) = x at he
  exact (g.symm_apply_eq.mp he)

lemma localM (c : (M B n)ˣ) :
    IsLocallyConstant (fun g : B ≃ₐ[F] B => ICv.mp g.toRingEquiv.toRingHom c) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h (i j : Fin n) := (IsLocallyConstant.iff_eventually_eq _).mp
    (localEntry F (c.val i j)) g
  have h' := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (h i))
  exact h'.mono fun _ hh => Units.ext (Matrix.ext hh)

lemma conj_stable (H : Subgroup (M B n)ˣ) (c : (M B n)ˣ)
    (hst : ∀ g : B ≃ₐ[F] B, ∀ x : (M B n)ˣ, x ∈ H ↔ ICv.mp g.toRingEquiv.toRingHom x ∈ H) :
    let C := fun g : B ≃ₐ[F] B => c * (ICv.mp g.toRingEquiv.toRingHom c)⁻¹
    let L := H.map (MulAut.conj c).toMonoidHom
    IsLocallyConstant C ∧ (∀ g g', C (g*g') = C g * ICv.mp g.toRingEquiv.toRingHom (C g')) ∧
    ∀ g x, x ∈ L ↔ C g * ICv.mp g.toRingEquiv.toRingHom x * (C g)⁻¹ ∈ L := by
  intro C L
  have mem (x : (M B n)ˣ) : x ∈ L ↔ c⁻¹*x*c ∈ H := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      change c⁻¹*(c*y*c⁻¹)*c ∈ H
      simpa [mul_assoc] using hy
    · intro hx
      refine ⟨_,hx,?_⟩
      change c*(c⁻¹*x*c)*c⁻¹ = x
      group
  refine ⟨(localM F c).comp (fun u => c*u⁻¹),?_,?_⟩
  · intro g g'
    have he : ICv.mp (g*g').toRingEquiv.toRingHom c =
        ICv.mp g.toRingEquiv.toRingHom (ICv.mp g'.toRingEquiv.toRingHom c) := by
      apply Units.ext
      ext i j
      rfl
    dsimp only [C]
    rw [he,map_mul,map_inv]
    group
  · intro g x
    rw [mem,mem,hst g,map_mul,map_mul,map_inv]
    dsimp [C]
    group
end MDesc
end

noncomputable section
namespace MDesc
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
abbrev A (r : ℕ) := Lattice r ≃ₗ[ℤ] Lattice r
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
  {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {P Q : (M k n)ˣ} {B C : A r}

set_option maxHeartbeats 1850000 in
lemma p_ext {x y : Lattice r} (h : ∀ a, pairing x a = pairing y a) : x=y := by
  funext i
  simpa [pairing,Pi.single_apply] using h (Pi.single i 1)

def adjF (B : A r) (x : Lattice r) : Lattice r :=
  fun i => pairing x (B (Pi.single i 1))

set_option maxHeartbeats 1850000 in
lemma adjp (B : A r) (x y : Lattice r) : pairing (adjF B x) y = pairing x (B y) := by
  have e : ∑ i, y i • (Pi.single i 1 : Lattice r) = y := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← e,map_sum]
  have he (s : Finset (Fin r)) :
      pairing x (∑ i∈s,B (y i • Pi.single i 1)) = ∑ i∈s,adjF B x i * y i := by
    induction s using Finset.induction_on with
    | empty => simp [pairing]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,pair_right_add,ih,map_smul,pair_right_smul,
        mul_comm (y i)]
      rfl
  exact (he _).symm

def trA (B : A r) : A r where
  toFun := adjF B
  invFun := adjF B⁻¹
  left_inv := by
    intro x
    apply p_ext
    intro y
    rw [adjp,adjp]
    exact congrArg (pairing x) (B.apply_symm_apply _)
  right_inv := by
    intro x
    apply p_ext
    intro y
    rw [adjp,adjp]
    exact congrArg (pairing x) (B.symm_apply_apply _)
  map_add' := by
    intro x y
    apply p_ext
    intro z
    rw [adjp,pair_left_add,pair_left_add,adjp,adjp]
  map_smul' := by
    intro c x
    apply p_ext
    intro y
    change pairing (adjF B (c • x)) y = pairing (c • adjF B x) y
    rw [adjp,pair_flip,pair_right_smul,pair_flip (c • _),pair_right_smul,pair_flip y,adjp,pair_flip]

set_option maxHeartbeats 1850000 in
lemma trp (B : A r) (x y : Lattice r) : pairing (trA B x) y = pairing x (B y) := adjp B x y

def du (B : A r) := trA B⁻¹
set_option maxHeartbeats 1850000 in
lemma dual (B : A r) (x y : Lattice r) : pairing (du B x) (B y) = pairing x y := by
  rw [du,trp]
  exact congrArg (pairing x) (B.symm_apply_apply _)

set_option maxHeartbeats 1850000 in
lemma du_mul (B C : A r) : du (B*C) = du B * du C := by
  ext x : 1
  apply p_ext
  intro v
  obtain ⟨y,rfl⟩ := (B*C).surjective v
  rw [dual]
  change _ = pairing (du B (du C x)) (B (C y))
  rw [dual,dual]

def Cov (u : Fin n → Lattice r) (P : (M k n)ˣ) (B : A r) :=
  ∀ i j,P.val i j ≠ 0 → ∀ v, pairing (u i) (B v) = pairing (u j) v

set_option maxHeartbeats 1850000 in
lemma Cov.pair (hp : Cov u P B) (i j) (hn : P.val i j ≠ 0) : u i = du B (u j) := by
  apply p_ext
  intro v
  obtain ⟨x,rfl⟩ := B.surjective v
  rw [dual,hp i j hn]

set_option maxHeartbeats 1850000 in
lemma Cov.align (hp : Cov u P B) (v : Lattice r) :
    RPar.Aligns (SatakeData.grade u (B v)) (SatakeData.grade u v) P.val := by
  intro t
  have e : P.val * pt (SatakeData.grade u v) t = pt (SatakeData.grade u (B v)) t * P.val := by
    ext i j
    rw [pt,pt,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
    by_cases h : P.val i j = 0
    · rw [h,mul_zero,mul_zero]
    rw [SatakeData.grade,SatakeData.grade,hp i j h]
  rw [ad,e,Matrix.inv_eq_right_inv P.val_inv,mul_assoc,P.val_inv,mul_one]

set_option maxHeartbeats 1850000 in
lemma Cov.inv [Infinite k] (hp : Cov u P B) : Cov u P⁻¹ B⁻¹ := by
  intro i j h v
  have H := (hp.align (B.symm v)).rev ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
  rw [B.apply_symm_apply,←Matrix.coe_units_inv] at H
  exact H.eqs ((Matrix.isUnit_iff_isUnit_det _).mp (P⁻¹).isUnit) i j h

set_option maxHeartbeats 1850000 in
lemma Cov.mul (hp : Cov u P B) (hq : Cov u Q C) : Cov u (P*Q) (B*C) := by
  intro i j h v
  rw [Units.val_mul,Matrix.mul_apply] at h
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  change pairing (u i) (B (C v)) = _
  rw [hp i a (left_ne_zero_of_mul ha),hq a j (right_ne_zero_of_mul ha)]

set_option maxHeartbeats 1850000 in
lemma Cov.map (hp : Cov u P B) (e : k →+* k) : Cov u (ICv.mp e P) B := by
  intro i j h
  exact hp i j (fun hn => h ((congrArg e hn).trans (map_zero e)))

set_option maxHeartbeats 1850000 in
lemma Cov.unique (hg : model G u D) (hp : Cov u P B) (hq : Cov u P C) : B=C := by
  obtain ⟨s,hs⟩ := WY.nz_perm P.val ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
  ext x : 1
  apply hg.pair_ext
  intro i
  rw [hp i _ (hs i),hq i _ (hs i)]

end MDesc
end
noncomputable section
namespace MDesc
open MvPolynomial SatakeData LiuWeyl.WY

open LiuWeyl LiuWeyl.WG
variable {k : Type} [Field k] {n : ℕ}

set_option maxHeartbeats 1850000 in
lemma ev_tw {R : Type} [CommRing R] [Algebra k R] (γ : k ≃+* k) (δ : R →+* R)
    (hd : ∀ a, δ (algebraMap k R a) = algebraMap k R (γ a)) (x : M R n) (q : WG.P k n) :
    δ (WG.ev x (MvPolynomial.map γ.symm.toRingHom q)) = WG.ev (x.map δ) q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [map_C,WG.ev,WG.ev,aeval_C,aeval_C,hd]
    exact congrArg _ (γ.apply_symm_apply c)
  | add q r hq hr => rw [map_add,map_add,map_add,hq,hr,map_add]
  | mul_X q i h =>
    rw [map_mul,map_mul,map_mul,h,map_mul,map_X,WG.ev,WG.ev,aeval_X,aeval_X]
    rfl

set_option maxHeartbeats 1850000 in
lemma lineConj (g : (M k n)ˣ) (x : M k n) :
    g.val.map (algebraMap k (Polynomial k)) * WG.line x * g.inv.map (algebraMap k (Polynomial k)) =
    WG.line (g.val * x * g.inv) := by
  have he (z : M k n) : WG.line z = 1 + (Polynomial.X : Polynomial k) • z.map (algebraMap k (Polynomial k)) := by
    ext i j
    simp [WG.line,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
  rw [he,he,mul_add,mul_one,add_mul,← Matrix.map_mul,g.val_inv,
    Matrix.map_one _ (map_zero _) (map_one _),mul_smul_comm,smul_mul_assoc,
    Matrix.map_mul, Matrix.map_mul]

set_option maxHeartbeats 1850000 in
lemma tw_lie {L : Subgroup (M k n)ˣ} {P : (M k n)ˣ}
    (γ : k ≃+* k) (hs : ∀ x : (M k n)ˣ, x ∈ L ↔ P * ICv.mp γ.toRingHom x * P⁻¹ ∈ L)
    {X : M k n} (hx : WG.lie (mats L) X) : WG.lie (mats L) (P.val * X.map γ * P.inv) := by
  intro f hf
  let q := bind₁ (WG.left P.val) (bind₁ (WG.right P.inv) f)
  have hz : WG.zero (mats L) (MvPolynomial.map γ.symm.toRingHom q) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← ev_self]
    apply γ.toRingHom.injective
    rw [ev_tw γ γ.toRingHom (fun _ => rfl),map_zero]
    dsimp only [q]
    rw [left_eval,right_eval,ev_self]
    have e (a : M k n) : a.map (algebraMap k k) = a := by ext; rfl
    rw [e,e]
    exact hf _ (mats_mem ((hs x).mp hx))
  have h0 : (WG.ev (WG.line X) (MvPolynomial.map γ.symm.toRingHom q)).coeff 1 = 0 := hx _ hz
  let δ := Polynomial.mapRingHom γ.toRingHom
  have hδ (a : k) : δ (algebraMap k (Polynomial k) a) =
      algebraMap k (Polynomial k) (γ a) := Polynomial.map_C γ.toRingHom
  have hm : (WG.line X).map δ = WG.line (X.map γ) := by
    ext i j
    simp only [WG.line,Matrix.map_apply,Matrix.of_apply,δ, Polynomial.coe_mapRingHom,
      Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
    simp [Matrix.one_apply]
  have eq := ev_tw γ δ hδ (WG.line X) q
  rw [hm] at eq
  dsimp only [q] at eq
  rw [left_eval,right_eval,lineConj] at eq
  change (WG.ev (WG.line (P.val * X.map γ * P.inv)) f).coeff 1 = 0
  rw [← eq]
  change (Polynomial.map γ.toRingHom _).coeff 1 = 0
  rw [Polynomial.coeff_map,h0,map_zero]

end MDesc
end

noncomputable section
namespace MDesc
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
  {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {a b : Lattice r} {P : (M k n)ˣ} {B : A r}

set_option maxHeartbeats 1850000 in
lemma Cov.edge [Infinite k] (hp : Cov u P B) (γ : k ≃+* k) (X : M k n) {i j : Fin n}
    (h : (P.val * X.map γ * P.inv) i j ≠ 0) :
    ∃ i' j', X i' j' ≠ 0 ∧ u i = du B (u i') ∧ u j = du B (u j') := by
  rw [Matrix.mul_apply] at h
  obtain ⟨j',_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hl := left_ne_zero_of_mul hj
  rw [Matrix.mul_apply] at hl
  obtain ⟨i',_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  refine ⟨i',j',?_,hp.pair _ _ (left_ne_zero_of_mul hi),?_⟩
  · exact fun hz => right_ne_zero_of_mul hi ((congrArg γ hz).trans (map_zero γ))
  · apply p_ext
    intro v
    obtain ⟨v,rfl⟩ := B.surjective v
    rw [dual,← hp.inv j' j (right_ne_zero_of_mul hj) (B v)]
    exact congrArg (pairing (u j')) (B.symm_apply_apply _)

set_option maxHeartbeats 1850000 in
lemma liePin {X : M k n} (hx : pin G u a X) : lie (mats G) X := by
  intro p hp
  let f : IX n → Bi n := fun i => (true,i)
  have hz : vanish G (MvPolynomial.rename f p) := by
    intro x hx
    rw [MvPolynomial.eval_rename]
    exact hp _ (mats_mem hx)
  have e := hx.2.2 _ hz
  rw [MvPolynomial.eval₂_rename] at e
  simpa only [Function.comp_def,SatakeData.coord,f,↓reduceIte,mul_comm Polynomial.X] using e

set_option maxHeartbeats 1850000 in
lemma reflect_matrix [Infinite k] (x : (M k n)ˣ) :
    (∀ t : Fin r → kˣ, x.val * tor u t * x.inv = tor u (reflectParam a b t)) ↔
    (∀ i j, x.val i j ≠ 0 → u j = u i - pairing (u i) b • a) := by
  constructor
  · intro he i j hij
    apply p_ext
    intro y
    rw [pairing_sub,pair_flip (_ • a),pair_right_smul,pair_flip y]
    apply zpow_eq_ext (k:=k)
    intro c
    let t : Fin r → kˣ := fun l => c ^ y l
    have hm : x.val * tor u t = tor u (reflectParam a b t) * x.val := by
      rw [← he,Matrix.mul_assoc,x.inv_val,mul_one]
    have hχ : chi t (u j) = chi (reflectParam a b t) (u i) := by
      apply Units.ext
      have h0 := congrArg (fun z : M k n => z i j) hm
      change (x.val * tor u t) i j = (tor u (reflectParam a b t) * x.val) i j at h0
      rw [tor,tor,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (x.val i j)] at h0
      exact mul_right_cancel₀ hij h0
    rw [chi_reflect] at hχ
    simp only [t,chi_pow] at hχ
    rw [← zpow_mul,div_eq_mul_inv,← zpow_sub,mul_comm (pairing a y)] at hχ
    exact congrArg Units.val hχ
  · intro hs t
    have hm : x.val * tor u t = tor u (reflectParam a b t) * x.val := by
      ext i j
      rw [tor,tor,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (x.val i j)]
      by_cases hij : x.val i j = 0
      · rw [hij,mul_zero,mul_zero]
      rw [hs i j hij,chi_reflect]
      have he : chi t (u i - pairing (u i) b • a) = chi t (u i) / chi t a ^ pairing (u i) b := by
        simp only [chi,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zpow_sub,
          ← div_eq_mul_inv,Finset.prod_div_distrib,← Finset.prod_zpow]
        congr 1
        apply Finset.prod_congr rfl
        intro l _
        rw [← zpow_mul,mul_comm]
      rw [he]
    rw [hm,Matrix.mul_assoc,x.val_inv,mul_one]

set_option maxHeartbeats 1850000 in
lemma root_cov [IsAlgClosed k] (hg : model G u D) (γ : k ≃+* k)
    (hs : ∀ x : (M k n)ˣ, x ∈ G ↔ P * ICv.mp γ.toRingHom x * P⁻¹ ∈ G)
    (hp : Cov u P B) : ∀ d ∈ D, (du B d.1,B d.2) ∈ D := by
  rintro ⟨a,b⟩ hab
  obtain ⟨⟨na,X,hx⟩,hpab,x,hxg,hr⟩ := (hg.2.2.2.2.2.2 a b).mp hab
  apply (hg.2.2.2.2.2.2 (du B a) (B b)).mpr
  refine ⟨⟨fun hn => na ((map_eq_zero_iff (du B) (du B).injective).mp hn),
    _,pin_of_lie (tw_lie γ hs (liePin hx)) ?_ ?_⟩,(dual _ _ _).trans hpab,
    _,(hs x).mp hxg,?_⟩
  · intro he
    have h := congrArg (fun z => P.inv * z * P.val) he
    simp only [← mul_assoc,P.inv_val,one_mul,zero_mul,mul_zero] at h
    rw [mul_assoc,P.inv_val,mul_one] at h
    apply hx.1
    ext i j
    exact γ.injective ((congrArg (fun z : M k n => z i j) h).trans (map_zero γ).symm)
  · intro i j h
    obtain ⟨i',j',h',ei,ej⟩ := hp.edge γ X h
    rw [ei,ej,← map_sub,hx.2.1 i' j' h']
  · apply (reflect_matrix _).mpr
    intro i j h
    obtain ⟨i',j',h',ei,ej⟩ := hp.edge γ x.val h
    rw [ei,ej,(reflect_matrix (u:=u) (a:=a) (b:=b) x).mp hr i' j' h',map_sub,map_smul,dual]
end MDesc
end

noncomputable section
namespace MDesc
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
  {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {P Q : (M k n)ˣ} {B C : A r}

def Turns (G : Subgroup (M k n)ˣ) (u : Fin n → Lattice r) (P:(M k n)ˣ) :=
  ∀ x:Lattice r,∀ t:kˣ,ad P.val (pt (SatakeData.grade u x) t) ∈ mats G

set_option maxHeartbeats 1850000 in
lemma turns (hg : model G u D) (γ : k ≃+* k)
    (hs : ∀ x, x ∈ G ↔ P * ICv.mp γ.toRingHom x * P⁻¹ ∈ G) : Turns G u P := by
  intro b t
  let f := Units.mapEquiv γ.toMulEquiv
  obtain ⟨a,rfl⟩ := f.surjective t
  obtain ⟨x,hx,e⟩ := hg.grade_co b a
  refine ⟨_,(hs x).mp hx,?_⟩
  change P.val * x.val.map γ * (P⁻¹).val = _
  rw [e,ad,Matrix.inv_eq_right_inv P.val_inv]
  suffices H : (pt (SatakeData.grade u b) a).map γ = pt (SatakeData.grade u b) (f a) by
    rw [H]; rfl
  ext i j
  simp only [pt, Matrix.map_apply, Matrix.diagonal_apply]
  split
  · exact congrArg Units.val (map_zpow f _ _)
  · exact map_zero γ

variable [IsAlgClosed k]
set_option maxHeartbeats 1850000 in
lemma regularD (hg : model G u D) :
    ∃ h, General (mats G) (SatakeData.grade u h) ∧ ∀ d∈D,pairing d.1 h ≠ 0 := by
  obtain ⟨v,hv⟩ := WC.exists_general (group G)
  obtain ⟨h,rfl⟩ := hg.coordinates v hv.1
  refine ⟨h,hv,?_⟩
  intro d hd hz
  obtain ⟨⟨hne,X,hx⟩,_⟩ := (hg.2.2.2.2.2.2 _ _).mp hd
  obtain ⟨i,j,_,he⟩ := RPar.Roots.pinEntry (G:=G) (w:=u) hx
  rw [← he,pairing_sub] at hz
  apply hne
  rw [←he,sub_eq_zero]
  funext l
  exact hv.2 _ _ (sub_eq_zero.mp hz) _ (hg.coord_co l)

set_option maxHeartbeats 1850000 in
lemma lift (hg : model G u D) (hg0 : General (mats G) (SatakeData.grade u h))
    (ht : Turns G u P)
    (he : RPar.Aligns (SatakeData.grade u b) (SatakeData.grade u h) P.val) :
    ∃ B:A r, Cov u P B ∧ B h = b := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  obtain ⟨s,hs⟩ := WY.nz_perm P.val hu
  have eq (i j) (hn : P.val i j ≠ 0) (x : Lattice r) :
      pairing (u (s i)) x = pairing (u j) x :=
    hg0.2 (s i) j ((he.eqs hu _ _ (hs i)).symm.trans (he.eqs hu i j hn)) _ (hg.grade_co x)
  have lift1 (x:Lattice r) : ∃ y:Lattice r, ∀ i,pairing (u i) y = pairing (u (s i)) x := by
    let v := fun i => pairing (u (s i)) x
    have hc : co (mats G) v := by
      intro t
      have e : P.val * pt (SatakeData.grade u x) t = pt v t * P.val := by
        ext i j
        rw [pt,pt,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
        by_cases h : P.val i j = 0
        · rw [h,mul_zero,mul_zero]
        rw [SatakeData.grade,←eq i j h x]
      have h1 := ht x t
      rw [ad,e,Matrix.inv_eq_right_inv P.val_inv,mul_assoc,P.val_inv,mul_one] at h1
      exact h1
    obtain ⟨y,hy⟩ := hg.coordinates v hc
    exact ⟨y,fun i => congrFun hy i⟩
  choose f hf using lift1
  have liftN (m:ℕ) (x:Lattice r) : ∃ y:Lattice r, ∀ i,pairing (u i) y = pairing (u ((s^m) i)) x := by
    induction m with
    | zero => exact ⟨x,by simp⟩
    | succ m ih =>
      obtain ⟨y,hy⟩ := ih
      refine ⟨f y,fun i => ?_⟩
      rw [hf,hy,pow_succ]
      rfl
  have inv : s ^ (orderOf s - 1) = s⁻¹ := by
    apply mul_right_cancel (b:=s)
    rw [←pow_succ,Nat.sub_add_cancel (orderOf_pos s),pow_orderOf_eq_one,inv_mul_cancel]
  have l := liftN (orderOf s-1)
  rw [inv] at l
  choose g hg' using l
  let A : Lattice r ≃ₗ[ℤ] Lattice r :=
    { toFun := f
      invFun := g
      left_inv := by
        intro e
        apply hg.pair_ext
        intro i
        rw [hg',hf]; simp
      right_inv := by
        intro e
        apply hg.pair_ext
        intro i
        rw [hf,hg']; simp
      map_add' := by
        intro e v
        apply hg.pair_ext
        intro i
        rw [hf,pair_right_add,pair_right_add,hf,hf]
      map_smul' := by
        intro c e
        change f (c • e) = c • f e
        apply hg.pair_ext
        intro i
        rw [hf,pair_right_smul,pair_right_smul,hf] }
  refine ⟨A,fun i j hj v => (hf v i).trans (eq i j hj v),?_⟩
  exact hg.pair_ext (fun i => (hf h i).trans (he.eqs hu i _ (hs i)).symm)

set_option maxHeartbeats 1850000 in
lemma orient (hg : model G u D) (hr : RPar.Roots.Refl D) (ht : RPar.Roots.Two D)
    (gen : General (mats G) (SatakeData.grade u h)) (t : Turns G u P) :
    ∃ y:G,∃ B:A r,Cov u (y.val*P) B ∧ RPar.Roots.Dom D h (B h) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  obtain ⟨b,hb,y,⟨Y,hY,rfl⟩,hal⟩ :=
    RPar.Roots.dominant (G:=G) (w:=u) (c:=P.val) (e:=SatakeData.grade u h) hg hr ht h hu (t h)
  have hu' : Turns G u (Y*P) := by
    intro x z
    rw [Units.val_mul,ad_mul]
    exact RPar.ad_mem (group G) ⟨Y,hY,rfl⟩ (t x z)
  obtain ⟨B,hcov,hB⟩ := lift hg gen hu' (b:=b) hal
  exact ⟨⟨Y,hY⟩,B,hcov,hB.symm ▸ hb⟩
end MDesc
end
noncomputable section
namespace MDesc
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
  {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {P Q : (M k n)ˣ} {B C : A r}
set_option maxHeartbeats 1850000 in
lemma Cov.normalizes (hg : model G u D) (hp : Cov u P B) (hm : P ∈ G)
    (x : M k n) (hx : T (mats G) x) : T (mats G) (P.val * x * P.val⁻¹) := by
  obtain ⟨s,hs⟩ := WY.nz_perm P.val ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
  refine ⟨RPar.ad_mem (group G) ⟨P,hm,rfl⟩ hx.1,?_⟩
  obtain ⟨t,rfl⟩ := hg.diag_of_comm hx.1 (fun t => comm_diag hx.2 (tor_diag u t))
  let F := Matrix.diagonal fun i => (chi t (u (s i))).val
  have e : P.val * tor u t = F * P.val := by
    ext i b
    rw [tor,Matrix.mul_diagonal]
    unfold F
    rw [Matrix.diagonal_mul]
    by_cases h : P.val i b = 0
    · rw [h,zero_mul,mul_zero]
    have eq : u (s i) = u b := (du B).injective ((hp.pair i _ (hs i)).symm.trans (hp.pair i b h))
    rw [eq,mul_comm]
  rw [e,Matrix.inv_eq_right_inv P.val_inv,mul_assoc,P.val_inv,mul_one]
  exact fun _ _ h => Matrix.diagonal_apply_ne _ h

set_option maxHeartbeats 1850000 in
lemma Cov.inner_one [IsAlgClosed k] (hg : model G u D) (hp : Cov u P B)
    (hm : P ∈ G) (hr : ∀ d∈D,pairing d.1 h ≠ 0)
    (hpos : ∀ d∈D,0 < pairing d.1 h → 0 < pairing d.1 (B h)) : B = 1 := by
  have hn : normal (mats G) P.val := by
    refine ⟨⟨P,hm,rfl⟩,hp.normalizes hg hm,?_⟩
    intro t ht
    have H := hp.inv.normalizes hg (G.inv_mem hm) t ht
    rw [←Matrix.coe_units_inv,inv_inv,Matrix.coe_units_inv] at H
    exact H
  have ht : P ∈ torGroup G := by
    by_contra hn'
    obtain ⟨d,hd,he⟩ := hg.simple_descent h (B h) hr hm (normal_torGroup hn) hn'
      (fun i j hij => hp i j hij h)
    have hh := Finset.mem_filter.mp hd.1
    exact (hpos d hh.1 hh.2).not_ge he.le
  have hd := (show T (mats G) P.val from ht).2
  obtain ⟨s,hs⟩ := WY.nz_perm P.val ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
  ext x : 1
  apply hg.pair_ext
  intro i
  have he : i = s i := by_contra fun ne => hs i (hd _ _ ne)
  exact (hp i _ (hs i) x).trans (congrArg (fun j => pairing (u j) x) he.symm)

end MDesc
end
noncomputable section
namespace MDesc
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
  {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {P Q : (M k n)ˣ} {B C : A r}

variable {Γ : Type} [Group Γ]

set_option maxHeartbeats 1850000 in
lemma average (hr : RPar.Roots.Refl D) (ht : RPar.Roots.Two D)
    (hreg : ∀ d∈D,pairing d.1 h ≠ 0)
    (β : Γ →* A r) (hf : (Set.range β).Finite)
    (hp : ∀ g,∀ d∈D,0 < pairing d.1 h → 0 < pairing d.1 (β g h)) :
    ∃ a:Lattice r,(∀d∈D,pairing d.1 a ≠ 0) ∧ ∀g,β g a = a := by
  classical
  let : Finite β.range := hf.to_subtype
  let := Fintype.ofFinite β.range
  let a := ∑ b:β.range,b.val h
  have pos (d) (hd:d ∈ D) (hx:0 < pairing d.1 h) : 0 < pairing d.1 a := by
    have eq (s:Finset β.range) :
        pairing d.1 (∑ b∈s,b.val h) = ∑ b∈s,pairing d.1 (b.val h) := by
      induction s using Finset.induction_on with
      | empty => simp [pairing]
      | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,pair_right_add,ih]
    unfold a; rw [eq]
    apply Finset.sum_pos _ Finset.univ_nonempty
    rintro ⟨_,⟨g,rfl⟩⟩ _
    exact hp g d hd hx
  refine ⟨a,?_,?_⟩
  · intro d hd
    rcases lt_or_gt_of_ne (hreg d hd) with he|he
    · have h0 (x : Lattice r) : pairing (-d.1) x = -pairing d.1 x := by
        simp [pairing,Finset.sum_neg_distrib]
      have hn : 0 < pairing (-d.1) h := by rw [h0]; omega
      have H : 0 < pairing (-d.1) a := pos _ (RPar.Roots.negative hr ht hd) hn
      rw [h0] at H
      omega
    exact (pos d hd he).ne'
  · intro g
    let b : β.range := ⟨β g,g,rfl⟩
    unfold a
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft b) _ _ (fun _ => rfl)

set_option maxHeartbeats 1850000 in
lemma du_one : du (r:=r) 1 = 1 := by
  ext x : 1
  apply p_ext
  exact fun y => dual 1 x y

omit [Group Γ] in
set_option maxHeartbeats 1850000 in
lemma finite_action (hg : model G u D) (v:Γ → A r) (p:Γ → (M k n)ˣ)
    (hc:∀ g,Cov u (p g) (v g)) : (Set.range v).Finite := by
  classical
  choose s hs using fun g => WY.nz_perm (p g).val ((Matrix.isUnit_iff_isUnit_det _).mp (p g).isUnit)
  have he : ∀ g g', s g = s g' → v g = v g' := by
    intro g g' h
    ext x : 1
    apply hg.pair_ext
    intro i
    rw [hc g i _ (hs g i),hc g' i _ (hs g' i),h]
  let w : Equiv.Perm (Fin n) → A r := fun t => if h : ∃ g, s g = t then v h.choose else 1
  apply Set.Finite.subset (Set.finite_range w)
  rintro _ ⟨g,rfl⟩
  refine ⟨s g,?_⟩
  dsimp [w]
  split
  · rename_i h
    exact he _ _ h.choose_spec
  · rename_i h
    exact False.elim (h ⟨g,rfl⟩)

end MDesc
end
noncomputable section
namespace MDesc
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
  {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {P Q : (M k n)ˣ} {B C : A r}

def Pos (D : Finset (Lattice r × Lattice r)) (h : Lattice r) (B : A r) :=
  ∀ d∈D, (du B d.1,B d.2)∈D ∧ (0 < pairing (du B d.1) h ↔ 0 < pairing d.1 h)

set_option maxHeartbeats 1850000 in
lemma pos_of_dom (hr : RPar.Roots.Refl D) (ht : RPar.Roots.Two D) (hreg : ∀ d∈D,pairing d.1 h ≠ 0)
    (hd : RPar.Roots.Dom D h (B h)) (hc : ∀ d∈D, (du B d.1,B d.2)∈D) : Pos D h B := by
  intro d he
  refine ⟨hc d he, ?_⟩
  have hr' : RPar.Roots.Reg D h := hreg
  have t := hd.refines hr'
  have e : pairing (du B d.1) (B h) = pairing d.1 h := dual B _ _
  constructor
  · intro hp
    exact lt_of_le_of_ne (e ▸ (show 0 ≤ pairing (du B d.1) (B h) from hd _ (hc d he) hp))
      (hreg d he).symm
  · intro hp
    exact t.pos hr ht (hc d he) (show 0 < pairing (du B d.1) (B h) by rw [e];exact hp)
set_option maxHeartbeats 1850000 in
lemma Pos.mul (hb : Pos D h B) (hc : Pos D h C) : Pos D h (B*C) := by
  intro d hd
  rw [du_mul]
  obtain ⟨hm,he⟩ := hc d hd
  exact ⟨(hb _ hm).1,(hb _ hm).2.trans he⟩
set_option maxHeartbeats 1850000 in
lemma Pos.inv (hb : Pos D h B) : Pos D h B⁻¹ := by
  let f : ↥D → ↥D := fun d => ⟨_,(hb d.val d.property).1⟩
  have inj : Function.Injective f := by
    intro x y e
    have hxy := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext ((du B).injective (congrArg Prod.fst hxy))
      (B.injective (congrArg Prod.snd hxy)))
  have he (v : Lattice r) : du B⁻¹ (du B v) = v := by
    apply p_ext
    intro x
    have eq := dual B⁻¹ (du B v) (B x)
    change pairing _ (B.symm (B x)) = _ at eq
    rw [B.symm_apply_apply,dual] at eq
    exact eq
  intro d hd
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨d,hd⟩
  have eq : (du B x.val.1,B x.val.2) = d := congrArg Subtype.val hx
  subst d
  change (du B⁻¹ (du B x.val.1), B.symm (B x.val.2)) ∈ D ∧
    (0 < pairing (du B⁻¹ (du B x.val.1)) h ↔ 0 < pairing (du B x.val.1) h)
  rw [he,B.symm_apply_apply]
  exact ⟨x.property,(hb _ x.property).2.symm⟩

end MDesc
end
noncomputable section
namespace MDesc
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
  {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {P Q : (M k n)ˣ} {B C : A r}

set_option maxHeartbeats 1850000 in
lemma Pos.forward (hb : Pos D h B) (d) (hd:d ∈ D) (hx:0 < pairing d.1 h) :
    0 < pairing d.1 (B h) := by
  have H := (hb.inv d hd).2.mpr hx
  rw [du,trp,inv_inv] at H
  exact H

set_option maxHeartbeats 1850000 in
lemma adjust_mem (y:G) (x:(M k n)ˣ) : x ∈ G ↔ y.val * x * y.val⁻¹ ∈ G := by
  constructor
  · exact fun hx => G.mul_mem (G.mul_mem y.property hx) (G.inv_mem y.property)
  · intro hx
    have H := G.mul_mem (G.mul_mem (G.inv_mem y.property) hx) y.property
    simpa [mul_assoc] using H

variable {F : Type} [Field F] [Algebra F k]
  {c : (k ≃ₐ[F] k) → (M k n)ˣ}

set_option maxHeartbeats 1850000 in
lemma amend (hs : ∀ g : k ≃ₐ[F] k,∀ x, x ∈ G ↔
    c g * ICv.mp g.toRingEquiv.toRingHom x * (c g)⁻¹ ∈ G)
    (y:(k ≃ₐ[F] k) → G) (g:k ≃ₐ[F] k) (x:(M k n)ˣ) : x∈G ↔
    ((y g).val*c g) * ICv.mp g.toRingEquiv.toRingHom x * ((y g).val*c g)⁻¹ ∈ G := by
  rw [hs g x,adjust_mem (y g) (c g * _ * (c g)⁻¹),mul_inv_rev]
  simp only [mul_assoc]

set_option maxHeartbeats 1850000 in
lemma law [IsAlgClosed k] (hg : model G u D)
    (hreg : ∀ d∈D,pairing d.1 h ≠ 0)
    (hm : ∀ g g', c (g*g') = c g * ICv.mp g.toRingEquiv.toRingHom (c g'))
    (hs : ∀ g,∀ x, x ∈ G ↔ c g * ICv.mp g.toRingEquiv.toRingHom x * (c g)⁻¹ ∈ G)
    (y:(k ≃ₐ[F] k) → G) (v:(k ≃ₐ[F] k) → A r)
    (hp:∀ g,Cov u ((y g).val*c g) (v g)) (ht:∀g, Pos D h (v g))
    (g g':k ≃ₐ[F] k) : v (g*g') = v g * v g' := by
  have hc := ((hp g).mul ((hp g').map g.toRingEquiv.toRingHom)).mul (hp (g*g')).inv
  have H := ((ht g).mul (ht g')).mul (ht (g*g')).inv
  have hx := G.mul_mem (G.mul_mem (y g).property ((hs g _).mp (y g').property))
    (G.inv_mem (y (g*g')).property)
  have e : (y g).val*c g * ICv.mp g.toRingEquiv.toRingHom ((y g').val*c g') *
      ((y (g*g')).val*c (g*g'))⁻¹ =
      (y g).val * (c g * ICv.mp g.toRingEquiv.toRingHom (y g').val * (c g)⁻¹) * (y (g*g')).val⁻¹ := by
    rw [map_mul,hm]
    group
  rw [e] at hc
  exact (mul_inv_eq_one.mp (hc.inner_one hg hx hreg H.forward)).symm

set_option maxHeartbeats 1850000 in
lemma choices [IsAlgClosed k] (hg : model G u D)
    (hr : RPar.Roots.Refl D) (ht : RPar.Roots.Two D)
    (gen : General (mats G) (SatakeData.grade u h))
    (hl : IsLocallyConstant c)
    (hs : ∀ g,∀ x, x ∈ G ↔ c g * ICv.mp g.toRingEquiv.toRingHom x * (c g)⁻¹ ∈ G) :
    ∃ y : (k ≃ₐ[F] k) → G, ∃ v : (k ≃ₐ[F] k) → A r,
      IsLocallyConstant y ∧ IsLocallyConstant v ∧
      (∀ g,Cov u ((y g).val*c g) (v g)) ∧ ∀ g,RPar.Roots.Dom D h (v g h) := by
  have ex (z : Set.range c) : ∃ y:G,∃ B:A r,Cov u (y.val*z.val) B ∧ RPar.Roots.Dom D h (B h) := by
    obtain ⟨z,g,rfl⟩ := z
    exact orient hg hr ht gen (turns hg g.toRingEquiv (hs g))
  choose y v hy hv using ex
  let r : (k ≃ₐ[F] k) → Set.range c := Set.rangeFactorization c
  have hr' : IsLocallyConstant r := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hl g] with g' he
    exact Subtype.ext he
  exact ⟨y ∘ r, v ∘ r, hr'.comp y,hr'.comp v,fun g => hy (r g), fun g => hv (r g)⟩

end MDesc
end
noncomputable section
namespace MDesc
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC SatakeData
open SatakeData.WeylStep
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
  {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {P Q : (M k n)ˣ} {B C : A r}
variable {F : Type} [Field F] [Algebra F k]

set_option maxHeartbeats 1850000 in
theorem adjust [IsAlgClosed k] (hg : model G u D)
    (hr : RPar.Roots.Refl D) (ht : RPar.Roots.Two D)
    (c : (k ≃ₐ[F] k) → (M k n)ˣ)
    (hl : IsLocallyConstant c)
    (hm : ∀ g g', c (g*g') = c g * ICv.mp g.toRingEquiv.toRingHom (c g'))
    (hs : ∀ g,∀ x, x ∈ G ↔ c g * ICv.mp g.toRingEquiv.toRingHom x * (c g)⁻¹ ∈ G) :
    ∃ (h:Lattice r) (α β : (k ≃ₐ[F] k) →* A r),
      (∀d∈D,pairing d.1 h ≠ 0) ∧
      (∀g x y,pairing (α g x) (β g y) = pairing x y) ∧
      (∀ g,∀d∈D,(α g d.1,β g d.2)∈D) ∧
      (∀g,β g h=h) ∧ Set.Finite (Set.range α) ∧ IsOpen (α.ker : Set (k ≃ₐ[F] k)) ∧
      ∃ y : (k ≃ₐ[F] k) → G, IsLocallyConstant y ∧
      let P:=fun g => (y g).val*c g
      (∀ g i j,(P g).val i j ≠ 0 → u i = α g (u j)) ∧
      (∀ g x, x∈G ↔ P g * ICv.mp g.toRingEquiv.toRingHom x * (P g)⁻¹ ∈ G) := by
  obtain ⟨h,gen,hreg⟩ := regularD hg
  obtain ⟨y,v,hy,hv,hp,hd⟩ := choices hg hr ht gen hl hs
  have ht' (g) : Pos D h (v g) :=
    pos_of_dom hr ht hreg (hd g) (root_cov hg g.toRingEquiv (amend hs y g) (hp g))
  have m := law hg hreg hm hs y v hp ht'
  have e : v 1 = 1 := by
    have t := m 1 1
    rw [one_mul] at t
    exact mul_left_cancel ((t.symm).trans (mul_one _).symm)
  let β : (k ≃ₐ[F] k) →* A r := ⟨⟨v,e⟩,m⟩
  let α : (k ≃ₐ[F] k) →* A r :=
    { toFun := fun g => du (v g)
      map_one' := by rw [e,du_one]
      map_mul' := by intro g g'; rw [m,du_mul] }
  have hf := finite_action hg v _ hp
  obtain ⟨a,ha,hfix⟩ := average hr ht hreg β hf (fun g => (ht' g).forward)
  have hfi : (Set.range α).Finite := by
    change (Set.range (du ∘ v)).Finite
    rw [Set.range_comp]
    exact hf.image _
  exact ⟨a,α,β,ha,fun g => dual (v g),fun g d hd' => (ht' g d hd').1,hfix,hfi,
    (hv.comp du).isOpen_fiber 1,y,hy,fun g => (hp g).pair,amend hs y⟩
end MDesc
end

namespace MDesc
lemma localSig {A B C : Type} [Group A] [TopologicalSpace A] [ContinuousMul A] [Group B] [Group C]
    {α:A →* B} {σ:A →* C} (ha:IsOpen (α.ker:Set A)) (hs:∀ g,σ g=1 ↔ α g=1) :
    IsLocallyConstant σ := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹*y) ⁻¹' (α.ker:Set A),ha.preimage (continuous_const.mul continuous_id),?_,?_⟩
  · change x⁻¹*x ∈ α.ker
    rw [inv_mul_cancel]
    exact α.ker.one_mem
  intro y hy
  have h := (hs (x⁻¹*y)).mpr hy
  rw [map_mul,map_inv,inv_mul_eq_one] at h
  exact h.symm
end MDesc

noncomputable section
namespace RouteScale
open MvPolynomial Orbit4 PinnedJet
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {a : Xr r}

open PinBundle PinHeight PinLines FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable [IsAlgClosed k] {D : Finset (Xr r × Xr r)} {h : Xr r}

lemma simp_nonpos (hg : Model G w D) (hr : ∀ d ∈ D, PinCheck.dot d.1 h ≠ 0)
    {x y : Xr r} (hx : x ∈ (chosen D h).image Prod.fst)
    (hy : y ∈ (chosen D h).image Prod.fst) (hxy : x ≠ y) : gram D x y ≤ 0 := by
  obtain ⟨T,ht⟩ := PinLines.torus hg
  have ex := (PinExtreme.primary_iff hg ht h hr _).mp hx
  have ey := (PinExtreme.primary_iff hg ht h hr _).mp hy
  obtain ⟨b,hb⟩ := (mem_root hg ht).mp ex.1.1
  obtain ⟨d,hd⟩ := (mem_root hg ht).mp ey.1.1
  by_contra! pos
  have hp := (gram_sign hg hd x).1.mp pos
  rw [pairing_comm] at hp
  have hu := PinExtreme.subtract hg ht ey.1 hd ex.1 hb (Ne.symm hxy) hp
  rcases lt_or_gt_of_ne ((primary hg ht h hr).1 _ hu) with he|he
  · have hu' : Positive T G (y-x) := by
      rw [← neg_sub]
      exact pos_neg T (L:=G) (reflection_exists (geom hg) T).coroot hu
    have hz : 0 < height h (y-x) := by rw [map_sub] at *;omega
    exact hxy (ey.2 _ _ ex.1 ⟨hu',hz⟩ 1 (by decide) (by rw [one_smul,add_sub_cancel]))
  · exact hxy.symm (ex.2 _ _ ey.1 ⟨hu,he⟩ 1 (by decide) (by rw [one_smul,add_sub_cancel]))

def rhoD (D : Finset (Xr r × Xr r)) (h : Xr r) : Weight r →+ ℤ :=
  ∑ d ∈ D.filter (fun d => 0 < PinCheck.dot d.1 h), height d.2

lemma rho_pos (hg : Model G w D) (hr : ∀ d ∈ D, PinCheck.dot d.1 h ≠ 0)
    {x : Xr r} (hx : x ∈ (chosen D h).image Prod.fst) : 0 < rhoD D h x := by
  classical
  obtain ⟨T,ht⟩ := PinLines.torus hg
  have ex := (PinExtreme.primary_iff hg ht h hr _).mp hx
  obtain ⟨b,hb⟩ := (mem_root hg ht).mp ex.1.1
  let P := D.filter fun d => 0 < PinCheck.dot d.1 h
  let R := P.erase (x,b)
  have hp := pair_of_mem hg hb
  have hq : pairing b x = 2 := (pairing_comm b x).trans hp
  let s : Xr r × Xr r → Xr r × Xr r := fun d => (reflWeight x b d.1,reflWeight b x d.2)
  have hs (d) (hd : d ∈ R) : s d ∈ R := by
    obtain ⟨hn,hpos⟩ := Finset.mem_erase.mp hd
    obtain ⟨hd',hz⟩ := Finset.mem_filter.mp hpos
    have he : d.1 ≠ x := by
      intro e
      exact hn (Prod.ext e (PinHeight.unique hg (e ▸ hd' : (x,d.2) ∈ D) hb))
    have hh : 0 < height h (reflWeight x b d.1) :=
      stays_positive hg ht (primary hg ht h hr).1 ex hb
        ⟨(mem_root hg ht).mpr ⟨d.2,hd'⟩,hz⟩ he
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨closed_pairs hg hb hd',hh⟩⟩
    intro e
    have eq : reflWeight x b d.1 = x := congrArg Prod.fst e
    have en := congrArg (reflWeight x b) eq
    rw [reflWeight_sq hp] at en
    have eu : d.1 = -x := en.trans (reflection_self hp)
    have ez : 0 < height h d.1 := hz
    rw [eu,map_neg] at ez
    exact (neg_neg_of_pos ex.1.2).not_ge ez.le
  have inv (d) (_ : d ∈ R) : s (s d) = d := by
    simp only [s,reflWeight_sq hp,reflWeight_sq hq]
  have e : ∑ d ∈ R, pairing x d.2 = -(∑ d ∈ R, pairing x d.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' s s hs hs inv inv ?_
    intro d _
    change _ = -pairing x (reflWeight b x d.2)
    rw [← adjoint,reflWeight,pair_sub_mul,hp]
    ring
  have hm : (x,b) ∈ P := Finset.mem_filter.mpr ⟨hb,ex.1.2⟩
  rw [rhoD,AddMonoidHom.finsetSum_apply]
  change 0 < ∑ d ∈ P, pairing x d.2
  rw [← Finset.sum_erase_add _ _ hm]
  change 0 < (∑ d ∈ R, pairing x d.2) + pairing x b
  omega
end RouteScale
end

noncomputable section
namespace RouteScale
open MvPolynomial Orbit4 PinnedJet
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {a : Xr r}

open PinBundle PinHeight PinLines FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable [IsAlgClosed k] {D : Finset (Xr r × Xr r)} {h : Xr r}

lemma gram_flip (D : Finset (Xr r × Xr r)) (x y : Xr r) : gram D x y = gram D y x := by
  change ∑ d ∈ D, pairing y d.2 * pairing x d.2 = ∑ d ∈ D, pairing x d.2 * pairing y d.2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma gram_strict {x : Xr r} (hx : 0 < rhoD D h x) : 0 < gram D x x := by
  have ha : ∃ d ∈ D, pairing x d.2 ≠ 0 := by
    by_contra! hn
    have he : rhoD D h x = 0 := by
      rw [rhoD,AddMonoidHom.finsetSum_apply]
      exact Finset.sum_eq_zero fun d hd => hn _ (Finset.mem_filter.mp hd).1
    exact hx.ne' he
  obtain ⟨d,hd,he⟩ := ha
  change 0 < ∑ d ∈ D, pairing x d.2 * pairing x d.2
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨d,hd,mul_self_pos.mpr he⟩

lemma simple_inj (hg : Model G w D) (hr : ∀ d ∈ D, PinCheck.dot d.1 h ≠ 0) :
    LinearIndependent ℤ (fun i : ↥((chosen D h).image Prod.fst) => i.val) := by
  classical
  let I := ↥((chosen D h).image Prod.fst)
  have no (f : I → ℤ) (hf : ∑ i, f i • i.val = 0) (j : I) (hj : 0 < f j) : False := by
    let a : I → ℤ := fun i => max (f i) 0
    let b : I → ℤ := fun i => max (-f i) 0
    let x := ∑ i, a i • i.val
    let y := ∑ i, b i • i.val
    have he : x = y := by
      apply sub_eq_zero.mp
      unfold x y
      rw [← Finset.sum_sub_distrib,← hf]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← sub_smul,show a i - b i = f i by unfold a b;omega]
    have hx : 0 < rhoD D h x := by
      unfold x
      rw [map_sum]
      simp only [map_zsmul]
      change 0 < ∑ i, a i * (rhoD D h) i.val
      apply Finset.sum_pos' (fun (i : I) _ => mul_nonneg (le_max_right (f i) _)
        (rho_pos hg hr i.property).le)
      exact ⟨j,Finset.mem_univ _,mul_pos (lt_of_lt_of_le hj (le_max_left _ _)) (rho_pos hg hr j.property)⟩
    have hxy : gram D x y ≤ 0 := by
      unfold y
      rw [map_sum]
      apply Finset.sum_nonpos
      intro i _
      rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
      by_cases hi : f i < 0
      · apply mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
        rw [gram_flip]
        unfold x
        rw [map_sum]
        apply Finset.sum_nonpos
        intro j _
        rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
        by_cases he : i = j
        · subst j
          rw [show a i = 0 by unfold a; omega,zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
          (simp_nonpos hg hr i.property j.property (fun e => he (Subtype.ext e)))
      rw [show b i = 0 by unfold b;omega,zero_mul]
    rw [←he] at hxy
    exact (gram_strict hx).not_ge hxy
  apply Fintype.linearIndependent_iff.mpr
  intro f hf j
  rcases lt_trichotomy 0 (f j) with h1|h1|h1
  · exact (no f hf j h1).elim
  · exact h1.symm
  · exact (no (fun i => - f i) (by simpa only [neg_smul, Finset.sum_neg_distrib,neg_zero] using (congrArg Neg.neg hf)) j (neg_pos.mpr h1)).elim

lemma solve (hg : Model G w D) (hr : ∀ d ∈ D, PinCheck.dot d.1 h ≠ 0)
    (c : Xr r → kˣ) : ∃ t : Fin r → kˣ,
      ∀ a ∈ (chosen D h).image Prod.fst, (∏ i,t i ^ a i) = c a := by
  classical
  let := TcV.divNat k
  let : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  have : Module.Injective ℤ (Additive kˣ) := (Module.Baer.of_divisible _).injective
  let I := ↥((chosen D h).image Prod.fst)
  let f := Finsupp.linearCombination ℤ fun i : I => Additive.ofMul (c i.val)
  let v : I → Xr r := fun i => i.val
  obtain ⟨L,hL⟩ := Module.Injective.out (Finsupp.linearCombination ℤ v) (simple_inj hg hr) f
  refine ⟨fun i => Additive.toMul (L (Pi.single i 1)),fun a ha => ?_⟩
  have e := hL (Finsupp.single (⟨a,ha⟩ : I) 1)
  unfold f at e
  rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,one_smul] at e
  have ea : (∑ i, a i • (Pi.single i 1 : Xr r)) = a := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have he := congrArg Additive.toMul (congrArg L ea)
  simp only [map_sum,map_smul,toMul_sum,toMul_zsmul] at he
  exact he.trans (congrArg Additive.toMul e)
end RouteScale
end
