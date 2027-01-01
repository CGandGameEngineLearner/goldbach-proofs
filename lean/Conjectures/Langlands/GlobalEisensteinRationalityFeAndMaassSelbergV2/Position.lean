import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Orbits
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Free

/- Inlined from the local atk_lang_v2_p1W/Adaptation.lean. -/
/-! A relative-position argument for the two subspaces in a maximal
parabolic double coset. It only needs linear algebra over the ground field. -/
namespace Position
open Module Submodule LinearMap
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

lemma split_intersection (W T : Submodule F V) :
    ∃ X : Submodule F V, Disjoint W X ∧ T = (W ⊓ T) ⊔ X ∧
      finrank F (W ⊓ T : Submodule F V) + finrank F X = finrank F T := by
  obtain ⟨Y,hY⟩ := Submodule.exists_isCompl (W ⊓ T)
  let X := Y ⊓ T
  have dis : Disjoint W X := by
    apply disjoint_iff.mpr
    rw [show W ⊓ X = W ⊓ T ⊓ Y by dsimp [X]; ac_rfl]
    exact hY.disjoint.eq_bot
  have e : (W ⊓ T) ⊔ X = T := by
    unfold X
    rw [← sup_inf_assoc_of_le Y (inf_le_right : W ⊓ T ≤ T),hY.sup_eq_top,top_inf_eq]
  refine ⟨X,dis,e.symm,?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ T) X
  rw [e,(dis.mono_left inf_le_left).eq_bot,finrank_bot,add_zero] at h
  exact h.symm

lemma extend_pair {W X W' X' : Submodule F V} (hx : Disjoint W X) (hx' : Disjoint W' X')
    (a : W ≃ₗ[F] W') (b : X ≃ₗ[F] X') :
    ∃ g : V ≃ₗ[F] V, (∀ x : W, g x = a x) ∧ (∀ x : X, g x = b x) := by
  have inj (U Z : Submodule F V) (h : Disjoint U Z) :
      Function.Injective (U.subtype.coprod Z.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,z⟩ e
    change u.val + z.val = 0 at e
    have hz : u.val ∈ Z := (eq_neg_of_add_eq_zero_left e).symm ▸ Z.neg_mem z.property
    have hu : u.val = 0 := Submodule.disjoint_def.mp h _ u.property hz
    rw [hu,zero_add] at e
    exact Prod.ext (Subtype.ext hu) (Subtype.ext e)
  let u := LinearEquiv.ofInjective _ (inj W X hx)
  let v := LinearEquiv.ofInjective _ (inj W' X' hx')
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    (u.symm.trans ((a.prodCongr b).trans v))
  have h (x : W) (y : X) : g (x.val+y.val) = (a x).val + (b y).val := by
    have e := (hg (u (x,y))).symm
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at e
    exact e
  exact ⟨g,fun x => by simpa using h x 0,fun y => by simpa using h 0 y⟩

lemma align {W X Y S Z : Submodule F V}
    (hX : X ≤ W) (hY : Disjoint W Y) (hS : S ≤ W) (hZ : Disjoint W Z)
    (hs : finrank F X = finrank F S) (hz : finrank F Y = finrank F Z) :
    ∃ g : V ≃ₗ[F] V, W.map g.toLinearMap = W ∧ (X ⊔ Y).map g.toLinearMap = S ⊔ Z := by
  let a : X ≃ₗ[F] S := LinearEquiv.ofFinrankEq _ _ hs
  let b : Y ≃ₗ[F] Z := LinearEquiv.ofFinrankEq _ _ hz
  obtain ⟨c,hc⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Submodule.comapSubtypeEquivOfLe hX).trans (a.trans (Submodule.comapSubtypeEquivOfLe hS).symm))
  obtain ⟨g,gw,gy⟩ := extend_pair hY hZ c b
  have eq {A B : Submodule F V} (e : A ≃ₗ[F] B) (he : ∀ x : A, g x = e x) :
      A.map g.toLinearMap = B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [LinearEquiv.coe_coe,he ⟨y,hy⟩]
      exact (e _).property
    · intro hx
      exact ⟨_,(e.symm ⟨x,hx⟩).property,(he _).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩))⟩
  refine ⟨g,eq c gw,?_⟩
  rw [Submodule.map_sup,eq b gy,eq a]
  intro x
  let y : W := ⟨x.val,hX x.property⟩
  exact (gw y).trans (congrArg Subtype.val (hc ⟨y,x.property⟩).symm)

end
end Position

/- Inlined from the local atk_lang_v2_p1W/Standard.lean. -/
namespace Position
open GlobalSeries AdelicHN Module Matrix
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}

def interval (F : Type) [Field F] (n l r : ℕ) : Space F n :=
  Pi.spanSubset F {i | l ≤ i.val ∧ i.val < l+r}

theorem mem_interval {l : ℕ} {x : Fin n → F} :
    x ∈ interval F n l r ↔ ∀ i, ¬ (l ≤ i.val ∧ i.val < l+r) → x i = 0 :=
  Pi.mem_spanSubset_iff

lemma dim_interval {l : ℕ} (h : l+r ≤ n) : finrank F (interval F n l r) = r := by
  let φ : Fin r → Fin n := fun i => ⟨l+i.val,by omega⟩
  have he : {i : Fin n | l ≤ i.val ∧ i.val < l+r} = Set.range φ := by
    ext i
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨⟨i.val-l,by omega⟩,Fin.ext (Nat.add_sub_of_le h1)⟩
    · rintro ⟨j,rfl⟩
      exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left j.isLt l⟩
  have hi : Function.Injective φ := fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  rw [interval,Pi.dim_spanSubset,he,Set.ncard_range_of_injective hi]
  simp

abbrev start (F : Type) [Field F] (n r : ℕ) := interval F n 0 r
abbrev initial (F : Type) [Field F] (m : ℕ) := start F (m+m) m

lemma start_mem {x : Fin n → F} :
    x ∈ start F n r ↔ ∀ i : Fin n, r ≤ i.val → x i = 0 := by
  simp [start,mem_interval]

lemma single_mem {l : ℕ} (i : Fin n) (hi : l ≤ i.val ∧ i.val < l+r) :
    Pi.single i (1 : F) ∈ interval F n l r := by
  apply mem_interval.mpr
  intro j hj
  exact Pi.single_eq_of_ne (fun e : j = i => hj (by rw [e]; exact hi)) _

lemma template (T : Space F (m+m)) : ∃ j k : ℕ, j ≤ m ∧ k ≤ m ∧ j+k = finrank F T ∧
    ∃ p : (Fin (m+m) → F) ≃ₗ[F] (Fin (m+m) → F),
      (initial F m).map p.toLinearMap = initial F m ∧
      (interval F (m+m) 0 j ⊔ interval F (m+m) m k).map p.toLinearMap = T := by
  let W := initial F m
  obtain ⟨Z,hZ,e,dim⟩ := split_intersection W T
  let j := finrank F (W ⊓ T : Space F (m+m))
  let k := finrank F Z
  have hw : finrank F W = m := dim_interval (by omega)
  have hj : j ≤ m := (Submodule.finrank_mono inf_le_left).trans hw.le
  have hk : k ≤ m := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W Z
    rw [hZ.eq_bot,finrank_bot,hw] at h
    have hh := (W ⊔ Z : Space F (m+m)).finrank_le
    rw [Module.finrank_pi,Fintype.card_fin] at hh
    unfold k
    omega
  have inc : start F (m+m) j ≤ W := fun _ hx =>
    start_mem.mpr fun i hi => start_mem.mp hx i (hj.trans hi)
  have dis : Disjoint W (interval F (m+m) m k) := by
    apply Submodule.disjoint_def.mpr
    intro x h1 h2
    funext i
    by_cases hi : m ≤ i.val
    · exact start_mem.mp h1 _ hi
    · exact mem_interval.mp h2 _ (fun he => hi he.1)
  obtain ⟨p,hp,hq⟩ := align inc dis (inf_le_left : W ⊓ T ≤ W) hZ
    (dim_interval (by omega))
    (dim_interval (by omega))
  exact ⟨j,k,hj,hk,dim,p,hp,hq.trans e.symm⟩

def lin (x : H n F) := (GeneralLinearGroup.toLin x).toLinearEquiv

lemma lin_val (a : H n F) (i j : Fin n) : lin a (Pi.single j 1) i = a.val i j := by
  change (a.val *ᵥ Pi.single j 1) i = a.val i j
  rw [Matrix.mulVec_single_one]
  rfl

structure Frame (a : Big m F) (r j k : ℕ) : Prop where
  hj : j ≤ m
  hk : k ≤ m
  sum : j+k = r
  entry : ∀ i l : Fin (m+m), r ≤ i.val → (l.val < j ∨ m ≤ l.val ∧ l.val < m+k) → a.val i l = 0
  inv : ∀ i l : Fin (m+m), l.val < r → ¬ (i.val < j ∨ m ≤ i.val ∧ i.val < m+k) → a.inv i l = 0

set_option maxHeartbeats 700000 in
theorem adapted (a : Big m F) (hr : r ≤ m+m) :
    ∃ p ∈ Para m F, ∃ j k, Frame (a*p) r j k := by
  let T := (start F (m+m) r).map (lin a).symm.toLinearMap
  have ht : finrank F T = r := by
    unfold T
    rw [LinearEquiv.finrank_map_eq]
    exact dim_interval (by omega)
  obtain ⟨j,k,hj,hk,hjk,e,he,te⟩ := template T
  let p : Big m F := GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hp : lin p = e := by
    unfold lin p
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hm (x) : lin (a*p) x = lin a (e x) := by
    rw [← hp]
    unfold lin
    rw [map_mul]
    rfl
  have hv (x) : lin (a*p) x ∈ start F (m+m) r ↔
      x ∈ interval F (m+m) 0 j ⊔ interval F (m+m) m k := by
    rw [hm]
    have h1 : lin a (e x) ∈ start F (m+m) r ↔ e x ∈ T := by
      constructor
      · exact fun h => ⟨_,h,(lin a).symm_apply_apply _⟩
      · rintro ⟨y,hy,ey⟩
        rw [← ey,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
        exact hy
    rw [h1,← te]
    constructor
    · rintro ⟨y,hy,ey⟩
      exact (e.injective ey) ▸ hy
    · exact fun hx => ⟨_,hx,rfl⟩
  refine ⟨p,?_,j,k,hj,hk,hjk.trans ht,?_,?_⟩
  · apply Subgroup.subset_closure
    intro i l hi hl
    rw [← lin_val,hp]
    apply start_mem.mp _ i hi
    change e (Pi.single l 1) ∈ initial F m
    rw [← he]
    exact ⟨_,single_mem l ⟨by omega,by omega⟩,rfl⟩
  · intro i l hi hl
    rw [← lin_val]
    apply start_mem.mp _ i hi
    apply (hv _).mpr
    rcases hl with hl|hl
    · exact (le_sup_left : interval F (m+m) 0 j ≤ _ ) (single_mem l ⟨by omega,by omega⟩)
    · exact (le_sup_right : interval F (m+m) m k ≤ _ ) (single_mem l hl)
  · intro i l hl hi
    have hh : lin (a*p)⁻¹ (Pi.single l 1) ∈ interval F (m+m) 0 j ⊔ interval F (m+m) m k := by
      apply (hv _).mp
      have ee : lin (a*p)⁻¹ = (lin (a*p)).symm := by
        unfold lin
        rw [map_inv]
        rfl
      rw [ee,LinearEquiv.apply_symm_apply]
      exact single_mem l ⟨by omega,by omega⟩
    obtain ⟨x,hx,y,hy,heq⟩ := Submodule.mem_sup.mp hh
    change ((a*p)⁻¹).val i l = 0
    rw [← lin_val,← heq,Pi.add_apply,start_mem.mp hx i (by omega),
      mem_interval.mp hy i (by omega),add_zero]

end
end Position

/- Inlined from the local atk_lang_v2_p1W/Rectangle.lean. -/
namespace GlobalSeries
open AdelicHN Matrix
open scoped Matrix
noncomputable section

variable {A : Type} [CommRing A] {m r : ℕ} {s : Bool}

def zone (m r : ℕ) (s : Bool) (i j : Fin (m+m)) : Prop :=
  let l := if s then m else 0
  l ≤ i.val ∧ i.val < l+r ∧ l+r ≤ j.val ∧ j.val < l+m

def boxCut (m r : ℕ) (s : Bool) := (if s then m else 0) + r

def Rectangle (r : ℕ) (s : Bool) (X : Mat (m+m) A) :=
  ∀ i j, ¬ zone m r s i j → X i j = 0

lemma Rectangle.block {X : Mat (m+m) A} (h : Rectangle r s X) :
    Block (boxCut m r s) X :=
  fun i j hn => h i j (fun ht => hn ⟨ht.2.1,ht.2.2.1⟩)

lemma Rectangle.neg {X : Mat (m+m) A} (h : Rectangle r s X) :
    Rectangle r s (-X) := fun i j hn => by rw [Matrix.neg_apply,h i j hn,neg_zero]

lemma Rectangle.plus {X Y : Mat (m+m) A} (h : Rectangle r s X) (k : Rectangle r s Y) :
    Rectangle r s (X+Y) := fun i j hn => by rw [Matrix.add_apply,h i j hn,k i j hn,add_zero]

lemma Rectangle.mem {X : Mat (m+m) A} (h : Rectangle r s X) :
    trans h.block ∈ smallRad A m r s := by
  apply Subgroup.subset_closure
  constructor
  · intro i
    change (1 + X) i i = 1
    rw [Matrix.add_apply,one_apply_eq,h i i (by simp only [zone]; omega),add_zero]
  · intro i j hij hn
    change (1 + X) i j = 0
    rw [Matrix.add_apply,one_apply_ne hij,h i j hn,add_zero]

lemma small_form {a : Big m A} (h : a ∈ smallRad A m r s) :
    ∃ X : Mat (m+m) A, ∃ hx : Rectangle r s X, a = trans hx.block := by
  unfold smallRad at h
  dsimp only at h
  induction h using Subgroup.closure_induction with
  | mem a ha =>
    have hx : Rectangle r s (a.val - 1) := by
      intro i j hn
      rw [Matrix.sub_apply]
      by_cases h : i = j
      · subst j
        rw [ha.1,one_apply_eq,sub_self]
      rw [ha.2 _ _ h hn,one_apply_ne h,sub_zero]
    exact ⟨_,hx,Units.ext (show a.val = 1 + (a.val - 1) by abel)⟩
  | one =>
    have h0 : Rectangle r s (0 : Mat (m+m) A) := fun _ _ _ => rfl
    exact ⟨_,h0,Units.ext (show (1 : Mat (m+m) A) = 1 + 0 by rw [add_zero])⟩
  | mul a b _ _ ha hb =>
    obtain ⟨X,hx,rfl⟩ := ha
    obtain ⟨Y,hy,rfl⟩ := hb
    exact ⟨_,hx.plus hy,trans_add hx.block hy.block⟩
  | inv a _ ha =>
    obtain ⟨X,hx,rfl⟩ := ha
    exact ⟨_,hx.neg,Units.ext rfl⟩

end
end GlobalSeries

/- Inlined from the local atk_lang_v2_p1W/SmallFinite.lean. -/
namespace ConstantTerm
open AdelicHN Matrix GlobalSeries Unfold
open scoped Matrix
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {m r : ℕ} {s : Bool}

/- The scalar finite coding argument from p10_r104, Averages. -/
theorem colour_mod {O : Subring A} {φ : F →+* A} {t : Aˣ}
    (hc : finiteCoding O) (ha : additiveApprox O φ t) (d : Aˣ) :
    ∃ (T : Type) (_ : Finite T) (c : A → T),
      ∀ x y, c x = c y → ∃ a : F, ∃ z ∈ O, x-y = φ a + d.val * z := by
  obtain ⟨N,_,h⟩ := ha d
  let u := t ^ (N+1)
  choose a z hz eq using h (N+1) (by omega)
  obtain ⟨T,hT,c,he⟩ := hc u.inv
  refine ⟨T,hT,fun x => c (z x),fun x y hxy =>
    ⟨a x - a y,_,he _ _ (hz x) (hz y) hxy,?_⟩⟩
  have aux (x : A) : x - φ (a x) = d.val * (u.inv * z x) := by
    rw [mul_left_comm,← show (x - φ (a x)) * u.val = d.val * z x from eq x,
      mul_left_comm,u.inv_val,mul_one]
  rw [map_sub,← sub_eq_iff_eq_add',← sub_sub_sub_comm,mul_sub,mul_sub,aux,aux]


lemma rect_diff {O : Subring A} {φ : F →+* A} {d : Aˣ}
    {K : Subgroup (Big m A)} {g : Big m A} (hd : absorbs O K g d)
    {X : Mat (m+m) A} (hx : Rectangle r s X)
    (he : ∀ i j, ∃ a : F, ∃ z ∈ O, X i j = φ a + d.val * z) :
    ∃ a b : smallRad A m r s, a.val ∈ rationals φ (m+m) ∧
      b.val ∈ K.map (MulAut.conj g).toMonoidHom ∧ trans hx.block = a.val * b.val := by
  have hh (i j : Fin (m+m)) : ∃ a : F, ∃ z ∈ O,
      (¬ zone m r s i j → a = 0 ∧ z = 0) ∧ X i j = φ a + d.val * z := by
    by_cases h : zone m r s i j
    · obtain ⟨a,z,hz,e⟩ := he i j
      exact ⟨a,z,hz,fun hn => (hn h).elim,e⟩
    exact ⟨0,0,O.zero_mem,fun _ => ⟨rfl,rfl⟩,by simp [hx i j h]⟩
  choose a z hz h0 h using hh
  let Y := Matrix.of a
  let Z := Matrix.of z
  have hy : Rectangle r s Y := fun i j hn => (h0 i j hn).1
  have hZ : Rectangle r s Z := fun i j hn => (h0 i j hn).2
  have hs : Rectangle r s (Y.map φ) := fun i j hn => by simp [hy _ _ hn]
  have ht : Rectangle r s (d.val • Z) := fun i j hn => by simp [hZ _ _ hn]
  have hta : GeneralLinearGroup.map φ (trans hy.block) = trans hs.block := by
    apply Units.ext
    change (1+Y).map φ = 1 + Y.map φ
    ext i j
    simp [Matrix.one_apply,apply_ite φ]
  refine ⟨⟨_,hs.mem⟩,⟨_,ht.mem⟩,⟨_,hta⟩,?_,?_⟩
  · have e := hd _ Z hZ.block hz 1 (Subgroup.one_mem _)
    rw [mul_one] at e
    refine ⟨_,e,?_⟩
    change g * (g⁻¹ * trans ht.block * g) * g⁻¹ = trans ht.block
    group
  · change trans hx.block = trans hs.block * trans ht.block
    rw [trans_add]
    apply Units.ext
    change 1 + X = 1 + (Y.map φ + d.val • Z)
    exact congrArg (1 + ·) (Matrix.ext fun i j => h i j)

set_option maxHeartbeats 650000 in
theorem finite_small {O : Subring A} {φ : F →+* A} {t : Aˣ}
    (hc : finiteCoding O) (ha : additiveApprox O φ t)
    (hd : denominatorProperty O) (hu : unitProperty O)
    (K : Subgroup (Big m A)) (hK : (K.subgroupOf (compactGroup O (m+m))).FiniteIndex)
    (r : ℕ) (s : Bool) (g : Big m A) :
    Finite (J (rationals φ (m+m)) K (smallRad A m r s) g) := by
  classical
  obtain ⟨d,hd⟩ := absorbs_level O hd hu K hK g
  obtain ⟨T,hT,c,he⟩ := colour_mod hc ha d
  let N := smallRad A m r s
  let B := level (rationals φ (m+m)) K N g
  let Q := N ⧸ B
  choose X hx ex using fun x : Q => small_form x.out.property
  apply Finite.of_injective (fun x : Q => fun i j => c (X x i j))
  intro x y hxy
  have hb := (hx x).neg.plus (hx y)
  have e : (x.out⁻¹ * y.out).val = trans hb.block := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,ex,ex]
    rw [show (trans (hx x).block)⁻¹ = trans (hx x).neg.block from Units.ext rfl,trans_add]
  obtain ⟨a,b,ha,hb',eq⟩ := rect_diff (φ := φ) hd hb (fun i j => by
    rw [Matrix.add_apply,Matrix.neg_apply,neg_add_eq_sub]
    exact he _ _ (congrFun (congrFun hxy i) j).symm)
  have h1 : a ∈ B := (le_sup_left : (rationals φ (m+m)).comap N.subtype ≤ B) ha
  have h2 : b ∈ B :=
    (le_sup_right : (K.map (MulAut.conj g).toMonoidHom).comap N.subtype ≤ B) hb'
  have h : x.out⁻¹ * y.out ∈ B := by
    rw [show x.out⁻¹ * y.out = a*b from Subtype.ext (e.trans eq)]
    exact B.mul_mem h1 h2
  exact (QuotientGroup.out_eq' x).symm.trans
    ((QuotientGroup.eq.mpr h).trans (QuotientGroup.out_eq' y))

end
end ConstantTerm

/- Inlined from the local atk_lang_v2_p1W/Positions.lean. -/
namespace Position
open AdelicHN GlobalSeries ConstantTerm Matrix
open scoped Matrix Classical
noncomputable section
variable {F A : Type} [Field F] [CommRing A] {m r j k : ℕ} {φ : F →+* A}

lemma Frame.meets {a : Big m F} (h : Frame a r j k) (s : Bool) (φ : F →+* A) :
    Meets (radical A (m+m) r) (smallRad A m (if s then k else j) s)
      (GeneralLinearGroup.map φ a) := by
  intro u hu
  obtain ⟨X,hx,rfl⟩ := small_form hu
  let d := GeneralLinearGroup.map φ a
  have hb : Block r (d.val * X * d.inv) := by
    intro i l hn
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro y _
    rw [Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hz : zone m (if s then k else j) s x y
    · have hj := h.hj
      have hk := h.hk
      rcases le_or_gt r i.val with hi|hi
      · have he : d.val i x = 0 := by
          change φ (a.val i x) = 0
          rw [h.entry _ _ hi (by cases s <;> simp only [zone,Bool.false_eq_true,ite_false,ite_true] at hz <;> omega),map_zero]
        rw [he,zero_mul,zero_mul]
      · have he : d.inv y l = 0 := by
          change φ (a.inv y l) = 0
          rw [h.inv _ _ (by omega) (by cases s <;> simp only [zone,Bool.false_eq_true,ite_false,ite_true] at hz <;> omega),map_zero]
        rw [he,mul_zero]
    rw [hx _ _ hz,mul_zero,zero_mul]
  rw [radical_eq]
  refine ⟨_,hb,Units.ext ?_⟩
  change d.val * (1 + X) * d.inv = 1 + d.val * X * d.inv
  rw [mul_add,mul_one,add_mul,d.val_inv]

lemma map_para {p : Big m F} (h : p ∈ Para m F) (φ : F →+* A) :
    GeneralLinearGroup.map φ p ∈ Para m A := by
  apply para_test.mpr
  intro i j hij
  change φ (p.val i j) = 0
  rw [para_test.mp h hij,map_zero]

theorem representative {r : ℕ} (hr : r ≤ m+m)
    (c : Class (rationals φ (m+m)) (Para m A) (radical A (m+m) r)) :
    ∃ (a : Big m F) (j k : ℕ), Frame a r j k ∧
      tag (rationals φ (m+m)) (Para m A) (radical A (m+m) r)
        (QuotientGroup.mk ⟨GeneralLinearGroup.map φ a,a,rfl⟩) = c := by
  let Γ := rationals φ (m+m)
  let i := c.out
  obtain ⟨a,ha⟩ := i.out.property
  obtain ⟨p,hp,j,k,h⟩ := adapted a hr
  refine ⟨a*p,j,k,h,?_⟩
  let b : Γ := ⟨GeneralLinearGroup.map φ (a*p),a*p,rfl⟩
  have e : QuotientGroup.mk b = i := by
    refine Eq.trans ?_ (QuotientGroup.out_eq' i)
    symm
    apply QuotientGroup.eq.mpr
    change i.out.val⁻¹ * GeneralLinearGroup.map φ (a*p) ∈ Para m A ⊓ Γ
    rw [map_mul,ha,inv_mul_cancel_left]
    exact ⟨map_para hp _,p,rfl⟩
  change tag Γ _ _ (QuotientGroup.mk b) = _
  rw [e]
  exact Quotient.out_eq c

end
end Position

/- Inlined from the local atk_lang_v2_p1W/OffMiddle.lean. -/
namespace ConstantTerm
open AdelicHN GlobalSeries Unfold Position
open scoped Classical
noncomputable section

variable {A F : Type} [CommRing A] [Field F] {φ : F →+* A} {m r : ℕ}
  {K : Subgroup (Big m A)} {f : Big m A → ℂ}

structure Seed (φ : F →+* A) (K : Subgroup (Big m A)) (f : Big m A → ℂ) : Prop where
  left : ∀ p ∈ Para m A ⊓ rationals φ (m+m), ∀ x, f (p*x) = f x
  right : ∀ k ∈ K, ∀ x, f (x*k) = f x
  inv : ∀ u ∈ radical A (m+m) m, ∀ x, f (u*x) = f x
  small : ∀ r s, 1 ≤ r → r < m → cuspidal (rationals φ (m+m)) K (smallRad A m r s) f
  summable : ∀ x, Summable (atRep (rationals φ (m+m)) (Para m A) f x)

def FiniteSmall (φ : F →+* A) (K : Subgroup (Big m A)) :=
  ∀ r s, 1 ≤ r → r < m → ∀ g, Finite (J (rationals φ (m+m)) K (smallRad A m r s) g)

lemma cusp_sum {Γ N : Subgroup (Big m A)} (h : cuspidal Γ K N f) (g : Big m A)
    [Finite (J Γ K N g)] : avgSum Γ N K f g = 0 := by
  let := Fintype.ofFinite (J Γ K N g)
  rw [avgSum,tsum_fintype]
  exact h g (Finset.univ (α := J Γ K N g)) (fun _ => Finset.mem_univ (α := J Γ K N g) _)

lemma seed_vanish (hf : Seed φ K f) (hfin : FiniteSmall φ K)
    {c : Class (rationals φ (m+m)) (Para m A) (radical A (m+m) r)}
    {a : Big m F} {j k : ℕ} (ha : Frame a r j k)
    (he : tag (rationals φ (m+m)) (Para m A) (radical A (m+m) r)
      (QuotientGroup.mk ⟨Matrix.GeneralLinearGroup.map φ a,a,rfl⟩) = c)
    (s : Bool) (hs : 1 ≤ (if s then k else j)) (ht : (if s then k else j) < m)
    (g : Big m A) [Finite (J (rationals φ (m+m)) K (radical A (m+m) r) g)] :
    avgSum (rationals φ (m+m)) (radical A (m+m) r) K
      (part (rationals φ (m+m)) (Para m A) (radical A (m+m) r) f c) g = 0 := by
  let fin := hfin _ s hs ht
  exact vanish radicals_commute hf.left hf.right hf.summable he (ha.meets s φ)
    (fun x => cusp_sum (hf.small _ _ hs ht) x) g

theorem off_middle (hf : Seed φ K f) (hfin : FiniteSmall φ K)
    (hr : 1 ≤ r) (hr' : r < m+m) (hne : r ≠ m) :
    cuspidal (rationals φ (m+m)) K (radical A (m+m) r)
      (eisen (rationals φ (m+m)) (Para m A) f) := by
  intro g L S hS
  let Γ := rationals φ (m+m)
  let N := radical A (m+m) r
  let : Fintype (J Γ K N g) := ⟨S,hS⟩
  have hz (c : Class Γ (Para m A) N) : avgSum Γ N K (part Γ (Para m A) N f c) g = 0 := by
    obtain ⟨a,j,k,h,e⟩ := representative hr'.le c
    have := h.sum
    have := h.hj
    have := h.hk
    by_cases hj : 1 ≤ j ∧ j < m
    · exact seed_vanish hf hfin h e false hj.1 hj.2 g
    · exact seed_vanish hf hfin h e true (show 1 ≤ k by omega) (show k < m by omega) g
  have he := (separate (N := N) (K := K) hf.summable g).unique
    (hasSum_zero.congr_fun fun c => hz c)
  rw [avgSum,tsum_fintype] at he
  exact he

end
end ConstantTerm
