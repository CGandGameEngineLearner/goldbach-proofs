import Mathlib
import Conjectures.LanglandsBridges.V4OnePlaceSiegelCover
import Conjectures.LanglandsBridges.V4UnramifiedCartanIwasawa

/-!
A section supported on P J. Block projection and the local Satake transform
give a Laurent polynomial for each spherical correspondence. The projection
has the prescribed descent and integrality properties.
-/

section
/- Block projection at a place.  We use the cocharacter limit and
specialization lemmas from V4UnramifiedCartanIwasawa and the parabolic
inclusion criterion from V4OnePlaceSiegelCover. -/
namespace EisSat
noncomputable section
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeData
variable {n r : ℕ} {E : Type} [Field E] {u : Fin n → ℤ}
    {H H₀ : Subgroup (M E n)ˣ} {K : Subgroup H} {K₀ : Subgroup H₀}

def par (H : Subgroup (M E n)ˣ) (u : Fin n → ℤ) : Subgroup H where
  carrier := {x | High u 0 x.val.val}
  one_mem' := RPar.highOne _
  mul_mem' {x y} hx hy := High.mul hx hy
  inv_mem' {x} hx := by
    change High u 0 (x.val⁻¹).val
    rw [Matrix.coe_units_inv]
    exact High.inv hx x.val.isUnit

def slice (u : Fin n → ℤ) (x : M E n) : M E n :=
  Matrix.of fun i j => if u i = u j then x i j else 0

lemma slice_one (u : Fin n → ℤ) : slice u (1 : M E n) = 1 := by
  ext i j
  rw [slice,Matrix.of_apply]
  split
  · rfl
  · next h => exact (Matrix.one_apply_ne (fun e => h (congrArg u e))).symm

lemma slice_mul {x y : M E n} (hx : High u 0 x) (hy : High u 0 y) :
    slice u (x*y) = slice u x * slice u y := by
  ext i j
  rw [slice,Matrix.of_apply,Matrix.mul_apply,Matrix.mul_apply]
  by_cases he : u i = u j
  · rw [ite_eq_left he]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases he' : u i = u k
    · simp [slice,he',←he]
    rcases lt_or_gt_of_ne he' with h|h
    · simp [slice,hx i k (sub_neg.mpr h)]
    simp [slice,hy k j (by omega)]
  rw [ite_eq_right he]
  symm
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : u i = u k
  · simp [slice,show u k ≠ u j from fun e => he (h.trans e)]
  simp [slice,h]

lemma high_inv {x : (M E n)ˣ} (hx : High u 0 x.val) : High u 0 x.inv := by
  change High u 0 (x⁻¹).val
  rw [Matrix.coe_units_inv]
  exact hx.inv x.isUnit

def cutUnit (u : Fin n → ℤ) (x : (M E n)ˣ) (hx : High u 0 x.val) : (M E n)ˣ where
  val := slice u x.val
  inv := slice u x.inv
  val_inv := by rw [←slice_mul hx (high_inv hx),x.val_inv,slice_one]
  inv_val := by rw [←slice_mul (high_inv hx) hx,x.inv_val,slice_one]

structure Cut (H H₀ : Subgroup (M E n)ˣ) (u : Fin n → ℤ) : Prop where
  mem_iff : ∀ x, x ∈ H₀ ↔ x ∈ H ∧ block u x.val
  closed : ∀ x : par H u, cutUnit u x.val.val x.property ∈ H₀

lemma Cut.le (hc : Cut H H₀ u) : H₀ ≤ H := fun x hx => ((hc.mem_iff x).mp hx).1

def proj (hc : Cut H H₀ u) : par H u →* H₀ where
  toFun x := ⟨_,hc.closed x⟩
  map_one' := Subtype.ext (Units.ext (slice_one _))
  map_mul' x y := Subtype.ext (Units.ext (slice_mul x.property y.property))

def inc (hc : Cut H H₀ u) : H₀ →* par H u where
  toFun x := ⟨⟨x.val,hc.le x.property⟩,RPar.blk_high ((hc.mem_iff _).mp x.property).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma proj_apply (hc : Cut H H₀ u) (x : par H u) (i j : Fin n) :
    (proj hc x).val.val i j = if u i = u j then x.val.val.val i j else 0 := rfl

lemma proj_inv_apply (hc : Cut H H₀ u) (x : par H u) (i j : Fin n) :
    (proj hc x).val.inv i j = if u i = u j then x.val.val.inv i j else 0 := rfl

lemma proj_inc (hc : Cut H H₀ u) (x : H₀) : proj hc (inc hc x) = x := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  rw [proj_apply]
  split
  · rfl
  · exact (((hc.mem_iff _).mp x.property).2 i j ‹_›).symm

def Integral (K : Subgroup H) (O : ValuationSubring E) : Prop :=
  ∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ O ∧ x.val.inv i j ∈ O

lemma proj_mem (hc : Cut H H₀ u) {O : ValuationSubring E}
    (hk : Integral K O) (hk₀ : Integral K₀ O) (x : par H u) (h : x.val ∈ K) :
    proj hc x ∈ K₀ := by
  apply (hk₀ _).mpr
  intro i j
  rw [proj_apply,proj_inv_apply]
  split
  · exact (hk _).mp h i j
  · exact ⟨O.zero_mem,O.zero_mem⟩

lemma inc_mem (hc : Cut H H₀ u) {O : ValuationSubring E}
    (hk : Integral K O) (hk₀ : Integral K₀ O) (x : H₀) (h : x ∈ K₀) :
    (inc hc x).val ∈ K := (hk _).mpr ((hk₀ _).mp h)

lemma continuous_slice [TopologicalSpace E] (u : Fin n → ℤ) :
    Continuous (slice u : M E n → M E n) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous fun x : M E n => if u i = u j then x i j else 0
  split
  · exact (continuous_apply _).comp (continuous_apply _)
  exact continuous_const

lemma continuous_proj [TopologicalSpace E] [IsTopologicalRing E] (hc : Cut H H₀ u) :
    Continuous (proj hc) := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  exact ⟨(continuous_slice u).comp
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)),
    (continuous_slice u).comp
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val).inv)⟩

end
end EisSat
end

section
namespace EisSat
noncomputable section
open ResearchSupport.Defs.Ramanujan
variable {F : Type} [Field F] {n : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {L : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}

def fullPar (K : ∀ v, Subgroup ↥(L v)) (e : Fin n → ℤ) : Subgroup (USieg.Ad K) where
  carrier := {x | ∀ v, x v ∈ par (L v) e}
  one_mem' _v := (par _ e).one_mem
  mul_mem' ha hb v := (par _ e).mul_mem (ha v) (hb v)
  inv_mem' ha v := (par _ e).inv_mem (ha v)

lemma mem_fullPar {K : ∀ v, Subgroup ↥(L v)} {e : Fin n → ℤ} {x : USieg.Ad K} :
    x ∈ fullPar K e ↔ ∀ v, x v ∈ par (L v) e := Iff.rfl
end
end EisSat
end

section
namespace EisSat
noncomputable section
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan
open ResearchSupport.Defs.Ramanujan
variable {n r : ℕ} {F E B : Type} [Field F] [Field E] [Field B]
    {S : Set (MvPolynomial (Bi n) ℤ)} {u : Fin n → ℤ}
    {w : Fin n → Lattice r} {h c : Lattice r} {D : Finset (Lattice r × Lattice r)}
    {H H₀ : Subgroup (M E n)ˣ} {K : Subgroup H} {K₀ : Subgroup H₀}

lemma slice_ray {x : M E n} (hx : High u 0 x) : slice u x = WC.ray u x 0 := by
  ext i j
  by_cases he : u i = u j
  · simp [slice,WC.ray,he]
  exact (ite_eq_right he).trans (RPar.blk_ray hx i j he).symm

lemma slice_desc {σ : TMA.G F →* Equiv.Perm (Fin n)}
    (hf : ∀ g i, u (σ g i) = u i) {x : M (TMA.B F) n} (hx : RadA.desc σ x) :
    RadA.desc σ (slice u x) := by
  constructor
  · intro i j
    rw [slice,Matrix.of_apply]
    split
    · exact hx.1 i j
    exact mem_separableClosure_iff.mp (zero_mem _)
  intro g i j
  by_cases he : u i = u j <;> simp [slice,hf,hx.2,he]

lemma slice_local {σ : TMA.G F →* Equiv.Perm (Fin n)}
    (hf : ∀ g i, u (σ g i) = u i) {V : ValuationSubring (TMA.B F)}
    {x : M (TMA.E V) n}
    (hx : x ∈ closure {a | ∃ y, RadA.desc σ y ∧ ∀ i j, a i j = TMA.coeV V (y i j)}) :
    slice u x ∈ closure {a | ∃ y, RadA.desc σ y ∧ ∀ i j, a i j = TMA.coeV V (y i j)} := by
  refine Set.MapsTo.closure ?_ (continuous_slice u) hx
  rintro a ⟨y,hy,he⟩
  refine ⟨slice u y,slice_desc hf hy,fun i j => ?_⟩
  by_cases hij : u i = u j <;> simp [slice,hij,he]

section Transfer
variable [IsAlgClosed B] {G : Subgroup (M B n)ˣ}

lemma cut_good (hg : ∀ g, g ∈ G ↔ ICv.good S g) (hm : model G w D)
    (c : Lattice r) (ι : B →+* E) {x : (M E n)ˣ} (hx : ICv.good S x)
    (hh : High (grade w c) 0 x.val) :
    ICv.good S (cutUnit (grade w c) x hh) := by
  let := ι.toAlgebra
  let y := cutUnit (grade w c) x hh
  apply good_of_specializations (B := B) S y (Set.range (ICv.coord x) ∪ Set.range (ICv.coord y))
    ((Set.finite_range _).union (Set.finite_range _))
  intro A hA
  obtain ⟨a,ha⟩ := ICv.lift A x (fun i => hA (Or.inl (Set.mem_range_self i)))
  obtain ⟨b,hb⟩ := ICv.lift A y (fun i => hA (Or.inr (Set.mem_range_self i)))
  let η := A.val.toRingHom
  have hinj : Function.Injective η := fun _ _ he => Subtype.ext he
  have ha' : ICv.good S a := (reflect_good η hinj a).mp (ha.symm ▸ hx)
  have ea (i j : Fin n) : η (a.val i j) = x.val i j :=
    congrArg (fun v : (M E n)ˣ => v.val i j) ha
  have eb (i j : Fin n) : η (b.val i j) =
      (if grade w c i = grade w c j then x.val i j else 0) :=
    congrArg (fun v : (M E n)ˣ => v.val i j) hb
  refine ⟨b,hb,fun φ => ?_⟩
  have hφ := (hg _).mpr (ICv.go φ ha')
  have hhi : High (grade w c) 0 (ICv.mp φ a).val := by
    intro i j he
    change φ (a.val i j) = 0
    rw [show a.val i j = 0 by apply hinj; rw [ea,hh i j he,map_zero],map_zero]
  have hc := WC.ray_limit (group G) hm.isClosed (hm.grade_co c) (mats_mem hφ) hhi
  rw [← slice_ray hhi] at hc
  obtain ⟨z,hz,he⟩ := hc
  have e : ICv.mp φ b = z := by
    apply Units.ext
    rw [he]
    ext i j
    change φ (b.val i j) = if grade w c i = grade w c j then φ (a.val i j) else 0
    split
    · next h => rw [show b.val i j = a.val i j by apply hinj; rw [ea,eb,ite_eq_left h]]
    · next h => rw [show b.val i j = 0 by apply hinj; rw [eb,ite_eq_right h,map_zero],map_zero]
  rw [e]
  exact (hg _).mp hz

lemma ambient_high (hm : model G w D) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (hd : Dominant D h c) {y : (M B n)ˣ} (hy : y ∈ G)
    (hh : High (grade w h) 0 y.val) : High (grade w c) 0 y.val := by
  refine RPar.transferHigh (group G) hm.irreducible hm.isClosed (hm.grade_co h)
    (hm.grade_co c) ?_ (mats_mem hy) hh
  intro z hz i j hn hij
  obtain ⟨d,hd'⟩ := hm.root_of_entry hz (ne_of_apply_ne _ hij.ne) hn
  have hc : pairing (w i - w j) c < 0 := (pairing_sub _ _ _).trans_lt (sub_neg.mpr hij)
  have hl : pairing (w i - w j) h < 0 :=
    lt_of_le_of_ne (not_lt.mp (fun ht => hc.not_ge (hd _ hd' ht))) (hr _ hd')
  rw [pairing_sub] at hl
  exact sub_neg.mp hl

lemma high_sub {x : M E n} : High u 0 (x-1) ↔ High u 0 x := by
  constructor <;> intro hh i j hij
  · simpa only [Matrix.sub_apply,RPar.highOne u i j hij,sub_zero] using hh i j hij
  rw [Matrix.sub_apply,hh i j hij,RPar.highOne u i j hij,sub_zero]

lemma upper_mem (hg : ∀ g, g ∈ G ↔ ICv.good S g) (hm : model G w D)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hd : Dominant D h c) (ι : B →+* E)
    {t : E} {x : H} {e : Lattice r} (hx : ICv.good S x.val)
    (hu : SatakeSection.Upper t w h x e) : x ∈ par H (grade w c) := by
  have hh : High (grade w h) 0 x.val.val := by
    intro i j hij
    have hl := sub_neg.mp hij
    rw [hu i j hl.le,ite_eq_right (ne_of_apply_ne _ hl.ne)]
  intro i j hij
  have he := high_relation_transfer S hg ι hx (high_sub.mpr hh) i j i j 0
    (fun y hy hy' => by rw [mul_zero]; exact ambient_high hm hr hd hy (high_sub.mp hy') i j hij)
  simpa only [map_zero,mul_zero] using he

end Transfer

lemma proj_upper (hc : Cut H H₀ u) {t : E} {x : par H u} {e : Lattice r}
    (hu : SatakeSection.Upper t w h x.val e) :
    SatakeSection.Upper t w h (proj hc x) e := by
  intro i j he
  rw [proj_apply]
  split
  · exact hu i j he
  · next h => rw [ite_eq_right (fun hij => h (congrArg u hij))]

theorem makeCut {G : Subgroup (M (TMA.B F) n)ˣ}
    {σ : TMA.G F →* Equiv.Perm (Fin n)}
    {V : ValuationSubring (TMA.B F)} {H H₀ : Subgroup (M (TMA.E V) n)ˣ}
    (hg : ∀ g, g ∈ G ↔ ICv.good S g) (hm : model G w D)
    (hf : ∀ g i, grade w c (σ g i) = grade w c i)
    (hl : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ closure
      {a | ∃ y, RadA.desc σ y ∧ ∀ i j, a i j = TMA.coeV V (y i j)})
    (hl₀ : ∀ x, x ∈ H₀ ↔ (ICv.good S x ∧ x.val ∈ closure
      {a | ∃ y, RadA.desc σ y ∧ ∀ i j, a i j = TMA.coeV V (y i j)}) ∧ block (grade w c) x.val) :
    Cut H H₀ (grade w c) := by
  refine ⟨fun x => by rw [hl₀,hl],fun x => ?_⟩
  obtain ⟨he,hx⟩ := (hl _).mp x.val.property
  refine (hl₀ _).mpr ⟨⟨cut_good hg hm c (TMA.coeV V) he x.property,slice_local hf hx⟩,?_⟩
  intro i j hij
  change (if grade w c i = grade w c j then x.val.val.val i j else 0) = 0
  exact ite_eq_right hij

end
end EisSat
end

section
namespace EisSat
noncomputable section
open ResearchSupport.Defs.Ramanujan USieg Filter
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H H₀ : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)} {K₀ : ∀ v, Subgroup ↥(H₀ v)}
    {u : Fin n → ℤ}

def atPar (v : Place F) : fullPar K u →* par (H v) u where
  toFun x := ⟨x.val v,x.property v⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def singlePar (K : ∀ v, Subgroup ↥(H v)) (v : Place F) :
    par (H v) u →* fullPar K u where
  toFun x := ⟨RestrictedProduct.mulSingle K v x.val,by
    intro w
    by_cases h : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same]
      exact x.property
    rw [RestrictedProduct.mulSingle_eq_of_ne K _ h]
    exact (par _ _).one_mem⟩
  map_one' := Subtype.ext (RestrictedProduct.mulSingle_one K v)
  map_mul' _ _ := Subtype.ext (RestrictedProduct.mulSingle_mul K v _ _)

lemma singlePar_val (v : Place F) (x : par (H v) u) :
    (singlePar K v x).val = RestrictedProduct.mulSingle K v x.val := rfl

lemma atPar_same (v : Place F) (x : par (H v) u) :
    atPar v (singlePar K v x) = x := by
  apply Subtype.ext
  change RestrictedProduct.mulSingle K v x.val v = x.val
  rw [RestrictedProduct.mulSingle_eq_same]

lemma atPar_ne {w v : Place F} (h : w ≠ v) (x : par (H v) u) :
    atPar w (singlePar K v x) = 1 := by
  apply Subtype.ext
  change RestrictedProduct.mulSingle K v x.val w = 1
  rw [RestrictedProduct.mulSingle_eq_of_ne K _ h]

variable (hc : ∀ v, Cut (H v) (H₀ v) u)
    (hk : ∀ v, Integral (K v) (TMA.O (V v)))
    (hk₀ : ∀ v, Integral (K₀ v) (TMA.O (V v)))

def fullProj : fullPar K u →* Ad K₀ where
  toFun x := ⟨fun v => proj (hc v) (atPar v x),
    x.val.property.mono (fun v h => proj_mem (hc v) (hk v) (hk₀ v) (atPar v x) h)⟩
  map_one' := RestrictedProduct.ext _ _ (fun v => map_one (proj (hc v)))
  map_mul' x y := RestrictedProduct.ext _ _ (fun v => map_mul (proj (hc v)) (atPar v x) (atPar v y))

def fullInc : Ad K₀ →* fullPar K u where
  toFun x := ⟨⟨fun v => (inc (hc v) (x v)).val,
    x.property.mono (fun v h => inc_mem (hc v) (hk v) (hk₀ v) (x v) h)⟩,
    fun v => (inc (hc v) (x v)).property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma fullProj_apply (x : fullPar K u) (v : Place F) :
    fullProj hc hk hk₀ x v = proj (hc v) (atPar v x) := rfl

lemma fullInc_apply (x : Ad K₀) (v : Place F) :
    (fullInc hc hk hk₀ x).val v = (inc (hc v) (x v)).val := rfl

lemma fullProj_inc (x : Ad K₀) : fullProj hc hk hk₀ (fullInc hc hk hk₀ x) = x :=
  RestrictedProduct.ext _ _ (fun v => proj_inc (hc v) (x v))

lemma fullProj_single (v : Place F) (x : par (H v) u) :
    fullProj hc hk hk₀ (singlePar K v x) =
    RestrictedProduct.mulSingle K₀ v (proj (hc v) x) := by
  refine RestrictedProduct.ext _ _ fun w => ?_
  rw [fullProj_apply]
  by_cases h : w = v
  · subst w
    rw [atPar_same,RestrictedProduct.mulSingle_eq_same]
  rw [atPar_ne h,map_one,RestrictedProduct.mulSingle_eq_of_ne K₀ _ h]

lemma fullInc_single (v : Place F) (x : H₀ v) :
    fullInc hc hk hk₀ (RestrictedProduct.mulSingle K₀ v x) =
    singlePar K v (inc (hc v) x) := by
  apply Subtype.ext
  refine RestrictedProduct.ext _ _ fun w => ?_
  rw [fullInc_apply,singlePar_val]
  by_cases h : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same,RestrictedProduct.mulSingle_eq_same]
  rw [RestrictedProduct.mulSingle_eq_of_ne K₀ _ h,RestrictedProduct.mulSingle_eq_of_ne K _ h,map_one]
  rfl

def rationalAd (σ : TMA.G F →* Equiv.Perm (Fin n)) (x : Ad K) : Prop :=
  ∃ y, RadA.desc σ y ∧ ∀ v i j, (x v).val.val i j = TMA.coeV (V v) (y i j)

lemma fullProj_rat {σ : TMA.G F →* Equiv.Perm (Fin n)}
    (hf : ∀ g i, u (σ g i) = u i) (x : fullPar K u) (hx : rationalAd σ x.val) :
    rationalAd σ (fullProj hc hk hk₀ x) := by
  obtain ⟨y,hy,he⟩ := hx
  refine ⟨slice u y,slice_desc hf hy,fun v i j => ?_⟩
  rw [fullProj_apply,proj_apply]
  change (if u i = u j then (x.val v).val.val i j else 0) = _
  by_cases hij : u i = u j <;> simp [slice,he,hij]

lemma fullInc_rat {σ : TMA.G F →* Equiv.Perm (Fin n)}
    (x : Ad K₀) : rationalAd σ (fullInc hc hk hk₀ x).val ↔ rationalAd σ x := Iff.rfl

lemma fullProj_good {U : Set (Place F)} (x : fullPar K u)
    (hu : ∀ v∈U, x.val v ∈ K v) (ho : ∀ v∉U, x.val v = 1) :
    (∀ v∈U, fullProj hc hk hk₀ x v ∈ K₀ v) ∧ (∀ v∉U, fullProj hc hk hk₀ x v = 1) := by
  refine ⟨fun v hv => proj_mem (hc v) (hk v) (hk₀ v) (atPar v x) (hu v hv),fun v hv => ?_⟩
  rw [fullProj_apply,show atPar v x = 1 from Subtype.ext (ho v hv),map_one]

lemma fullInc_good {U : Set (Place F)} (x : Ad K₀)
    (hu : ∀ v∈U, x v ∈ K₀ v) (ho : ∀ v∉U, x v = 1) :
    (∀ v∈U, (fullInc hc hk hk₀ x).val v ∈ K v) ∧
      (∀ v∉U, (fullInc hc hk hk₀ x).val v = 1) := by
  refine ⟨fun v hv => inc_mem (hc v) (hk v) (hk₀ v) (x v) (hu v hv),fun v hv => ?_⟩
  rw [fullInc_apply,ho v hv,map_one]
  rfl

end
end EisSat
end

section
/- Projection of a spherical double coset to Levi right cosets.  The
multiplicity is constant on each Levi double coset by left translation.
No choice of Haar measure or scaling of its normalization is needed. -/
namespace EisSat
noncomputable section
open DoubleCoset SatakeSection
open scoped Classical
section
variable {G L : Type} [Group G] [Group L] {K : Subgroup G} {J : Subgroup L}
    {b : G} {R : Finset G}

def test (J : Subgroup L) (z x : L) : ℂ := if z⁻¹*x ∈ J then 1 else 0

lemma test_eq {x y : L} (h : x⁻¹*y ∈ J) (z : L) : test J z y = test J z x := by
  have he := J.mul_mem_cancel_right (y := z⁻¹*x) h
  rw [mul_assoc,mul_inv_cancel_left] at he
  exact if_congr he rfl rfl

lemma test_left {s t : L} (ht : t ∈ J) (z x : L) :
    test J (s*z*t) (s*x) = test J z x := by
  simp only [test,mul_inv_rev,mul_assoc,inv_mul_cancel_left,J.mul_mem_cancel_left (J.inv_mem ht)]

/-- A map on right cosets which admits lifts of all integral Levi translations. -/
structure Push (K : Subgroup G) (J : Subgroup L) (m : G → L) : Prop where
  right : ∀ y k, k ∈ K → (m y)⁻¹*m (y*k) ∈ J
  left : ∀ t ∈ J, ∃ k ∈ K, ∀ y, (t*m y)⁻¹*m (k*y) ∈ J

lemma mass_eq {m : G → L} (hm : Push K J m) (hr : Reps K b R) {z a : L}
    (hz : z ∈ doubleCoset a J J) :
    (∑ x∈R, test J z (m x)) = ∑ x∈R, test J a (m x) := by
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_doubleCoset.mp hz
  obtain ⟨k,hk,he⟩ := hm.left s hs
  rw [←reindex (f := fun x => test J (s*a*t) (m x))
    (fun x k' hk' => test_eq (hm.right x k' hk') _) hk hr hr]
  exact Finset.sum_congr rfl fun x _ => (test_eq (he x) _).trans (test_left ht _ _)

lemma sum_test {a : L} {S : Finset L} (hs : Reps J a S) (γ : L → ℂ)
    (hγ : ∀ x k, k ∈ J → γ (x*k) = γ x) (y : L) :
    (∑ z∈S, test J z y * γ z) =
    if doubleCoset y J J = doubleCoset a J J then γ y else 0 := by
  by_cases hy : y ∈ doubleCoset a J J
  · rw [ite_eq_left (doubleCoset_eq_of_mem hy)]
    obtain ⟨z,hz,hzu⟩ := hs.2 y hy
    rw [Finset.sum_eq_single_of_mem z.val z.property]
    · rw [test,ite_eq_left hz,one_mul]
      simpa only [mul_inv_cancel_left] using (hγ z.val _ hz).symm
    intro x hx hne
    have hn : x⁻¹*y ∉ J := fun h => hne (congrArg Subtype.val (hzu ⟨x,hx⟩ h))
    rw [test,ite_eq_right hn,zero_mul]
  have hn : doubleCoset y J J ≠ doubleCoset a J J :=
    fun e => hy (e ▸ mem_doubleCoset_self J J y)
  rw [ite_eq_right hn]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x⁻¹*y ∉ J := by
    intro h
    apply hy
    rw [←doubleCoset_eq_of_mem (hs.1 x hx)]
    exact mem_doubleCoset.mpr ⟨1,J.one_mem,x⁻¹*y,h,by rw [one_mul,mul_inv_cancel_left]⟩
  rw [test,ite_eq_right hx',zero_mul]

lemma sum_zero_of_levi {m : G → L} (hm : Push K J m) (hr : Reps K b R)
    (γ : L → ℂ) (hγ : ∀ x k, k ∈ J → γ (x*k) = γ x)
    (hzero : ∀ a, ∃ S, Reps J a S ∧ (∑ z∈S, γ z) = 0) :
    (∑ y∈R, γ (m y)) = 0 := by
  let g := fun y => doubleCoset (m y) J J
  rw [←Finset.sum_fiberwise_of_maps_to (g := g) (t := R.image g)
    (fun _ hy => Finset.mem_image_of_mem g hy) (fun y => γ (m y))]
  apply Finset.sum_eq_zero
  intro A hA
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨S,hS,hzero⟩ := hzero (m x)
  rw [Finset.sum_filter]
  calc
    _ = ∑ y∈R, ∑ z∈S, test J z (m y) * γ z :=
      Finset.sum_congr rfl fun y _ => (sum_test hS γ hγ (m y)).symm
    _ = ∑ z∈S, (∑ y∈R, test J (m x) (m y)) * γ z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [←Finset.sum_mul,mass_eq hm hr (hS.1 z hz)]
    _ = 0 := by rw [←Finset.mul_sum,hzero,mul_zero]

def KBi (J : Subgroup L) {T : Type} (f : L → T) : Prop :=
  ∀ x k, k ∈ J → f (x*k) = f x ∧ f (k*x) = f x

lemma KBi.on_coset {T : Type} {f : L → T} (hf : KBi J f) {x y : L}
    (h : y ∈ doubleCoset x J J) : f y = f x := by
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_doubleCoset.mp h
  rw [(hf _ _ ht).1,(hf _ _ hs).2]

theorem Push.eigen {m : G → L} (hm : Push K J m) (hr : Reps K b R)
    (δ : L → ℂ) (d : L → ℤ) (φ : L → ℂ)
    (hδ : KBi J δ) (hd : KBi J d) (hφ : ∀ x k, k ∈ J → φ (x*k) = φ x)
    (hj : ∀ a, ∃ S, Reps J a S)
    (f : L → ℤ → ℂ) (hf : ∀ x k, k ∈ J → f (x*k) = f x)
    (heig : ∀ a S, Reps J a S → ∀ j, (∑ z∈S, f z j) = (∑ z∈S, φ z) * f 1 j) (i : ℤ) :
    (∑ y∈R, δ (m y) * f (m y) (i-d (m y))) =
      ∑ y∈R, δ (m y) * φ (m y) * f 1 (i-d (m y)) := by
  let γ := fun z => δ z * f z (i-d z) - δ z * φ z * f 1 (i-d z)
  rw [←sub_eq_zero,←Finset.sum_sub_distrib]
  refine sum_zero_of_levi hm hr γ ?_ ?_
  · intro x k hk
    dsimp only [γ]
    rw [(hδ _ _ hk).1,(hd _ _ hk).1,hφ _ _ hk,hf _ _ hk]
  intro a
  obtain ⟨S,hS⟩ := hj a
  refine ⟨S,hS,?_⟩
  calc
    _ = ∑ z∈S, (δ a * f z (i-d a) - δ a * φ z * f 1 (i-d a)) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      dsimp only [γ]
      rw [hδ.on_coset (hS.1 z hz),hd.on_coset (hS.1 z hz)]
    _ = 0 := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,
        heig a S hS,←mul_assoc,sub_self]

end

section
variable {G L : Type} [Group G] [Group L] {P K : Subgroup G} {J : Subgroup L}
    (π : P →* L) (j : L →* P)
    (hπ : ∀ x : P, x.val ∈ K → π x ∈ J)
    (hj : ∀ t, t ∈ J → (j t).val ∈ K)
    (he : ∀ t, π (j t) = t)
    {p : G → P} (hp : ∀ y, (p y).val⁻¹*y ∈ K)

include hπ hp in
lemma proj_eq {x y : G} {b : P} (h : x⁻¹ * (b.val*y) ∈ K) :
    (π (p x))⁻¹ * (π b * π (p y)) ∈ J := by
  rw [←map_inv,←map_mul,←map_mul]
  apply hπ
  change (p x).val⁻¹ * (b.val * (p y).val) ∈ K
  have ht := K.mul_mem (hp x) (K.mul_mem h (K.inv_mem (hp y)))
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using ht

include hπ hj he hp in
lemma push_proj : Push K J (fun x => π (p x)) := by
  constructor
  · intro y k hk
    have h : y⁻¹ * ((1 : P).val * (y*k)) ∈ K := by
      change y⁻¹ * (1 * (y*k)) ∈ K
      rwa [one_mul,inv_mul_cancel_left]
    simpa only [map_one,one_mul] using proj_eq π hπ hp h
  intro t ht
  refine ⟨(j t).val,hj t ht,fun y => ?_⟩
  have h := proj_eq π hπ hp (x := (j t).val*y) (y := y) (b := j t)
    (by rw [inv_mul_cancel]; exact K.one_mem)
  rw [he] at h
  simpa only [mul_inv_rev,inv_inv] using J.inv_mem h

end
end
end EisSat
end

section
namespace EisSat
noncomputable section
open ResearchSupport.Defs.Ramanujan USieg Filter RestrictedProduct
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H H₀ : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)} {K₀ : ∀ v, Subgroup ↥(H₀ v)}
    {u : Fin n → ℤ}

def leviEig (K₀ : ∀ v, Subgroup ↥(H₀ v)) (f : Ad K₀ → ℂ)
    (v : Place F) (R : Finset (H₀ v)) (e : ℂ) : Prop :=
  (∑ y∈R, fun x => f (x * mulSingle K₀ v y)) = e • f

def shift (hc : ∀ v, Cut (H v) (H₀ v) u) (K : ∀ v, Subgroup ↥(H v))
    (h : Ad K → ℤ) (v : Place F) (x : H₀ v) : ℤ :=
  h (singlePar K v (inc (hc v) x)).val

lemma single_good (K : ∀ v, Subgroup ↥(H v)) {U : Set (Place F)} {v : Place F} (hv : v∈U)
    {a : H v} (ha : a ∈ K v) :
    (∀ w∈U, mulSingle K v a w ∈ K w) ∧ (∀ w∉U, mulSingle K v a w = 1) := by
  constructor
  · intro w _
    by_cases e : w = v
    · subst w; rwa [mulSingle_eq_same]
    rw [mulSingle_eq_of_ne K _ e]
    exact (K w).one_mem
  exact fun w hw => mulSingle_eq_of_ne K a (fun e : w = v => hw (e.symm ▸ hv))

lemma single_integral (K : ∀ v, Subgroup ↥(H v)) {v : Place F} {a : H v} (ha : a∈K v) :
    ∀ w, mulSingle K v a w ∈ K w :=
  fun w => (single_good K (Set.mem_univ v) ha).1 w (Set.mem_univ w)

variable (hc : ∀ v, Cut (H v) (H₀ v) u)
    (hk : ∀ v, Integral (K v) (TMA.O (V v)))
    (hk₀ : ∀ v, Integral (K₀ v) (TMA.O (V v)))
    {h : Ad K → ℤ} (hp : ∀ a∈fullPar K u, ∀ x, h (a*x) = h a + h x)
    (hr : ∀ x a : Ad K, (∀ v, a v ∈ K v) → h (x*a) = h x)

include hp in
lemma height_one : h 1 = 0 := by
  have h1 := hp 1 (fullPar K u).one_mem 1
  rw [one_mul] at h1
  omega

include hp hr hk hk₀ in
lemma shift_bi (v : Place F) : KBi (K₀ v) (shift hc K h v) := by
  intro x k hk'
  have hi := single_integral K (inc_mem (hc v) (hk v) (hk₀ v) k hk')
  let a := singlePar K v (inc (hc v) k)
  have he : h a.val = 0 := by
    have eq := hr 1 a.val hi
    rw [one_mul,height_one hp] at eq
    exact eq
  unfold shift
  rw [map_mul,map_mul,map_mul,map_mul]
  constructor
  · exact hr _ _ hi
  change h (a.val * _) = _
  rw [hp a.val a.property,he,zero_add]

lemma delta_bi {L : Type} [Group L] {J : Subgroup L} (δ : L →* ℂ)
    (hδ : ∀ k∈J, δ k = 1) : KBi J δ := by
  intro x k hk
  rw [map_mul,map_mul,hδ k hk,mul_one,one_mul]
  exact ⟨rfl,rfl⟩

/-- The kernel of block projection is unipotent, hence torsion in the
characteristic of the global function field. -/
lemma kernel_pow (p : ℕ) [Fact p.Prime] [CharP F p] (v : Place F)
    (x : par (H v) u) (hx : proj (hc v) x = 1) : x ^ (p ^ RadA.bound u) = 1 := by
  have : CharP (TMA.E (V v)) p := CharP.of_ringHom_of_ne_zero (TMA.emb (V v)) p
    (Fact.out : p.Prime).ne_zero
  have hu : RadA.depth u 1 x.val.val := by
    intro i j hij
    rw [RadA.dif,Matrix.sub_apply,sub_eq_zero]
    by_cases he : u i = u j
    · have eq := proj_apply (hc v) x i j
      rw [hx,ite_eq_left he] at eq
      exact eq.symm
    rw [x.property i j (by omega),Matrix.one_apply_ne (fun q => he (congrArg u q))]
  apply Subtype.ext
  apply Subtype.ext
  exact RadA.unipow p hu

include hp in
lemma shift_proj (p : ℕ) [Fact p.Prime] [CharP F p] (v : Place F) (x : par (H v) u) :
    h (singlePar K v x).val = shift hc K h v (proj (hc v) x) := by
  let y := inc (hc v) (proj (hc v) x)
  let z := x * y⁻¹
  have hz : proj (hc v) z = 1 := by
    unfold z y
    rw [map_mul,map_inv,proj_inc,mul_inv_cancel]
  let t := singlePar K v z
  have ht : t ^ (p ^ RadA.bound u) = 1 := by
    unfold t
    rw [←map_pow,kernel_pow hc p v z hz,map_one]
  have hpow (m : ℕ) : h (t^m).val = (m : ℤ)*h t.val := by
    induction m with
    | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact height_one hp
    | succ m ih =>
      rw [pow_succ]
      change h ((t^m).val * t.val) = _
      rw [hp _ (t^m).property,ih,Nat.cast_succ,add_mul,one_mul]
  have he : h t.val = 0 := by
    have eq := hpow (p ^ RadA.bound u)
    rw [ht,show (1 : fullPar K u).val = 1 from rfl,height_one hp] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (Int.natCast_ne_zero.mpr
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have e : singlePar K v x = t * singlePar K v y := by
    unfold t z
    rw [←map_mul,inv_mul_cancel_right]
  rw [e]
  change h (t.val * (singlePar K v y).val) = _
  rw [hp t.val t.property,he,zero_add]
  rfl

end
end EisSat
end

section
namespace EisSat
noncomputable section
open scoped Classical
variable {A L : Type} [Group A] [Group L]

def fixRight (f : L → ℂ) : Subgroup L where
  carrier := {g | ∀ x, f (x*g) = f x}
  one_mem' x := by rw [mul_one]
  mul_mem' {a b} ha hb x := by rw [←mul_assoc,hb,ha]
  inv_mem' {a} ha x := by simpa only [inv_mul_cancel_right] using (ha (x*a⁻¹)).symm

lemma fixRight_open [TopologicalSpace L] (f : L → ℂ)
    (hs : IsLocallyConstant (fun a x => f (x*a))) : IsOpen (fixRight f : Set L) := by
  have h := hs.isOpen_fiber f
  change IsOpen {a | ∀ x, f (x*a) = f x}
  simpa only [funext_iff] using h

def Cell (P J : Subgroup A) (x : A) : Prop := ∃ p : P, ∃ j∈J, x=p.val*j

def sectionFun (P J : Subgroup A) (s : P → ℂ) (x : A) :=
  if h : Cell P J x then s h.choose else 0

variable {P J : Subgroup A} {s : P → ℂ}

lemma sectionFun_zero {x : A} (hx : ¬Cell P J x) : sectionFun P J s x = 0 := dite_eq_right hx

lemma Cell.mul (p : P) {x : A} (hx : Cell P J x) {j : A} (hj : j ∈ J) :
    Cell P J (p.val*x*j) := by
  obtain ⟨u,k,hk,rfl⟩ := hx
  exact ⟨p*u,k*j,J.mul_mem hk hj,by simp only [Subgroup.coe_mul,mul_assoc]⟩

lemma cell_mul_iff (p : P) {x j : A} (hj : j ∈ J) :
    Cell P J (p.val*x*j) ↔ Cell P J x := by
  constructor
  · intro h
    simpa only [Subgroup.coe_inv,mul_assoc,mul_inv_cancel_right,mul_inv_cancel,
      mul_one,inv_mul_cancel_left] using Cell.mul p⁻¹ h (J.inv_mem hj)
  exact fun hx => Cell.mul p hx hj

lemma sectionFun_apply (hs : ∀ p q : P, q.val ∈ J → s (p*q) = s p)
    (p : P) {j : A} (hj : j ∈ J) : sectionFun P J s (p.val*j) = s p := by
  have h : Cell P J (p.val*j) := ⟨p,j,hj,rfl⟩
  rw [sectionFun,dite_eq_left h]
  obtain ⟨k,hk,he⟩ := h.choose_spec
  have ht : (p⁻¹*h.choose).val ∈ J := by
    change p.val⁻¹*h.choose.val ∈ J
    have hu : p.val⁻¹*h.choose.val = j*k⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,←mul_assoc,eq_mul_inv_iff_mul_eq]
      exact he.symm
    rw [hu]
    exact J.mul_mem hj (J.inv_mem hk)
  simpa only [mul_inv_cancel_left] using hs p (p⁻¹*h.choose) ht

lemma sectionFun_right (hs : ∀ p q : P, q.val ∈ J → s (p*q) = s p)
    {j : A} (hj : j ∈ J) (x : A) : sectionFun P J s (x*j) = sectionFun P J s x := by
  by_cases hx : Cell P J x
  · obtain ⟨p,k,hk,rfl⟩ := hx
    rw [mul_assoc,sectionFun_apply hs p (J.mul_mem hk hj),sectionFun_apply hs p hk]
  have h : ¬Cell P J (x*j) := by
    simpa only [Subgroup.coe_one,one_mul] using (cell_mul_iff (1 : P) (x:=x) hj).not.mpr hx
  rw [sectionFun_zero h,sectionFun_zero hx]

lemma sectionFun_left (hs : ∀ p q : P, q.val ∈ J → s (p*q) = s p)
    (a : P) (ha : ∀ p : P, s (a*p) = s p) (x : A) :
    sectionFun P J s (a.val*x) = sectionFun P J s x := by
  by_cases hx : Cell P J x
  · obtain ⟨p,k,hk,rfl⟩ := hx
    rw [←mul_assoc,←Subgroup.coe_mul,sectionFun_apply hs _ hk,ha,sectionFun_apply hs p hk]
  have h : ¬Cell P J (a.val*x) := by
    simpa only [mul_one] using (cell_mul_iff a (x:=x) J.one_mem).not.mpr hx
  rw [sectionFun_zero h,sectionFun_zero hx]

lemma extend_section (P J Q : Subgroup A) (π : P →* L) (Δ : L →* ℂ) (f : L → ℂ)
    (hj : ∀ p : P, p.val∈J → Δ (π p) = 1 ∧ π p ∈ fixRight f)
    (hq : ∀ p : P, p.val∈Q → Δ (π p) = 1 ∧ ∀ x, f (π p*x) = f x) :
    ∃ S : A → ℂ, (∀ a ∈ Q ⊓ P, ∀ x, S (a*x) = S x) ∧
      (∀ a ∈ J, ∀ x, S (x*a) = S x) ∧
      (∀ p : P, S p.val = Δ (π p) * f (π p)) ∧
      (∀ x, ¬Cell P J x → S x = 0) := by
  let s (p : P) := Δ (π p) * f (π p)
  have hs : ∀ p q : P, q.val ∈ J → s (p*q) = s p := by
    intro p q hq
    obtain ⟨he,hf⟩ := hj q hq
    change ∀ x, f (x*π q) = f x at hf
    simp only [s,map_mul,he,mul_one,hf]
  refine ⟨sectionFun P J s,?_,fun _ ha => sectionFun_right hs ha,?_,fun _ h => sectionFun_zero h⟩
  · intro a ha
    have ha' : a ∈ Q ∧ a ∈ P := ha
    let p : P := ⟨a,ha'.2⟩
    obtain ⟨he,hf⟩ := hq p ha'.1
    exact sectionFun_left hs p (fun q => by simp only [s,map_mul,he,one_mul,hf])
  intro p
  simpa only [mul_one] using sectionFun_apply hs p J.one_mem

end
end EisSat
end

section
namespace EisSat
noncomputable section
open ResearchSupport.Defs.Ramanujan USieg Filter Topology RestrictedProduct
open scoped Classical

section
variable {I : Type} {H : I → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]

lemma continuous_single (K : ∀ v, Subgroup (H v)) (v : I) :
    Continuous (RestrictedProduct.mulSingle K v) := by
  let S := {w : I | w ≠ v}
  have hs : cofinite ≤ principal S := le_principal_iff.mpr (eventually_cofinite_ne v)
  let f : H v → RestrictedProduct H (fun j => (K j : Set (H j))) (principal S) :=
    fun y => ⟨fun w => mulSingle K v y w, eventually_principal.mpr fun w hw => by
      change mulSingle K v y w ∈ K w
      rw [mulSingle_eq_of_ne K y hw]
      exact (K w).one_mem⟩
  have hf : Continuous f := by
    rw [continuous_rng_of_principal_iff_forall]
    intro w
    change Continuous (fun y : H v => mulSingle K v y w)
    by_cases h : w = v
    · subst w
      simp only [mulSingle_eq_same]
      exact continuous_id
    simp only [mulSingle_eq_of_ne K _ h]
    exact continuous_const
  exact (continuous_inclusion hs).comp hf

theorem restricted_continuous {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [∀ v, IsTopologicalGroup (H v)]
    (K : ∀ v, Subgroup (H v)) (ho : ∀ v, IsOpen (K v : Set (H v)))
    (f : G →* RestrictedProduct H (fun v => (K v : Set (H v))) cofinite)
    (hf : ∀ v, Continuous (fun x => f x v))
    (U : Set G) (hu : IsOpen U) (h1 : 1 ∈ U) (hb : ∀ x∈U, ∀ v, f x v ∈ K v) :
    Continuous f := by
  let _ : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨ho⟩
  apply continuous_of_continuousAt_one
  refine ContinuousWithinAt.continuousAt (s := U) ?_ (hu.mem_nhds h1)
  suffices hh : ContinuousOn f U from hh _ h1
  rw [continuousOn_iff_continuous_domRestrict]
  let g : U → (∀ v, ↥(K v : Set (H v))) := fun x v => ⟨f x.val v,hb _ x.property v⟩
  have hg : Continuous g := continuous_pi fun v =>
    ((hf v).comp continuous_subtype_val).subtype_mk _
  exact (isOpenEmbedding_structureMap ho).continuous.comp hg

lemma subgroup_small {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (ht : TotallySeparatedSpace K) [T2Space G] (W : Set G) (hw : IsOpen W) (h : 1 ∈ W) :
    ∃ J : Subgroup G, J ≤ K ∧ IsOpen (J : Set G) ∧ (J : Set G) ⊆ W := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨V,hV,h1,hsub⟩ := exists_isClopen_mem_of_isOpen
    (hw.preimage (continuous_subtype_val (p := fun x => x ∈ K))) (show (1 : K) ∈ _ from h)
  obtain ⟨L,hL⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hV h1
  refine ⟨L.toSubgroup.map K.subtype,?_,?_,?_⟩
  · rintro x ⟨y,_,rfl⟩
    exact y.property
  · rw [Subgroup.coe_map]
    exact ho.isOpenMap_subtype_val _ L.isOpen
  rintro x ⟨y,hy,rfl⟩
  exact hsub (hL hy)

lemma small_under {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {Y : Type} [Group Y] [TopologicalSpace Y]
    (K P : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (ht : TotallySeparatedSpace K) (L : Subgroup Y) (hL : IsOpen (L : Set Y))
    (f : P →* Y) (hf : Continuous f) :
    ∃ J : Subgroup G, J ≤ K ∧ IsOpen (J : Set G) ∧ ∀ x : P, x.val ∈ J → f x ∈ L := by
  have hx := hL.preimage hf
  obtain ⟨W,hW,eq⟩ := isOpen_induced_iff.mp hx
  have h1 : 1 ∈ W := by
    change (1 : P) ∈ Subtype.val ⁻¹' W
    rw [eq]
    change f 1 ∈ L
    rw [map_one]
    exact L.one_mem
  obtain ⟨J,hj,ho',hw⟩ := subgroup_small K ho hc ht W hW h1
  refine ⟨J,hj,ho',fun x hx => ?_⟩
  change x ∈ f ⁻¹' (L : Set Y)
  rw [←eq]
  exact hw hx

end

lemma separated_entries {F : Type} [Field F] {n : ℕ}
    {V : ValuationSubring (TMA.B F)}
    {H : Subgroup (TMA.U (Fin n) (TMA.E V))} (K : Subgroup H) :
    TotallySeparatedSpace K := by
  refine totallySeparatedSpace_iff_exists_isClopen.mpr ?_
  intro x y h
  have hn : ∃ i j, x.val.val.val i j ≠ y.val.val.val i j := by
    by_contra! he
    exact h (Subtype.ext (Subtype.ext (Units.ext (Matrix.ext he))))
  obtain ⟨i,j,he⟩ := hn
  let f := fun z : K => z.val.val.val i j - x.val.val.val i j
  have hf : Continuous f := by
    have hc : Continuous (fun z : K => z.val.val.val) :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (hc.matrix_elem i j).sub continuous_const
  have hy : 0 < Valued.v.restrict (f y) :=
    zero_lt_iff.mpr ((map_ne_zero _).mpr (sub_ne_zero.mpr he.symm))
  refine ⟨_,(Valued.isClopen_ball (TMA.E V) (Valued.v.restrict (f y))).preimage hf,?_,?_⟩
  · change Valued.v.restrict (f x) < _
    rw [show f x = 0 from sub_self _,map_zero]
    exact hy
  exact lt_irrefl (Valued.v.restrict (f y))

end
end EisSat
end

section
namespace EisSat
noncomputable section
open ResearchSupport.Defs.Ramanujan USieg Filter RestrictedProduct
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H H₀ : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)} {K₀ : ∀ v, Subgroup ↥(H₀ v)}
    {u : Fin n → ℤ}

lemma continuous_atPar (v : Place F) : Continuous (atPar (K := K) (u := u) v) :=
  ((continuous_eval v).comp continuous_subtype_val).subtype_mk _

lemma continuous_singlePar (v : Place F) : Continuous (singlePar (u := u) K v) :=
  ((continuous_single K v).comp continuous_subtype_val).subtype_mk _

lemma isClosed_par {W : ValuationSubring (TMA.B F)}
    (G : Subgroup (TMA.U (Fin n) (TMA.E W))) (u : Fin n → ℤ) :
    IsClosed (par G u : Set G) := by
  have hc : Continuous (fun x : G => x.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  change IsClosed {x : G | ∀ i j, u i - u j < 0 → x.val.val i j = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (hc.matrix_elem i j) continuous_const

lemma isClosed_fullPar : IsClosed (fullPar K u : Set (Ad K)) := by
  change IsClosed {x : Ad K | ∀ v, x v ∈ par (H v) u}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun v => (isClosed_par _ _).preimage (continuous_eval v)

variable (hc : ∀ v, Cut (H v) (H₀ v) u)
    (hk : ∀ v, Integral (K v) (TMA.O (V v)))
    (hk₀ : ∀ v, Integral (K₀ v) (TMA.O (V v)))

lemma continuous_fullProj (ho : ∀ v, IsOpen (K v : Set (H v)))
    (ho₀ : ∀ v, IsOpen (K₀ v : Set (H₀ v))) : Continuous (fullProj hc hk hk₀) := by
  let _ : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨ho⟩
  let _ : IsTopologicalGroup (Ad K) := inferInstance
  refine restricted_continuous K₀ ho₀ _ (fun v =>
    (continuous_proj (hc v)).comp (continuous_atPar v))
    {x : fullPar K u | ∀ v, x.val v ∈ K v}
    ((isOpen_forall_mem ho).preimage continuous_subtype_val) (fun v => (K v).one_mem) ?_
  exact fun x hx v => proj_mem (hc v) (hk v) (hk₀ v) (atPar v x) (hx v)

lemma continuous_fullInc (ho : ∀ v, IsOpen (K v : Set (H v)))
    (ho₀ : ∀ v, IsOpen (K₀ v : Set (H₀ v))) : Continuous (fullInc hc hk hk₀) := by
  let _ : Fact (∀ v, IsOpen (K₀ v : Set (H₀ v))) := ⟨ho₀⟩
  let _ : IsTopologicalGroup (Ad K₀) := inferInstance
  apply Continuous.subtype_mk
  refine restricted_continuous K ho ((fullPar K u).subtype.comp (fullInc hc hk hk₀)) ?_
    {x : Ad K₀ | ∀ v, x v ∈ K₀ v} (isOpen_forall_mem ho₀) (fun v => (K₀ v).one_mem) ?_
  · intro v
    exact (continuous_subtype_val.comp (continuous_eval v)).subtype_mk _
  exact fun x hx v => inc_mem (hc v) (hk v) (hk₀ v) (x v) (hx v)

lemma fullProj_open (ho : ∀ v, IsOpen (K v : Set (H v)))
    (ho₀ : ∀ v, IsOpen (K₀ v : Set (H₀ v))) : IsOpenMap (fullProj hc hk hk₀) := by
  let _ : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨ho⟩
  let _ : Fact (∀ v, IsOpen (K₀ v : Set (H₀ v))) := ⟨ho₀⟩
  let _ : IsTopologicalGroup (Ad K) := inferInstance
  let _ : IsTopologicalGroup (Ad K₀) := inferInstance
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x,hx,rfl⟩
  let g := fun y => x * fullInc hc hk hk₀ ((fullProj hc hk hk₀ x)⁻¹ * y)
  have hg : Continuous g := continuous_const.mul
    ((continuous_fullInc hc hk hk₀ ho ho₀).comp (continuous_const.mul continuous_id))
  refine ⟨g ⁻¹' W,?_,hW.preimage hg,?_⟩
  · intro y hy
    exact ⟨g y,hy,by rw [show g y = _ from rfl,map_mul,fullProj_inc,mul_inv_cancel_left]⟩
  change x * fullInc hc hk hk₀ ((fullProj hc hk hk₀ x)⁻¹ * fullProj hc hk hk₀ x) ∈ W
  rw [inv_mul_cancel,map_one,mul_one]
  exact hx

end
end EisSat
end

section
namespace EisSat
noncomputable section
open ResearchSupport.Defs.Ramanujan USieg Filter RestrictedProduct
open scoped Classical

section
variable {I : Type} {H : I → Type} [∀ v, Group (H v)] {K : ∀ v, Subgroup (H v)}
    {U : Set I}

lemma assemble_level (hu : Uᶜ.Finite)
    (L : Subgroup (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite))
    (hLU : ∀ x, (∀ v∈U, x v∈K v) → (∀ v∉U, x v = 1) → x ∈ L)
    (x : RestrictedProduct H (fun v => (K v : Set (H v))) cofinite)
    (hx : ∀ v∈U, x v ∈ K v) (hb : ∀ v∉U, mulSingle K v (x v) ∈ L) : x ∈ L := by
  suffices aux : ∀ S : Finset I,
      ∀ y : RestrictedProduct H (fun v => (K v : Set (H v))) cofinite,
      (∀ v∈U, y v ∈ K v) → (∀ v∉U, mulSingle K v (y v) ∈ L) →
      (∀ v∉U, v∉S → y v = 1) → y ∈ L by
    exact aux hu.toFinset x hx hb fun v hv h => (h (hu.mem_toFinset.mpr hv)).elim
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y h₁ _ h₃
    exact hLU y h₁ fun v hv => h₃ v hv (Finset.notMem_empty _)
  | @insert v S h ih =>
    intro y h₁ h₂ h₃
    by_cases hv : v ∈ U
    · exact ih y h₁ h₂ fun w hw hn => h₃ w hw (fun h => (Finset.mem_insert.mp h).elim
        (fun e => hw (e.symm ▸ hv)) hn)
    let z := y * (mulSingle K v (y v))⁻¹
    have eq (w : I) (hw : w ≠ v) : z w = y w := by
      change y w * (mulSingle K v (y v) w)⁻¹ = y w
      rw [mulSingle_eq_of_ne K _ hw,inv_one,mul_one]
    have e : z v = 1 := by
      change y v * (mulSingle K v (y v) v)⁻¹ = 1
      rw [mulSingle_eq_same,mul_inv_cancel]
    have hz : z ∈ L := by
      refine ih z ?_ ?_ ?_
      · intro w hw
        rw [eq w (fun q => hv (q ▸ hw))]
        exact h₁ w hw
      · intro w hw
        by_cases k : w = v
        · subst w
          rw [e,mulSingle_one]
          exact L.one_mem
        rw [eq w k]
        exact h₂ w hw
      intro w hw hn
      by_cases k : w = v
      · subst w; exact e
      rw [eq w k]
      exact h₃ w hw (fun h => (Finset.mem_insert.mp h).elim k hn)
    exact (L.mul_mem_cancel_right (L.inv_mem (h₂ v hv))).mp hz

variable [∀ v, TopologicalSpace (H v)]

def levelBox (K J : ∀ v, Subgroup (H v)) :
    Subgroup (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite) where
  carrier := {x | ∀ v, x v ∈ J v}
  one_mem' v := (J v).one_mem
  mul_mem' hx hy v := (J v).mul_mem (hx v) (hy v)
  inv_mem' hx v := (J v).inv_mem (hx v)

lemma levelBox_open (hu : Uᶜ.Finite) (ho : ∀ v, IsOpen (K v : Set (H v)))
    {J : ∀ v, Subgroup (H v)} (hj : ∀ v, J v ≤ K v)
    (he : ∀ v∈U, J v = K v) (hj' : ∀ v, IsOpen (J v : Set (H v))) :
    IsOpen (levelBox K J : Set (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite)) := by
  let A := RestrictedProduct H (fun v => (K v : Set (H v))) cofinite
  have h : (levelBox K J : Set A) =
      {x : A | ∀ v, x v ∈ K v} ∩ ⋂ v∈Uᶜ, {x : A | x v ∈ J v} := by
    ext x
    change (∀ v, x v ∈ J v) ↔ (∀ v, x v ∈ K v) ∧ _
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,Set.mem_compl_iff]
    constructor
    · exact fun hx => ⟨fun v => hj v (hx v),fun v _ => hx v⟩
    rintro ⟨hx,hx'⟩ v
    by_cases hv : v ∈ U
    · rw [he v hv]; exact hx v
    exact hx' v hv
  rw [h]
  exact (isOpen_forall_mem ho).inter
    (hu.isOpen_biInter fun v _ => (hj' v).preimage (continuous_eval v))
end

variable {F : Type} [Field F] {n : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H H₀ : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)} {K₀ : ∀ v, Subgroup ↥(H₀ v)}
    {u : Fin n → ℤ} {U : Set (Place F)}

theorem open_level (hc : ∀ v, Cut (H v) (H₀ v) u)
    (hk : ∀ v, Integral (K v) (TMA.O (V v))) (hk₀ : ∀ v, Integral (K₀ v) (TMA.O (V v)))
    (hK : ∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v)))
    (hu : Uᶜ.Finite) (L : Subgroup (Ad K₀)) (hL : IsOpen (L : Set (Ad K₀)))
    (hLU : ∀ x : Ad K₀, (∀ v∈U, x v∈K₀ v) → (∀ v∉U, x v=1) → x∈L) :
    ∃ J : ∀ v, Subgroup (H v), (∀ v, J v ≤ K v) ∧ (∀ v∈U, J v = K v) ∧
      (∀ v, IsOpen (J v : Set (H v))) ∧
      ∀ x : fullPar K u, (∀ v, x.val v ∈ J v) → fullProj hc hk hk₀ x ∈ L := by
  have part (v : Place F) : ∃ J : Subgroup (H v), J ≤ K v ∧ IsOpen (J : Set (H v)) ∧
      (v ∈ U → J = K v) ∧
      (v ∉ U → ∀ x : par (H v) u, x.val ∈ J → mulSingle K₀ v (proj (hc v) x) ∈ L) := by
    by_cases hv : v ∈ U
    · exact ⟨K v,le_rfl,(hK v).1,fun _ => rfl,fun h => (h hv).elim⟩
    let f := (mulSingleMonoidHom K₀ v).comp (proj (hc v))
    have hf : Continuous f := (continuous_single K₀ v).comp (continuous_proj (hc v))
    obtain ⟨J,hj,ho,he⟩ := small_under (K v) (par (H v) u) (hK v).1 (hK v).2
      (separated_entries _) L hL f hf
    exact ⟨J,hj,ho,fun h => (hv h).elim,fun _ => he⟩
  choose J hj ho he hproj using part
  refine ⟨J,hj,he,ho,fun x hx => assemble_level hu L hLU _ ?_ ?_⟩
  · exact fun v _ => proj_mem (hc v) (hk v) (hk₀ v) (atPar v x) (hj v (hx v))
  exact fun v hv => hproj v hv (atPar v x) (hx v)

end
end EisSat
end

section
namespace EisSat
noncomputable section
open ResearchSupport.Defs.Ramanujan USieg Filter RestrictedProduct SatakeSection
open scoped Classical

section
variable {A G : Type} [Group A] [Group G] {P J : Subgroup A} {K : Subgroup G} {s : G →* A}

def SplitPlace (J : Subgroup A) (K : Subgroup G) (s : G →* A) : Prop :=
  ∀ j∈J, ∃ k∈K, ∃ t∈J, j=s k*t ∧ ∀ y, t*s y = s y*t

lemma Cell.move (hs : SplitPlace J K s)
    (hiw : ∀ y, Cell P J (s y)) {x : A} (hx : Cell P J x) (y : G) : Cell P J (x*s y) := by
  obtain ⟨p,j,hj,rfl⟩ := hx
  obtain ⟨k,hk,t,ht,rfl,he⟩ := hs j hj
  rw [mul_assoc p.val,mul_assoc,he,←mul_assoc (s k),←mul_assoc p.val]
  exact Cell.mul p (by rw [←map_mul]; exact hiw _) ht

theorem from_par (hs : SplitPlace J K s) (hi : ∀ k∈K, s k∈J)
    (hiw : ∀ y, Cell P J (s y))
    {R : Finset G} {b : G} (hR : Reps K b R)
    (S : A → ℤ → ℂ) (hr : ∀ x a, a∈J → S (x*a) = S x)
    (hz : ∀ x, ¬Cell P J x → ∀ i, S x i = 0)
    (φ : G → ℂ) (d : G → ℤ)
    (he : ∀ p : P, ∀ i, (∑ y∈R, S (p.val*s y) i) = ∑ y∈R, φ y * S p.val (i-d y)) :
    ∀ x i, (∑ y∈R, S (x*s y) i) = ∑ y∈R, φ y * S x (i-d y) := by
  intro x i
  by_cases hx : Cell P J x
  · obtain ⟨p,j,hj,rfl⟩ := hx
    rw [hr p.val j hj]
    obtain ⟨k,hk,t,ht,hj',ht'⟩ := hs j hj
    let f := fun y => S (p.val*s y) i
    have hf (y a : G) (ha : a∈K) : f (y*a) = f y := by
      unfold f
      rw [map_mul,←mul_assoc,hr _ _ (hi _ ha)]
    refine Eq.trans ?_ ((reindex hf hk hR hR).trans (he p i))
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold f
    rw [hj',mul_assoc p.val,mul_assoc,ht',←mul_assoc (s k),←mul_assoc p.val,
      hr _ t ht,map_mul]
  have hn (y : G) : ¬Cell P J (x*s y) := by
    intro hy
    have hy' := Cell.move hs hiw hy y⁻¹
    rw [map_inv,mul_inv_cancel_right] at hy'
    exact hx hy'
  simp only [hz x hx,fun y => hz (x*s y) (hn y),mul_zero,Finset.sum_const_zero]

end

variable {F : Type} [Field F] {n : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K J : ∀ v, Subgroup ↥(H v)}

lemma in_levelBox {v : Place F} {y : H v} (hy : y∈J v) :
    mulSingle K v y ∈ levelBox K J := by
  intro w
  by_cases hw : w = v
  · subst w; rwa [mulSingle_eq_same]
  rw [mulSingle_eq_of_ne K _ hw]
  exact (J w).one_mem

lemma splitPlace {v : Place F} (hj : J v = K v) :
    SplitPlace (levelBox K J) (K v) (mulSingleMonoidHom K v) := by
  intro j h
  let t := (mulSingle K v (j v))⁻¹*j
  have ht : t ∈ levelBox K J :=
    (levelBox K J).mul_mem ((levelBox K J).inv_mem (in_levelBox (h v))) h
  refine ⟨j v,hj ▸ h v,t,ht,(mul_inv_cancel_left _ _).symm,fun y => ?_⟩
  refine RestrictedProduct.ext _ _ fun w => ?_
  change t w * mulSingle K v y w = mulSingle K v y w * t w
  by_cases hw : w = v
  · subst w
    have he : t v = 1 := by
      change (mulSingle K v (j v) v)⁻¹*j v = 1
      rw [mulSingle_eq_same,inv_mul_cancel]
    rw [he,one_mul,mul_one]
  rw [mulSingle_eq_of_ne K _ hw,one_mul,mul_one]

end
end EisSat
end

section
namespace EisSat
noncomputable section
open LiuWeyl.WY SatakeData SatakeSection ResearchSupport.Defs.Ramanujan
variable {n r : ℕ} {F k : Type} [Field F] [Field k]

def q (v : Place F) : ℕ := Nat.card (IsLocalRing.ResidueField v.val)

def Q (v : Place F) : ℂ := (Real.sqrt (q v : ℝ) : ℂ)

def fr (v : Place F) (V : ValuationSubring (TMA.B F)) (g : V.decompositionSubgroup F) : Prop :=
  ∀ x : V, V.valuation ((g⁻¹).val x.val - x.val ^ q v) < 1

def unif (V : ValuationSubring (TMA.B F)) (t : TMA.E V) : Prop :=
  let base := closure (Set.range (TMA.emb V))
  t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
    ((x ∈ TMA.O V ∧ (x=0 ∨ x⁻¹ ∉ TMA.O V)) ↔ ∃ y ∈ base, y ∈ TMA.O V ∧ x = t*y)

def act (τ : TMA.G F →* Equiv.Perm (Fin n)) (g : TMA.G F) (x : M k n) : M k n :=
  Matrix.of fun i j => x (τ g⁻¹ i) (τ g⁻¹ j)

def parameter (u : Fin n → Lattice r) (τ : TMA.G F →* Equiv.Perm (Fin n))
    (L : Subgroup (M k n)ˣ) (ρ : TMA.G F → L) (g : TMA.G F) (z : Fin r → kˣ) : Prop :=
  ∃ a b : L, let s := a.val.val * tor u z * act τ g a.val.inv
             (b.val.val - 1)^n = 0 ∧ b.val.val*s = s*act τ g b.val.val ∧
               (ρ g).val.val = b.val.val*s

def pos (D : Finset (Lattice r × Lattice r)) (h : Lattice r) :=
  D.filter (fun d => 0 < pairing d.1 h)

def sat (ι : k ≃+* ℂ) (w u : Fin n → Lattice r) (h : Lattice r)
    (V : Place F → ValuationSubring (TMA.B F)) (τ : TMA.G F →* Equiv.Perm (Fin n))
    (W : Set (TMA.G F)) (U : Set (Place F))
    (H : ∀ v, Subgroup (M (TMA.E (V v)) n)ˣ) (K : ∀ v, Subgroup ↥(H v))
    (L : Subgroup (M k n)ˣ) (ρ : TMA.G F → L) (D : Finset (Lattice r × Lattice r))
    (eig : ∀ v, Finset (H v) → ℂ → Prop) : Prop :=
  ∀ v ∈ U, (∃ g, fr v (V v) g) ∧ (∃ t, unif (V v) t) ∧
    ∀ g, fr v (V v) g → g.val ∈ W ∧ ∀ t, unif (V v) t →
    (∀ x : H v, ∃ b e, Upper t w h b e ∧ ∃ a ∈ K v, x=b*a) ∧
    ∃ (z : Fin r → kˣ) (φ : H v → ℂ),
      parameter u τ L ρ g.val z ∧
      (∀ b e, Upper t w h b e → ∀ a ∈ K v, φ (b*a) = weight ι z (Q v) (pos D h) e) ∧
      ∀ b : H v, (∃ R, Reps (K v) b R) ∧ ∀ R, Reps (K v) b R → eig v R (∑ y∈R, φ y)

end
end EisSat
end

section
namespace EisSat
noncomputable section
open LiuWeyl.WY SatakeData SatakeSection
variable {n r : ℕ} {E k : Type} [Field E] [Field k] {u : Fin n → ℤ}
    {H H₀ : Subgroup (M E n)ˣ} {K : Subgroup H} {K₀ : Subgroup H₀}

def Induced (hc : Cut H H₀ u) (K : Subgroup H) (K₀ : Subgroup H₀)
    (δ : H₀ → ℂ) (d : H₀ → ℤ) (eig : Finset H₀ → ℂ → Prop) (R : Finset H) (e : ℂ) : Prop :=
  (∀ y : H, ∃ p : par H u, ∃ a∈K, y=p.val*a) ∧
  (∃ b, Reps K b R) ∧
  ∃ (φ : H → ℂ) (d' : H → ℤ), (∑ y∈R, φ y) = e ∧
  ∀ (F : H → ℤ → ℂ) (f : H₀ → ℤ → ℂ),
    (∀ x k, k∈K₀ → f (x*k) = f x) →
    (∀ S e, eig S e → ∀ j, (∑ z∈S, f z j) = e * f 1 j) →
    (∀ p : par H u, ∀ a∈K, ∀ i, F (p.val*a) i = δ (proj hc p) * f (proj hc p) (i-d (proj hc p))) →
    ∀ i, (∑ y∈R, F y i) = ∑ y∈R, φ y * f 1 (i-d' y)

lemma weight_split (ι : k ≃+* ℂ) (z : Fin r → kˣ) {Q : ℂ} (hQ : Q ≠ 0)
    {P P₀ : Finset (Lattice r × Lattice r)} (hp : P₀ ⊆ P) (e : Lattice r) :
    weight ι z Q P e =
      Q ^ (-(∑ d∈P \ P₀, pairing d.1 e)) * weight ι z Q P₀ e := by
  have he := Finset.sum_sdiff hp (f := fun d => pairing d.1 e)
  unfold SatakeSection.weight
  change (∏ i, ι (z i).val ^ e i) * Q ^ (-(∑ d∈P, pairing d.1 e)) = _
  rw [←he,neg_add,zpow_add₀ hQ,mul_left_comm]
  rfl

set_option maxHeartbeats 800000 in
theorem eigen (hc : Cut H H₀ u) {O : ValuationSubring E}
    (hk : Integral K O) (hk₀ : Integral K₀ O)
    (δ : H₀ → ℂ) (d : H₀ → ℤ) (hδ : KBi K₀ δ) (hd : KBi K₀ d)
    {w : Fin n → Lattice r} {h : Lattice r}
    (ι : k ≃+* ℂ) (z : Fin r → kˣ) {Q : ℂ} (hQ : Q ≠ 0)
    {P P₀ : Finset (Lattice r × Lattice r)} (hp : P₀ ⊆ P)
    {t : E} (ht : t ≠ 0)
    (hup : ∀ b e, Upper t w h b e → b ∈ par H u)
    (hδe : ∀ b e, Upper t w h b e → δ b = Q ^ (-(∑ d∈P \ P₀, pairing d.1 e)))
    (iw : ∀ x : H, ∃ b e, Upper t w h b e ∧ ∃ a∈K, x=b*a)
    (iw₀ : ∀ x : H₀, ∃ b e, Upper t w h b e ∧ ∃ a∈K₀, x=b*a)
    (φ : H → ℂ) (φ₀ : H₀ → ℂ)
    (hφ : ∀ b e, Upper t w h b e → ∀ a∈K, φ (b*a) = weight ι z Q P e)
    (hφ₀ : ∀ b e, Upper t w h b e → ∀ a∈K₀, φ₀ (b*a) = weight ι z Q P₀ e)
    {eig : Finset H₀ → ℂ → Prop}
    (heig : ∀ a, (∃ S, Reps K₀ a S) ∧ ∀ S, Reps K₀ a S → eig S (∑ z∈S, φ₀ z))
    {b : H} {R : Finset H} (hr : Reps K b R) :
    Induced hc K K₀ δ d eig R (∑ y∈R, φ y) := by
  have pick (y : H) : ∃ p : par H u, ∃ a∈K, y=p.val*a ∧ ∃ e, Upper t w h p.val e := by
    obtain ⟨b,e,hb,a,ha,hy⟩ := iw y
    exact ⟨⟨b,hup b e hb⟩,a,ha,hy,e,hb⟩
  choose p a ha hy he using pick
  have hm : Push K K₀ (fun y => proj hc (p y)) := by
    refine push_proj (proj hc) (inc hc) (proj_mem hc hk hk₀) (inc_mem hc hk hk₀) (proj_inc hc) ?_
    intro y
    have heq : (p y).val⁻¹*y = a y := (inv_mul_eq_iff_eq_mul).mpr (hy y)
    rw [heq]
    exact ha y
  have hnorm (y : H) : φ y = δ (proj hc (p y)) * φ₀ (proj hc (p y)) := by
    obtain ⟨e,hb⟩ := he y
    have hl := proj_upper hc hb
    have hl' := hφ₀ _ _ hl 1 K₀.one_mem
    rw [mul_one] at hl'
    exact ((congrArg φ (hy y)).trans (hφ _ _ hb _ (ha y))).trans
      ((weight_split ι z hQ hp e).trans (by rw [hδe _ e hl,hl']))
  refine ⟨fun y => ⟨p y,a y,ha y,hy y⟩,⟨b,hr⟩,φ,fun y => d (proj hc (p y)),rfl,?_⟩
  intro F f hf hfe hs i
  have hright := (normalized ι z hQ P₀ ht iw₀ φ₀ hφ₀).2.1
  have eq := hm.eigen hr δ d φ₀ hδ hd hright (fun a => (heig a).1) f hf
    (fun b S hS => hfe S _ ((heig b).2 S hS)) i
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (eq.trans ?_)
  · exact (congrArg (fun x => F x i) (hy y)).trans (hs _ _ (ha y) i)
  exact Finset.sum_congr rfl fun y _ => congrArg (fun x => x * f 1 (i-d (proj hc (p y))))
    (hnorm y).symm

end
end EisSat
end

section
namespace EisSat
noncomputable section
open ResearchSupport.Defs.Ramanujan USieg Filter RestrictedProduct SatakeSection
open scoped Classical

def coeff {A : Type} (h : A → ℤ) (S : A → ℂ) (x : A) (i : ℤ) :=
  if h x = i then S x else 0

section
variable {F : Type} [Field F] {n : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H H₀ : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K J : ∀ v, Subgroup ↥(H v)} {K₀ : ∀ v, Subgroup ↥(H₀ v)}
    {u : Fin n → ℤ} {v : Place F}
    {h : Ad K → ℤ} {S : Ad K → ℂ}
    {f : Ad K₀ → ℂ} {Δ : Ad K₀ →* ℂ} {δ : H₀ v →* ℂ}

def localF (K₀ : ∀ v, Subgroup ↥(H₀ v)) (v : Place F) (f : Ad K₀ → ℂ)
    (m : Ad K₀) (a : ℂ) (d : ℤ) (y : H₀ v) (j : ℤ) :=
  if d = j then a * f (m * mulSingle K₀ v y) else 0

lemma localF_right (hf : ∀ a∈K₀ v, ∀ x, f (x * mulSingle K₀ v a) = f x)
    (m : Ad K₀) (a : ℂ) (d : ℤ) :
    ∀ x k, k∈K₀ v → localF K₀ v f m a d (x*k) = localF K₀ v f m a d x := by
  intro x k hk
  funext i
  unfold localF
  rw [mulSingle_mul,←mul_assoc,hf k hk]

lemma localF_eigen (v : Place F) (f : Ad K₀ → ℂ) (m : Ad K₀) (a : ℂ) (d : ℤ) :
    ∀ R e, leviEig K₀ f v R e → ∀ j,
      (∑ z∈R, localF K₀ v f m a d z j) = e * localF K₀ v f m a d 1 j := by
  intro R e he j
  by_cases h : d = j
  · have hv := congrFun he m
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hv
    simp only [localF,h,ite_true,mulSingle_one,mul_one,←Finset.mul_sum,hv]
    ring
  simp only [localF,ite_eq_right h,Finset.sum_const_zero,mul_zero]

variable (hc : ∀ v, Cut (H v) (H₀ v) u)
    (hk : ∀ v, Integral (K v) (TMA.O (V v)))
    (hk₀ : ∀ v, Integral (K₀ v) (TMA.O (V v)))
    (hp : ∀ a∈fullPar K u, ∀ x, h (a*x) = h a + h x)
    (hs : ∀ p : fullPar K u, S p.val = Δ (fullProj hc hk hk₀ p) * f (fullProj hc hk hk₀ p))

include hp hs in
set_option maxHeartbeats 950000 in
lemma coeff_par (p : ℕ) [Fact p.Prime] [CharP F p]
    (hδ : ∀ y, Δ (mulSingle K₀ v y) = δ y)
    (hj : ∀ a∈K v, ∀ x i, coeff h S (x * mulSingle K v a) i = coeff h S x i)
    (b : fullPar K u) (y : par (H v) u) (a : H v) (ha : a∈K v) (i : ℤ) :
    coeff h S (b.val * mulSingle K v (y.val*a)) i =
    δ (proj (hc v) y) *
      localF K₀ v f (fullProj hc hk hk₀ b) (Δ (fullProj hc hk hk₀ b)) (h b.val)
        (proj (hc v) y) (i - shift hc K h v (proj (hc v) y)) := by
  rw [mulSingle_mul,←mul_assoc,hj a ha]
  let z := singlePar K v y
  change coeff h S (b.val*z.val) i = _
  have h₁ : h (b.val*z.val) = h b.val + shift hc K h v (proj (hc v) y) :=
    (hp b.val b.property z.val).trans (congrArg (h b.val + ·) (shift_proj hc hp p v y))
  have h₂ : S (b.val*z.val) = Δ (fullProj hc hk hk₀ b) * δ (proj (hc v) y) *
      f (fullProj hc hk hk₀ b * mulSingle K₀ v (proj (hc v) y)) := by
    change S (b*z).val = _
    rw [hs,map_mul (fullProj hc hk hk₀),show z = singlePar K v y from rfl,fullProj_single,map_mul Δ,hδ]
  unfold coeff localF
  simp only [h₁,h₂,eq_sub_iff_add_eq]
  split <;> ring

def HeckeCoeff (K : ∀ v, Subgroup ↥(H v)) (h : Ad K → ℤ) (S : Ad K → ℂ)
    (v : Place F) (R : Finset (H v)) (e : ℂ) : Prop :=
  ∃ (φ : H v → ℂ) (d' : H v → ℤ), (∑ y∈R, φ y) = e ∧
    ∀ x i, (∑ y∈R, coeff h S (x * mulSingle K v y) i) = ∑ y∈R, φ y * coeff h S x (i - d' y)

include hp hs in
set_option maxHeartbeats 850000 in
theorem coeff_equation (p : ℕ) [Fact p.Prime] [CharP F p]
    (hδ : ∀ y, Δ (mulSingle K₀ v y) = δ y)
    (hf : ∀ a∈K₀ v, ∀ x, f (x * mulSingle K₀ v a) = f x)
    (hj : J v = K v)
    (hr : ∀ y∈levelBox K J, ∀ x, S (x*y) = S x)
    (hh : ∀ y∈levelBox K J, ∀ x, h (x*y) = h x)
    (hz : ∀ x, ¬Cell (fullPar K u) (levelBox K J) x → S x = 0)
    {R : Finset (H v)} {e : ℂ}
    (he : Induced (hc v) (K v) (K₀ v) δ (shift hc K h v) (leviEig K₀ f v) R e) :
    HeckeCoeff K h S v R e := by
  obtain ⟨hiw,⟨z,hz'⟩,φ,d,hφ,hlev⟩ := he
  let s := mulSingleMonoidHom K v
  have hmem (a : H v) (ha : a ∈ K v) : s a ∈ levelBox K J :=
    in_levelBox (show a ∈ J v from hj.symm ▸ ha)
  have hright (x y : Ad K) (hy : y∈levelBox K J) : coeff h S (x*y) = coeff h S x := by
    funext i
    rw [coeff,coeff,hr y hy,hh y hy]
  have hcell (y : H v) : Cell (fullPar K u) (levelBox K J) (s y) := by
    obtain ⟨y,a,ha,rfl⟩ := hiw y
    exact ⟨singlePar K v y,s a,hmem a ha,map_mul s y.val a⟩
  refine ⟨φ,d,hφ,from_par (splitPlace hj) hmem hcell hz' _ hright ?_ φ d ?_⟩
  · intro x hx i
    simp [coeff,hz _ hx]
  intro b i
  let m := fullProj hc hk hk₀ b
  let f' := localF K₀ v f m (Δ m) (h b.val)
  have h1 (j : ℤ) : f' 1 j = coeff h S b.val j := by
    simp only [f',localF,mulSingle_one,mul_one,coeff,hs,m]
  have hsec := coeff_par hc hk hk₀ hp hs p hδ
    (fun a ha x i => congrFun (hright x _ (hmem a ha)) i) b
  have ht := hlev (fun y => coeff h S (b.val * mulSingle K v y)) f'
    (localF_right hf m (Δ m) (h b.val)) (localF_eigen v f m (Δ m) (h b.val)) hsec i
  exact ht.trans (Finset.sum_congr rfl (fun y _ => congrArg (φ y * ·) (h1 _)))

end
end
end EisSat
end

section
namespace EisSat
noncomputable section
open LiuWeyl.WY SatakeData
variable {n r : ℕ} {F k : Type} [Field F] [Field k]
    {τ : TMA.G F →* Equiv.Perm (Fin n)} {L L₀ : Subgroup (M k n)ˣ}
    {g : TMA.G F} {u : Fin n → Lattice r} {z : Fin r → kˣ}
    {ρ : TMA.G F → L} {ψ : TMA.G F → L₀}

lemma act_mul (τ : TMA.G F →* Equiv.Perm (Fin n)) (g : TMA.G F) (x y : M k n) :
    act τ g (x*y) = act τ g x * act τ g y := SatakeLeading.rot_mul _ _ _

lemma act_one (τ : TMA.G F →* Equiv.Perm (Fin n)) (g : TMA.G F) :
    act τ g (1 : M k n) = 1 := SatakeLeading.rot_one _

lemma parameter_lift (hL : L₀ ≤ L) {a : L}
    (he : (ψ g).val.val = a.val.val * (ρ g).val.val * act τ g a.val.inv)
    (hp : parameter u τ L₀ ψ g z) : parameter u τ L ρ g z := by
  obtain ⟨b,c,hc,hs,hr⟩ := hp
  let A := a.val
  let s := b.val.val * tor u z * act τ g b.val.inv
  let p := a⁻¹ * (Subgroup.inclusion hL b)
  let q := a⁻¹ * (Subgroup.inclusion hL c) * a
  have ep : p.val.val * tor u z * act τ g p.val.inv = A.inv*s*act τ g A.val := by
    change A.inv * b.val.val * tor u z * act τ g (b.val.inv * A.val) = _
    simp only [s,act_mul,mul_assoc]
  have eq : q.val.val = A.inv*c.val.val*A.val := rfl
  have inv (x : M k n) : A.val*(A.inv*x) = x := by rw [←mul_assoc,A.val_inv,one_mul]
  have inv' (x : M k n) : act τ g A.val*(act τ g A.inv*x) = x := by
    rw [←mul_assoc,←act_mul,A.val_inv,act_one,one_mul]
  have hq : (q.val.val - 1)^n = 0 := by
    have h : q.val.val - 1 = A.inv * (c.val.val - 1) * A.val := by
      rw [eq,mul_sub,sub_mul,mul_one,A.inv_val]
    rw [h]
    have h' := Units.conj_pow A⁻¹ (c.val.val - 1) n
    rw [inv_inv,hc,mul_zero,zero_mul] at h'
    exact h'
  have ev : q.val.val * (A.inv*s*act τ g A.val) =
      A.inv*(c.val.val*s)*act τ g A.val := by
    rw [eq]
    simp only [mul_assoc,inv]
  refine ⟨p,q,hq,?_,?_⟩
  · change c.val.val * s = s * act τ g c.val.val at hs
    rw [ep,ev,hs,eq]
    simp only [act_mul,mul_assoc,inv']
  rw [ep,ev,←show (ψ g).val.val = c.val.val*s from hr,he]
  change (ρ g).val.val =
      A.inv*(A.val*(ρ g).val.val * act τ g A.inv)*act τ g A.val
  rw [mul_assoc,mul_assoc,←act_mul,A.inv_val,act_one,mul_one,←mul_assoc,A.inv_val,one_mul]

end
end EisSat
end

section
namespace EisSat
noncomputable section
open LiuWeyl.WY SatakeData SatakeData.Cartan SatakeSection ResearchSupport.Defs.Ramanujan
open Conjectures.LanglandsBridges
variable {n r : ℕ} {F k : Type} [Field F] [Field k]

def simple (D : Finset (Lattice r × Lattice r)) (h : Lattice r) (d : Lattice r × Lattice r) : Prop :=
  d ∈ pos D h ∧ ∀ a∈pos D h, ∀ b∈pos D h, d.1 ≠ a.1+b.1

set_option maxHeartbeats 2500000 in
theorem transfer (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] [IsAlgClosed k]
    (ι : k ≃+* ℂ)
    {S : Set (MvPolynomial (Bi n) ℤ)} {w u : Fin n → Lattice r}
    {D D₀ : Finset (Lattice r × Lattice r)} {h c : Lattice r}
    {G : Subgroup (M (TMA.B F) n)ˣ} {L L₀ : Subgroup (M k n)ˣ}
    {V : Place F → ValuationSubring (TMA.B F)} {σ τ : TMA.G F →* Equiv.Perm (Fin n)}
    {ρ : TMA.G F → L} {ψ : TMA.G F → L₀} {a : L}
    {W : Set (TMA.G F)} {U : Set (Place F)}
    {H H₀ : ∀ v, Subgroup (M (TMA.E (V v)) n)ˣ}
    {K : ∀ v, Subgroup ↥(H v)} {K₀ : ∀ v, Subgroup ↥(H₀ v)}
    {eig : ∀ v, Finset (H₀ v) → ℂ → Prop}
    (hn : 0 < n) (hg : ∀ g, g ∈ G ↔ ICv.good S g)
    (hm : model G w D) (hm' : model L u (D.image Prod.swap))
    (hr : ∀ d∈D, pairing d.1 h ≠ 0)
    (ho : IsOpen (σ.ker : Set (TMA.G F))) (hf : ∀ g i, grade w h (σ g i) = grade w h i)
    (hdual : ∀ g : TMA.G F, (σ g=1 ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val = act τ g x.val) ∧
      (∀ i j, pairing (w (σ g i)) (u (τ g j)) = pairing (w i) (u j)) ∧
      ((∀ i, w (σ g i) = w i) → σ g=1))
    (hpL : ∀ d, simple D h d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pairing (w (σ g i)) d.2 = pairing (w i) d.2) → act τ g t = t)
    (hpG : ∀ d, simple D h d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pairing d.1 (u (τ g i)) = pairing d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j)
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val)
    (hi : ∀ v∈U, ∀ γ ∈ (V v).inertiaSubgroup F, σ γ.val = 1)
    (hl : USieg.Local S σ V H)
    (hk : ∀ v, Integral (K v) (TMA.O (V v))) (hk₀ : ∀ v, Integral (K₀ v) (TMA.O (V v)))
    (hL : L₀ ≤ L) (htwist : ∀ g∈W, (ψ g).val.val = a.val.val * (ρ g).val.val * act τ g a.val.inv)
    (hdom : Dominant D h c) (hsub : D₀ ⊆ D)
    (hc : ∀ v, Cut (H v) (H₀ v) (grade w c))
    (δ : ∀ v, H₀ v → ℂ) (d : ∀ v, H₀ v → ℤ)
    (hδ : ∀ v∈U, KBi (K₀ v) (δ v)) (hd : ∀ v∈U, KBi (K₀ v) (d v))
    (hδe : ∀ v∈U, ∀ t, unif (V v) t → ∀ b e, Upper t w h b e →
      δ v b = Q v ^ (-(∑ z∈pos D h \ pos D₀ h, pairing z.1 e)))
    (hs : sat ι w u h V τ W U H₀ K₀ L₀ ψ D₀ eig) :
    sat ι w u h V τ W U H K L ρ D
      (fun v => Induced (hc v) (K v) (K₀ v) (δ v) (d v) (eig v)) := by
  classical
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  intro v hv'
  have : IsDiscreteValuationRing v.val := v.property
  have : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  have hq : 0 < q v := Nat.card_pos
  have hQ : Q v ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  obtain ⟨hg',ht',hs⟩ := hs v hv'
  refine ⟨hg',ht',fun g hgfr => ⟨(hs g hgfr).1,fun t ht => ?_⟩⟩
  obtain ⟨iw₀,z,φ₀,hz,hφ₀,hreps₀⟩ := (hs g hgfr).2 t ht
  obtain ⟨_,_,hreps,_,_,hiw,_,hnorm⟩ :=
    V4UnramifiedCartanIwasawa p n r F k ι v.val S w u D h G L (V v) σ τ
      hn hg hm hm' hr ho hf hdual hpL hpG (hv v) (hi v hv')
      (H v) (K v) t (hl v) (hk v) ht.1 ht.2.1 ht.2.2
  have iw (x : H v) : ∃ b e, Upper t w h b e ∧ ∃ y∈K v, x=b*y := by
    obtain ⟨e,b,hb,hb'⟩ := (hiw x).exists
    exact ⟨b,e,hb,hb'⟩
  obtain ⟨φ,hφ⟩ := (hnorm z).exists
  have hp : pos D₀ h ⊆ pos D h := Finset.filter_subset_filter _ hsub
  have hup : ∀ b e, Upper t w h b e → b ∈ par (H v) (grade w c) :=
    fun b _ hb => upper_mem hg hm hr hdom (TMA.coeV (V v)) (((hl v) _).mp b.property).1 hb
  refine ⟨iw,z,φ,parameter_lift hL (htwist g.val (hs g hgfr).1) hz,hφ,fun b => ⟨hreps b,?_⟩⟩
  intro R hR
  exact eigen (hc v) (hk v) (hk₀ v) (δ v) (d v) (hδ _ hv') (hd _ hv') ι z hQ hp ht.2.1
    hup (hδe v hv' t ht) iw iw₀ φ φ₀ hφ hφ₀ hreps₀ hR

end
end EisSat
end

section
namespace EisSat
noncomputable section
open LiuWeyl.WY SatakeData SatakeSection ResearchSupport.Defs.Ramanujan
variable {n r : ℕ} {F k : Type} [Field F] [Field k]
    {ι : k ≃+* ℂ} {w u : Fin n → Lattice r} {h : Lattice r}
    {V : Place F → ValuationSubring (TMA.B F)} {τ : TMA.G F →* Equiv.Perm (Fin n)}
    {W : Set (TMA.G F)} {U : Set (Place F)}
    {H H₀ : ∀ v, Subgroup (M (TMA.E (V v)) n)ˣ}
    {K : ∀ v, Subgroup ↥(H v)} {K₀ : ∀ v, Subgroup ↥(H₀ v)}
    {L : Subgroup (M k n)ˣ} {ρ : TMA.G F → L} {D : Finset (Lattice r × Lattice r)}

theorem sat.mono {e e' : ∀ v, Finset (H v) → ℂ → Prop}
    (hs : sat ι w u h V τ W U H K L ρ D e)
    (he : ∀ v∈U, ∀ R a, e v R a → e' v R a) :
    sat ι w u h V τ W U H K L ρ D e' := by
  intro v hv
  obtain ⟨hf,ht,hg⟩ := hs v hv
  refine ⟨hf,ht,fun g hg' => ⟨(hg g hg').1, fun t ht' => ?_⟩⟩
  obtain ⟨hi,z,φ,hz,hφ,hr⟩ := (hg g hg').2 t ht'
  exact ⟨hi,z,φ,hz,hφ,fun b => ⟨(hr b).1,fun R hR => he v hv R _ ((hr b).2 R hR)⟩⟩

theorem sat.goodPK {l : Fin n → ℤ} {hc : ∀ v, Cut (H v) (H₀ v) l}
    {δ : ∀ v, H₀ v → ℂ} {d : ∀ v, H₀ v → ℤ}
    {e : ∀ v, Finset (H₀ v) → ℂ → Prop}
    (hs : sat ι w u h V τ W U H K L ρ D
      (fun v => Induced (hc v) (K v) (K₀ v) (δ v) (d v) (e v))) :
    ∀ v∈U, ∀ y : H v, ∃ p : par (H v) l, ∃ a∈K v, y=p.val*a := by
  intro v hv
  obtain ⟨⟨g,hg⟩,⟨t,ht⟩,hr⟩ := hs v hv
  obtain ⟨_,_,_,_,_,hrep⟩ := (hr g hg).2 t ht
  exact ((hrep 1).2 _ (reps_one _)).1

end
end EisSat
end

section
namespace EisSat
noncomputable section
open ResearchSupport.Defs.Ramanujan USieg Filter RestrictedProduct SatakeSection
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}
    {σ : TMA.G F →* Equiv.Perm (Fin n)}
    {V : Place F → ValuationSubring (TMA.B F)}
    {H H₀ : ∀ v, Subgroup (TMA.U (Fin n) (TMA.E (V v)))}
    {K : ∀ v, Subgroup ↥(H v)} {K₀ : ∀ v, Subgroup ↥(H₀ v)}
    {u : Fin n → ℤ} {U : Set (Place F)}

/- Extend the cuspidal vector by zero away from the open section P J.
The good part of J is the complete product over U. Its spherical equations
are identities of indexed coefficients, before summing over rational flags. -/
set_option maxHeartbeats 1200000 in
theorem section_exists (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    (hc : ∀ v, Cut (H v) (H₀ v) u) (hk : ∀ v, Integral (K v) (TMA.O (V v)))
    (hk₀ : ∀ v, Integral (K₀ v) (TMA.O (V v)))
    (hK : ∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v)))
    (hu : Uᶜ.Finite) (hfix : ∀ g i, u (σ g i) = u i)
    (Q : Subgroup (Ad K)) (hQ : ∀ a∈Q, rationalAd σ a)
    (h : Ad K → ℤ) (hp : ∀ a∈fullPar K u, ∀ x, h (a*x) = h a + h x)
    (hr : ∀ x a : Ad K, (∀ v, a v ∈ K v) → h (x*a) = h x)
    (δ : ∀ v, H₀ v →* ℂ) (Δ : Ad K₀ →* ℂ)
    (hΔ : ∀ a : Ad K₀, (∀ v, a v∈K₀ v) → Δ a = 1)
    (hΔq : ∀ a : Ad K₀, rationalAd σ a → Δ a = 1)
    (hΔs : ∀ v x, Δ (mulSingle K₀ v x) = δ v x)
    (f₀ : Ad K₀ → ℂ)
    (hrat : ∀ a : Ad K₀, rationalAd σ a → ∀ x, f₀ (a*x) = f₀ x)
    (hgood : ∀ a : Ad K₀, (∀ v∈U, a v∈K₀ v) → (∀ v∉U, a v=1) → ∀ x, f₀ (x*a) = f₀ x)
    (hsmooth : IsLocallyConstant (fun a x => f₀ (x*a))) :
    ∃ (J : Subgroup (Ad K)) (S : Ad K → ℂ), IsOpen (J : Set (Ad K)) ∧
      (∀ a∈J, ∀ v, a v ∈ K v) ∧
      (∀ a : Ad K, (∀ v∈U, a v∈K v) → (∀ v∉U, a v=1) → a∈J) ∧
      (∀ a∈Q ⊓ fullPar K u, ∀ x, S (a*x) = S x) ∧
      (∀ a∈J, ∀ x, S (x*a) = S x) ∧
      (∀ m, S (fullInc hc hk hk₀ m).val = Δ m * f₀ m) ∧
      ∀ v∈U, ∀ R e, Induced (hc v) (K v) (K₀ v) (δ v) (shift hc K h v)
        (leviEig K₀ f₀ v) R e → HeckeCoeff K h S v R e := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  obtain ⟨J,hj,he,ho,hproj⟩ := open_level hc hk hk₀ hK hu (fixRight f₀)
    (fixRight_open _ hsmooth) hgood
  have hj' (a : fullPar K u) (ha : a.val ∈ levelBox K J) :
      Δ (fullProj hc hk hk₀ a) = 1 ∧ fullProj hc hk hk₀ a ∈ fixRight f₀ := by
    refine ⟨hΔ _ (fun v => ?_),hproj a ha⟩
    exact proj_mem (hc v) (hk v) (hk₀ v) (atPar v a) (hj v (ha v))
  have hq' (a : fullPar K u) (ha : a.val ∈ Q) :
      Δ (fullProj hc hk hk₀ a) = 1 ∧ ∀ x, f₀ (fullProj hc hk hk₀ a*x) = f₀ x := by
    have h := fullProj_rat hc hk hk₀ hfix a (hQ _ ha)
    exact ⟨hΔq _ h,hrat _ h⟩
  obtain ⟨S,hl,hjS,hs,hz⟩ := extend_section (fullPar K u) (levelBox K J) Q
    (fullProj hc hk hk₀) Δ f₀ hj' hq'
  refine ⟨levelBox K J,S,levelBox_open hu (fun v => (hK v).1) hj he ho,fun _ ha v => hj v (ha v),?_,hl,hjS,?_,?_⟩
  · intro a h₁ h₂ v
    by_cases hv : v∈U
    · rw [he v hv]
      exact h₁ v hv
    rw [h₂ v hv]
    exact (J v).one_mem
  · intro m
    rw [hs,fullProj_inc]
  intro v hv R e hi
  refine coeff_equation hc hk hk₀ hp hs p (hΔs v) ?_ (he v hv) hjS ?_ hz hi
  · intro a ha
    have h := single_good K₀ hv ha
    exact hgood _ h.1 h.2
  exact fun a ha x => hr x a (fun v => hj v (ha v))

end
end EisSat
end
