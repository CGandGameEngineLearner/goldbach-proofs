import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M01PoincareDescent

/-!
Isolated port part 2/5 (19 upstream modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareDescent

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.Seed.DNorm ===
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Norms of divisors and indices of lattices. -/

variable {K : Type} [Field K] [NumberField K]

namespace D

open scoped nonZeroDivisors

def norm (I : D K) : ℚ := FractionalIdeal.absNorm I.fi.val

lemma norm_pos (I : D K) : 0 < I.norm :=
  lt_of_le_of_ne' (FractionalIdeal.absNorm_nonneg _)
    (fun h ↦ I.fi.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h))

lemma norm_ne (I : D K) : I.norm ≠ 0 := I.norm_pos.ne'

@[simp] lemma norm_zero : (0 : D K).norm = 1 := by simp [D.norm]

lemma norm_add (I J : D K) : D.norm (I+J) = I.norm * J.norm := by
  simp [D.norm,fi_add]

lemma norm_neg (I : D K) : D.norm (-I) = I.norm⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← norm_add,neg_add_cancel,norm_zero])

lemma norm_sub (I J : D K) : D.norm (I-J) = I.norm / J.norm := by
  rw [sub_eq_add_neg,norm_add,norm_neg,div_eq_mul_inv]

lemma norm_atom (v : V K) : v.atom.norm = v.q := by
  rw [D.norm,fi_atom]
  exact FractionalIdeal.coeIdeal_absNorm ..

lemma norm_divisor (x : Kˣ) :
    (divisor (x : K)).norm = |Algebra.norm ℚ (x : K)| := by
  rw [D.norm,fi_divisor]
  exact FractionalIdeal.absNorm_span_singleton ..

lemma rel_base {I : D K} (hI : 0 ≤ I) :
    (I.lat.relIndex (lat 0) : ℚ) = I.norm := by
  let f := (algebraMap (𝓞 K) K).toAddMonoidHom
  obtain ⟨P,h⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (show I.fi.val ≤ 1 from fi_int hI)
  have hc : I.lat.comap f = P.toAddSubgroup := by
    ext y
    change (y : K) ∈ I.fi.val ↔ y ∈ P
    rw [← h,FractionalIdeal.mem_coeIdeal]
    refine ⟨?_, fun h ↦ ⟨y,h,rfl⟩⟩
    rintro ⟨z,hz,e⟩
    rwa [← Subtype.ext e]
  have hm : (0 : D K).lat = AddSubgroup.map f ⊤ := by
    ext x; simp only [lat_zero, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and]; rfl
  rw [hm, ← AddSubgroup.relIndex_comap,hc,AddSubgroup.relIndex_top_right,
    D.norm,← h,FractionalIdeal.coeIdeal_absNorm]
  exact congrArg (Nat.cast : ℕ → ℚ) (Ideal.absNorm_eq_index P).symm

lemma scale (I : D K) (x : Kˣ) :
    I.lat.map (AddMonoidHom.mulLeft (x : K)) = lat (divisor (x : K) + I) := by
  ext y
  refine ⟨?_,fun h ↦ ?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact mul_lat ((lat_iff x.ne_zero).mpr le_rfl) hz
  have := mul_lat ((lat_iff (inv_ne_zero x.ne_zero)).mpr le_rfl) h
  rw [divisor_inv, neg_add_cancel_left] at this
  exact ⟨_,this,mul_inv_cancel_left₀ x.ne_zero y⟩

lemma rel_add (J : D K) {I : D K} (h : 0 ≤ I) :
    ((lat (J+I)).relIndex J.lat : ℚ) = I.norm := by
  obtain ⟨x,hx,-⟩ := hit (-J) ∅
  rw [← AddSubgroup.relIndex_map_map_of_injective (f := AddMonoidHom.mulLeft (x : K))
    _ _ (mul_right_injective₀ x.ne_zero), scale, scale, ← add_assoc]
  set S := divisor (x : K) + J
  have hs : 0 ≤ S := neg_le_iff_add_nonneg.mp hx
  apply mul_right_cancel₀ S.norm_ne
  conv => rhs; rw [mul_comm, ← norm_add]
  rw [← rel_base hs,← Nat.cast_mul,
    AddSubgroup.relIndex_mul_relIndex _ _ _ (lat_le.mpr (le_add_of_nonneg_right h))
      (lat_le.mpr hs), rel_base (add_nonneg hs h)]

/-- Norm of effective divisors as natural number. -/
def size (I : D K) := I.lat.relIndex (lat 0)

lemma cast_size {I : D K} (h : 0 ≤ I) : (I.size : ℚ) = I.norm := rel_base h

lemma size_pos {I : D K} (h : 0 ≤ I) : 0 < I.size :=
  Nat.cast_pos (α := ℚ) |>.mp (by rw [cast_size h]; exact I.norm_pos)

@[simp] lemma size_zero : (0 : D K).size = 1 :=
  Nat.cast_injective (R := ℚ) (by rw [cast_size le_rfl,norm_zero,Nat.cast_one])

lemma size_add {I J : D K} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    size (I+J) = I.size * J.size :=
  Nat.cast_injective (R := ℚ) (by
    rw [cast_size (add_nonneg hi hj),norm_add,Nat.cast_mul,cast_size hi,cast_size hj])

lemma size_atom (v : V K) : v.atom.size = v.q :=
  Nat.cast_injective (R := ℚ) (by rw [cast_size v.atom_nn,norm_atom])

section
variable (J : D K) {F : D K}

def cellEq (h : 0 ≤ F) :
    Fin F.size ≃ (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat) := by
  have hc : Nat.card (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat) = F.size :=
    Nat.cast_injective (R := ℚ) ((rel_add J h).trans (cast_size h).symm)
  have := Nat.finite_of_card_ne_zero (hc.trans_ne (size_pos h).ne')
  exact (Finite.equivFinOfCardEq hc).symm

def rep (h : 0 ≤ F) (i : Fin F.size) : K := (J.cellEq h i).out.val

lemma rep_mem (h : 0 ≤ F) (i : Fin F.size) : J.rep h i ∈ J.lat :=
  (J.cellEq h i).out.prop

lemma rep_cover (h : 0 ≤ F) {x : K} (hx : x ∈ J.lat) :
    ∃ i, x - J.rep h i ∈ lat (J+F) := by
  let y : J.lat := ⟨x,hx⟩
  obtain ⟨i,e⟩ := (J.cellEq h).surjective (y : J.lat ⧸ _)
  have H := QuotientAddGroup.eq_iff_sub_mem.mp
    (e.symm.trans (Quotient.out_eq _).symm)
  exact ⟨i,H⟩

lemma rep_sep (h : 0 ≤ F) {i j : Fin F.size}
    (he : J.rep h i - J.rep h j ∈ lat (J+F)) : i = j := by
  apply (J.cellEq h).injective
  refine (Quotient.out_eq _).symm.trans (Eq.trans ?_ (Quotient.out_eq _))
  exact QuotientAddGroup.eq_iff_sub_mem.mpr he

lemma sum_rep {A α : Type*} [AddCommMonoid A] [Fintype α] (h : 0 ≤ F) (f : K → A)
    (periodic : ∀ x ∈ J.lat, ∀ y ∈ J.lat, x-y ∈ lat (J+F) → f x = f y)
    (r : α → K) (ca : Fintype.card α = F.size)
    (mem : ∀ i, r i ∈ J.lat) (sep : ∀ i j, r i - r j ∈ lat (J+F) → i = j) :
    ∑ i, f (J.rep h i) = ∑ j, f (r j) := by
  choose g hg using fun i ↦ J.rep_cover h (mem i)
  have inj : Function.Injective g := by
    intro i j e
    have := sub_mem (hg i) (hg j)
    rw [e, sub_sub_sub_cancel_right] at this
    exact sep i j this
  exact (Fintype.sum_equiv (Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simpa⟩)) _ _
    (fun i ↦ periodic _ (mem i) _ (J.rep_mem ..) (hg i))).symm

def repEquiv (h : 0 ≤ F) :
    Fin F.size × lat (J+F) ≃ J.lat :=
  Equiv.ofBijective
    (fun p ↦ ⟨J.rep h p.1 + p.2.val, add_mem (J.rep_mem h _)
      (lat_le.mpr (le_add_of_nonneg_right h) p.2.prop)⟩)
    (by
      constructor
      · rintro ⟨i,x⟩ ⟨j,y⟩ e
        have e : J.rep h i + x.val = J.rep h j + y.val := congrArg Subtype.val e
        have : i = j := J.rep_sep h (by
          rw [show J.rep h i - J.rep h j = y.val-x.val by
            rw [sub_eq_sub_iff_add_eq_add,e,add_comm]]
          exact sub_mem y.prop x.prop)
        subst j
        have := Subtype.ext (add_left_cancel e)
        rw [this]
      · intro x
        obtain ⟨i,hi⟩ := J.rep_cover h x.prop
        exact ⟨(i,⟨_,hi⟩), Subtype.ext (add_sub_cancel ..)⟩)

lemma repEquiv_val (h : 0 ≤ F) (i : Fin F.size) (x : lat (J+F)) :
    (J.repEquiv h (i,x)).val = J.rep h i + x.val := rfl

end
end D
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
-- === END OAI.NumberTheory.RankCircuits.XL.Seed.DNorm ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Forms ===
section
/-! # Forms on a projective algebraic set -/

noncomputable section

namespace SAV.PV

open MvPolynomial hiding X

variable (X : PV) {d e : ℕ} {f g : X → ℂ}

/-- Coordinates on the i-th affine open. -/
def aff (x : X) (i j : X.ι) : ℂ := X.coord x j / X.coord x i

theorem exists_smul_normalized {ι : Type} [Fintype ι] [LinearOrder ι]
    {u : ι → ℂ} (hne : u ≠ 0) :
    ∃ (v : ι → ℂ) (c : ℂ), Normalized v ∧ u = c • v := by
  classical
  let s := Finset.univ.filter (fun i => u i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    exact hne (funext fun i => not_not.mp fun hi => h ⟨i, by simpa [s] using hi⟩)
  let i := s.min' hs
  have hi : u i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨(u i)⁻¹ • u, u i, ⟨i, inv_mul_cancel₀ hi, fun j hj => ?_⟩, ?_⟩
  · have h : u j = 0 := not_not.mp fun hj' => hj.not_ge (s.min'_le _ (by simp [s, hj']))
    simp [h]
  · exact (smul_inv_smul₀ hi _).symm

theorem cut_smul {u : X.ι → ℂ} (hne : u ≠ 0)
    (h : ∀ (d : ℕ) (P : MvPolynomial X.ι ℂ), P.IsHomogeneous d →
      (∀ x, P.eval (X.coord x) = 0) → P.eval u = 0) :

    ∃ (x : X) (c : ℂ), u = c • X.coord x := by
  obtain ⟨v,c,hv,rfl⟩ := exists_smul_normalized hne
  have hc : c ≠ 0 := by rintro rfl; exact hne (zero_smul ..)
  obtain ⟨x,rfl⟩ := X.cut hv fun d P hP hvan => by
    have he := h d P hP hvan
    rw [pv_mv_eval_smul hP] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc)
  exact ⟨x,c,rfl⟩

theorem ev_apply (p : MvPolynomial X.ι ℂ) (x : X) :
    X.ev p x = p.eval (X.coord x) := by
  rw [ev, AlgHom.pi_apply, aeval_eq_eval]

theorem ev_X (i : X.ι) : X.ev (MvPolynomial.X i) = X.var i :=
  funext fun x => by rw [ev_apply, eval_X]

theorem mem_forms :
    f ∈ X.forms d ↔ ∃ p : MvPolynomial X.ι ℂ, p.IsHomogeneous d ∧ X.ev p = f :=
  Submodule.mem_map

theorem ev_mem {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d) :
    X.ev p ∈ X.forms d :=
  X.mem_forms.mpr ⟨p,hp,rfl⟩

theorem var_mem (i : X.ι) : X.var i ∈ X.forms 1 :=
  X.mem_forms.mpr ⟨_, isHomogeneous_X ℂ i, X.ev_X i⟩

theorem forms_zero : X.forms 0 = 1 := by
  rw [forms, homogeneousSubmodule_zero, Submodule.map_one]

theorem forms_one : X.forms 1 = Submodule.span ℂ (Set.range X.var) := by
  rw [forms, homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg (fun v : X.ι → X → ℂ => Submodule.span ℂ (Set.range v)) (funext X.ev_X)

theorem const_mem (c : ℂ) : (fun _ => c) ∈ X.forms 0 := by
  rw [forms_zero]
  exact Submodule.mem_one.mpr ⟨c,rfl⟩

theorem one_mem : 1 ∈ X.forms 0 := X.const_mem 1

theorem forms_pow (n : ℕ) : X.forms 1 ^ n = X.forms n := by
  rw [forms, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl

theorem forms_mul (d e : ℕ) : X.forms d * X.forms e = X.forms (d + e) := by
  rw [← X.forms_pow d, ← X.forms_pow e, ← pow_add, X.forms_pow]

theorem mul_mem (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) :
    f * g ∈ X.forms (d + e) := by
  rw [← X.forms_mul]
  exact Submodule.mul_mem_mul hf hg

theorem pow_mem (hf : f ∈ X.forms d) (n : ℕ) : f ^ n ∈ X.forms (d * n) := by
  rw [← X.forms_pow, pow_mul, X.forms_pow]
  exact Submodule.pow_mem_pow _ hf n

instance (d : ℕ) : Module.Finite ℂ (X.forms d) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg ..).map _)
end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Forms ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Product ===
section
/-! # Segre product -/

noncomputable section

namespace SAV.PV

open MvPolynomial hiding X

variable (X Y : PV)

abbrev segre (z : X × Y) : Lex (X.ι × Y.ι) → ℂ :=
  fun i => X.coord z.1 (ofLex i).1 * Y.coord z.2 (ofLex i).2

theorem segre_top (z : X × Y) :
    X.segre Y z (toLex (X.lead z.1, Y.lead z.2)) = 1 ∧
    ∀ j < toLex (X.lead z.1, Y.lead z.2), X.segre Y z j = 0 := by
  refine ⟨by simp [segre], fun j h => ?_⟩
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex j)).mp h with h | h
  · exact mul_eq_zero_of_left (X.coord_before z.1 h) _
  · exact mul_eq_zero_of_right _ (Y.coord_before z.2 h.2)

theorem segre_inj : Function.Injective (X.segre Y) := by
  intro z w h
  have hz := X.segre_top Y z
  rw [h] at hz
  have hi := toLex.injective (Normalized.unique hz (X.segre_top Y w))
  obtain ⟨h1,h2⟩ := Prod.mk.inj hi
  refine Prod.ext (X.coord_injective (funext fun i => ?_)) (Y.coord_injective (funext fun j => ?_))
  · have e : Y.coord w.2 (Y.lead z.2) = 1 := h2 ▸ Y.coord_lead _
    simpa [segre,e] using congrFun h (toLex (i, Y.lead z.2))
  · have e : X.coord w.1 (X.lead z.1) = 1 := h1 ▸ X.coord_lead _
    simpa [segre,e] using congrFun h (toLex (X.lead z.1, j))


theorem segre_cut {u : Lex (X.ι × Y.ι) → ℂ} (h : Normalized u)
    (k : ∀ (d : ℕ) (P : MvPolynomial _ ℂ), P.IsHomogeneous d →
      (∀ z, P.eval (X.segre Y z) = 0) → P.eval u = 0) :
    ∃ z, X.segre Y z = u := by
  obtain ⟨ij,e,l⟩ := h
  let i := (ofLex ij).1
  let j := (ofLex ij).2
  let a (s : X.ι) := toLex (s,j)
  let b (t : Y.ι) := toLex (i,t)
  obtain ⟨x,hx⟩ : ∃ x, X.coord x = u ∘ a := by
    apply X.cut ⟨i,e,fun s h => l (a s)
      ((Prod.Lex.toLex_lt_toLex (y := (i,j))).mpr (.inl h))⟩
    intro d P hP vanish
    change P.eval (u ∘ a) = 0
    rw [← eval_rename]
    refine k d _ hP.rename_isHomogeneous fun z => ?_
    have e' : X.segre Y z ∘ a = Y.coord z.2 j • X.coord z.1 := funext fun _ => mul_comm _ _
    rw [eval_rename, e', pv_mv_eval_smul hP, vanish, mul_zero]
  obtain ⟨y,hy⟩ : ∃ y, Y.coord y = u ∘ b := by
    apply Y.cut ⟨j,e,fun t h => l (b t)
      ((Prod.Lex.toLex_lt_toLex (y := (i,j))).mpr (.inr ⟨rfl,h⟩))⟩
    intro d P hP vanish
    change P.eval (u ∘ b) = 0
    rw [← eval_rename]
    refine k d _ hP.rename_isHomogeneous fun z => ?_
    have e' : X.segre Y z ∘ b = X.coord z.1 i • Y.coord z.2 := rfl
    rw [eval_rename, e', pv_mv_eval_smul hP, vanish, mul_zero]
  refine ⟨(x,y), funext fun c => ?_⟩
  change X.coord x _ * Y.coord y _ = _
  rw [hx,hy]
  have hc := k _ _
    (((isHomogeneous_X ℂ (a (ofLex c).1)).mul (isHomogeneous_X ℂ (b (ofLex c).2))).sub
      ((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ ij))) (by
      intro z
      simp only [map_sub, map_mul, eval_X, sub_eq_zero]
      exact swap _ _ _ _)
  simpa [e, sub_eq_zero] using hc
where
  swap (a b c d : ℂ) : a * b * (c * d) = a * d * (c * b) := by ac_rfl

/-- Segre product. -/
abbrev prod : PV where
  pts := X × Y
  ι := Lex (X.ι × Y.ι)
  coord := X.segre Y
  coord_injective := X.segre_inj Y
  normalized z := ⟨_, X.segre_top Y z⟩
  cut := X.segre_cut Y

theorem prod_coord (z : X × Y) (i : X.ι) (j : Y.ι) :
    (X.prod Y).coord z (toLex (i,j)) = X.coord z.1 i * Y.coord z.2 j := rfl

theorem prod_lead (z : X × Y) :
    (X.prod Y).lead z = toLex (X.lead z.1, Y.lead z.2) :=
  Normalized.unique ((X.prod Y).normalized z).choose_spec (X.segre_top Y z)
end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Product ===

-- === BEGIN OAI.NumberTheory.ShaAV.Statement.H1 ===
section
/-!
# First Galois cohomology

The cohomology is used only in characteristic zero, so we work with algebraic
closures. We use the low-degree definition for discrete coefficients: locally
constant crossed homomorphisms modulo coboundaries. Compare
`ShaFiniteness.Statement` (elliptic curves).
-/


noncomputable section


namespace SAV

variable {k : Type} [Field k] (A : AbVar k)
variable {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]

section Continuity

open AlgebraicGeometry CategoryTheory Filter Topology

variable {X : Over (Spec (.of k))}

abbrev spec_singleton : Unique (spec k K).left :=
  inferInstanceAs (Unique (Spec (.of K)))

lemma point_in_patch (p : spec k K ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (i : spec k R ⟶ X) (f : R →ₐ[k] K),
      IsOpenImmersion i.left ∧ specMap f ≫ i = p := by
  letI : Unique (spec k K).left := spec_singleton
  obtain ⟨R, _, _, i, _, h⟩ := exists_spec_patch (X := X) (p.left default)
  obtain ⟨f, hf⟩ := lift_spec_patch i p (by
    rintro _ ⟨x, rfl⟩
    rwa [Unique.eq_default x])
  exact ⟨R, _, _, i, f, inferInstance, hf⟩

lemma eventually_apply_eq (τ : GK K) (x : AlgebraicClosure K) :
    ∀ᶠ σ : GK K in 𝓝 τ, σ x = τ x := by
  have : Tendsto (fun σ => τ⁻¹ * σ) (𝓝 τ) (𝓝 1) := by
    simpa using (continuous_id'.const_mul τ⁻¹).tendsto τ
  filter_upwards [this.eventually (eventually_fixed x)] with σ h
  exact calc
    σ x = (τ * (τ⁻¹ * σ)) x := by rw [mul_inv_cancel_left]
    _ = τ x := by rw [AlgEquiv.mul_apply, h]

/-- Points have open stabilizer by working in an affine neighborhood. -/
lemma spec_continuous_action [LocallyOfFiniteType X.hom] (p : spec k (AlgebraicClosure K) ⟶ X) :
    IsLocallyConstant (fun σ : GK K => specMap (galHom k σ) ≫ p) := by
  obtain ⟨R, _, _, i, f, _, rfl⟩ := point_in_patch p
  obtain ⟨S, hS⟩ := (finiteType_patch i).out
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ => ?_
  have h : ∀ᶠ σ : GK K in 𝓝 τ, ∀ x ∈ S, σ (f x) = τ (f x) :=
    (eventually_all_finset S).mpr fun _ _ => eventually_apply_eq τ _
  filter_upwards [h] with σ hσ
  have heq : (galHom k σ).comp f = (galHom k τ).comp f :=
    AlgHom.ext_of_adjoin_eq_top hS hσ
  rw [← Category.assoc, ← Category.assoc, ← specMap_comp, ← specMap_comp, heq]

end Continuity

namespace AbVar

/-- Natural Galois action on geometric points. -/
def act (σ : GK K) : A.Point (AlgebraicClosure K) →+ A.Point (AlgebraicClosure K) :=
  A.map (galHom k σ)

lemma act_one (P : A.Point (AlgebraicClosure K)) : A.act (1 : GK K) P = P := A.map_id P

lemma act_mul (σ τ : GK K) (P) : A.act (σ * τ) P = A.act σ (A.act τ P) :=
  A.map_comp (galHom k σ) (galHom k τ) P

lemma continuous_action (P : A.Point (AlgebraicClosure K)) :
    IsLocallyConstant (fun σ : GK K => A.act σ P) :=
  spec_continuous_action (X := A.sch) P

variable (K)

/-- Continuous crossed homomorphisms. -/
def Z : AddSubgroup (GK K → A.Point (AlgebraicClosure K)) where
  carrier := {z | IsLocallyConstant z ∧ ∀ σ τ, z (σ * τ) = z σ + A.act σ (z τ)}
  zero_mem' := ⟨.zero, by simp⟩; add_mem' ha hb := ⟨ha.1.add hb.1, fun σ τ => by
    simp only [Pi.add_apply, ha.2, hb.2, map_add]; abel⟩
  neg_mem' ha := ⟨ha.1.neg, fun σ τ => by
    simp only [Pi.neg_apply, ha.2, map_neg]; abel⟩

/-- Coboundary `σ ↦ σ P - P`. -/
def d : A.Point (AlgebraicClosure K) →+ A.Z K where
  toFun P := ⟨fun σ => A.act σ P - P, (A.continuous_action P).comp (· - P),
    fun σ τ => by beta_reduce; rw [act_mul, map_sub]; abel⟩
  map_zero' := Subtype.ext (funext fun σ => by
    change A.act σ 0 - 0 = 0
    rw [map_zero, sub_zero])
  map_add' P Q := Subtype.ext (funext fun σ => by
    change A.act σ (P + Q) - (P + Q) = (A.act σ P - P) + (A.act σ Q - Q)
    rw [map_add]; abel)

/-- First Galois cohomology, for an extension field `K` of `k` (characteristic zero). -/
abbrev H1 := (A.Z K) ⧸ (A.d K).range

/-- Class of a cocycle. -/
def mkClass : A.Z K →+ A.H1 K :=
  QuotientAddGroup.mk' _

variable {K}

lemma map_act (f : Lift k K L) (σ : GK L) (P) :
    A.map f.top (A.act (f.res σ) P) = A.act σ (A.map f.top P) := by
  have h : f.top.comp (galHom k (f.res σ)) = (galHom k σ).comp f.top :=
    AlgHom.ext (f.res_spec σ)
  rw [act, act, ← map_comp, ← map_comp, h]

/-- Restrict the cocycle and map the coefficients along `f.top`. -/
def resZ (f : Lift k K L) : A.Z K →+ A.Z L where
  toFun z := ⟨fun σ => A.map f.top (z.1 (f.res σ)),
    (z.2.1.comp_continuous f.continuous_res).comp _,
    fun σ τ => by beta_reduce; rw [map_mul, z.2.2, map_add, map_act]⟩
  map_zero' := Subtype.ext (funext fun _ => (A.map f.top).map_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => (A.map f.top).map_add _ _)

lemma resZ_d (f : Lift k K L) (P) :
    A.resZ f (A.d K P) = A.d L (A.map f.top P) := by
  apply Subtype.ext; funext σ
  change A.map f.top (A.act (f.res σ) P - P) = A.act σ (A.map f.top P) - A.map f.top P
  rw [map_sub, map_act]

/-- Restriction on cohomology. -/
def res (f : Lift k K L) : A.H1 K →+ A.H1 L :=
  QuotientAddGroup.map _ _ (A.resZ f) (by
    rintro _ ⟨P, rfl⟩
    exact ⟨_, (A.resZ_d f P).symm⟩)

end AbVar

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Statement.H1 ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Green.Number ===
section
/-!
# Ambient number fields
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open IntermediateField

variable {K L : Amb}

instance : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ _

instance [NumberField K] [NumberField L] : NumberField ↥(K ⊔ L) :=
  NumberField.of_module_finite ℚ _

instance [NumberField K] (f : ℂ →ₐ[ℚ] ℂ) : NumberField (K.map f) :=
  NumberField.of_module_finite ℚ _

instance {ι : Type*} [Finite ι] (K : ι → Amb) [∀ i, NumberField (K i)] :
    NumberField ↥(⨆ i, K i) :=
  NumberField.of_module_finite ℚ _

lemma numberField_mono [NumberField L] (h : K ≤ L) : NumberField K :=
  have : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective
  NumberField.of_module_finite ℚ _

lemma numberField_adjoin {s : Set ℂ} (hs : s.Finite) (h : ∀ x ∈ s, x ∈ alg) :
    NumberField (adjoin ℚ s) :=
  letI : Finite s := hs
  have : FiniteDimensional ℚ (adjoin ℚ s) :=
    finiteDimensional_adjoin (fun x hx => (mem_algebraicClosure_iff.mp (h x hx)).isIntegral)
  NumberField.of_module_finite ℚ _

lemma exists_numberField {x} (hx : x ∈ alg) : ∃ K : Amb, NumberField K ∧ x ∈ K :=
  ⟨_,numberField_adjoin (Set.finite_singleton x) (by simpa),mem_adjoin_simple_self _ _⟩

lemma le_alg (K : Amb) [NumberField K] : K ≤ alg :=
  le_algebraicClosure _ _ K

lemma mem_alg_of_finite_orbit {x} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g alg → g x ∈ s) : x ∈ alg := by
  have := isAlgebraic_of_finite_orbit hs h
  apply mem_algebraicClosure_iff.mpr
  by_contra h'
  exact Transcendental.algebraicClosure h' this

end OAI.NumberTheory.ShaFiniteness
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Green.Number ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Transport ===
section
/-!
# Transporting extensions of finite places
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Polynomial IntermediateField

variable {p : Nat.Primes}

lemma exists_coe_padicAlgCl {x : Cp p} (hx : IsAlgebraic ℚ_[p.val] x) :
    ∃ z : PadicAlgCl p.val, algebraMap _ _ z = x := by
  have h : x ∈ algebraicClosure (PadicAlgCl p.val) (Cp p) :=
    mem_algebraicClosure_iff.mpr (hx.tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure _ _)] at h
  exact h

open UniformSpace in
lemma cp_isometry {x y : Cp p} (hx : IsAlgebraic ℚ_[p.val] x) (h : IsConjRoot ℚ_[p.val] x y) :
    ∃ f : Cp p ≃+* Cp p, Isometry f ∧ f x = y := by
  have hy := (h.isIntegral_iff.mp hx.isIntegral).isAlgebraic
  obtain ⟨x,rfl⟩ := exists_coe_padicAlgCl hx
  obtain ⟨y,rfl⟩ := exists_coe_padicAlgCl hy
  have h' : IsConjRoot ℚ_[p.val] y x := by
    let φ : PadicAlgCl p.val →ₐ[ℚ_[p.val]] Cp p := IsScalarTower.toAlgHom _ _ _
    have hinj : Function.Injective φ := φ.toRingHom.injective
    have hyI : IsIntegral ℚ_[p.val] y := (isIntegral_algHom_iff φ hinj).mp hy.isIntegral
    rw [isConjRoot_iff_aeval_eq_zero hyI]
    apply hinj
    rw [map_zero, ← Polynomial.aeval_algHom_apply φ, ← minpoly.algHom_eq φ hinj y]
    exact (isConjRoot_iff_aeval_eq_zero hy.isIntegral).mp h.symm
  obtain ⟨σ,rfl⟩ := h'.exists_algEquiv
  have iso (τ : Gal(PadicAlgCl p.val/ℚ_[p.val])) : Isometry τ :=
    AddMonoidHomClass.isometry_of_norm _ fun z => (spectralNorm_eq_of_equiv τ z).symm
  exact ⟨Completion.mapRingEquiv σ.toRingEquiv
    (iso σ).continuous (iso σ.symm).continuous,
    (iso σ).completion_map, Completion.map_coe (iso σ).uniformContinuous x⟩

/-- The isometry type of an algebraic number determines its conjugacy
class over the local field. -/
lemma cp_transport {K : Type} [Field K] [NumberField K]
    (v w : FinEmb K p) (h : ∀ x, ‖v x‖ = ‖w x‖) :
    ∃ f : Cp p ≃+* Cp p, Isometry f ∧ ∀ x, f (v x) = w x := by
  -- Graph closure contains pairs of evaluations of a single local polynomial.
  let G := (v.prod w).range
  let S := G.topologicalClosure
  have norm_eq {z} (hz : z ∈ S) : ‖z.1‖ = ‖z.2‖ :=
    closure_minimal (by rintro _ ⟨x,rfl⟩; exact h x)
      (isClosed_eq continuous_fst.norm continuous_snd.norm) hz
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x := v pb.gen
  let y := w pb.gen
  have hm (P : ℚ_[p.val][X]) : (aeval x P, aeval y P) ∈ S := by
    induction P using Polynomial.induction_on with
    | add P Q u t => rw [map_add, map_add]; exact without_expected_type S.add_mem u t
    | monomial n a ha =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval y), aeval_X, aeval_X]
      exact without_expected_type S.mul_mem ha (show (x,y) ∈ S from G.le_topologicalClosure ⟨pb.gen,rfl⟩)
    | C a =>
      rw [aeval_C, aeval_C]
      refine (Padic.denseRange_ratCast _).induction_on a
        (isClosed_closure.preimage ((continuous_algebraMap _ _).prodMk
          (continuous_algebraMap _ _))) ?_
      intro r
      rw [map_ratCast]
      exact G.le_topologicalClosure ⟨r,Prod.ext (map_ratCast v r) (map_ratCast w r)⟩
  have hx : IsAlgebraic ℚ_[p.val] x :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) pb.gen).map
      v.toRatAlgHom).isAlgebraic.tower_top _
  have hxy : IsConjRoot ℚ_[p.val] x y := by
    rw [isConjRoot_iff_aeval_eq_zero hx.isIntegral, ← norm_eq_zero]
    exact (norm_eq (hm (minpoly _ x))).symm.trans (by simp)
  obtain ⟨f,hf,e⟩ := cp_isometry hx hxy
  refine ⟨f,hf,DFunLike.congr_fun (show (f.toRingHom.comp v).toRatAlgHom =
    w.toRatAlgHom from pb.algHom_ext e)⟩

lemma Pad.absTransport (K : Amb) [NumberField K] (e e' : Pad p)
    (h : ∀ x ∈ K, ‖e x‖ = ‖e' x‖) :
    ∃ g : AutC, Fixes g K ∧ ∀ z, ‖e' (g z)‖ = ‖e z‖ := by
  obtain ⟨f,hf,h⟩ := cp_transport (padRes K e) (padRes K e') (fun x => h _ x.property)
  refine ⟨(e.trans f).trans e'.symm, fun x hx => ?_, fun z => ?_⟩
  · exact e'.injective ((e'.apply_symm_apply _).trans (h ⟨x,hx⟩))
  · change ‖e' (e'.symm (f (e z)))‖ = _
    rw [e'.apply_symm_apply, hf.norm_map_of_map_zero (map_zero _)]

lemma apply_padMap (e : Pad p) (x : ℚ_[p.val]) : e (padMap e x) = algebraMap _ _ x :=
  e.apply_symm_apply _

lemma padMap_mem (e : Pad p) (x : ℚ_[p.val]) : padMap e x ∈ padQ e := ⟨x,rfl⟩

lemma fixes_padQ {e : Pad p} {g : AutC} :
    Fixes g (padQ e) ↔ ∀ x, g (padMap e x) = padMap e x :=
  ⟨fun h x => h _ (padMap_mem _ _), by rintro h _ ⟨x,rfl⟩; exact h x⟩

lemma padMap_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : padMap e = padMap e' := by
  let f : Cp p →+* Cp p := e'.toRingHom.comp e.symm.toRingHom
  have hc : Continuous f :=
    (AddMonoidHomClass.isometry_of_norm f fun x =>
      (h (e.symm x)).symm.trans (congrArg norm (e.apply_symm_apply x))).continuous
  have heq : ∀ x : ℚ_[p.val], f (algebraMap _ _ x) = algebraMap _ _ x := fun x => by
    have hcl : IsClosed {y : ℚ_[p.val] | f (algebraMap _ _ y) = algebraMap _ _ y} :=
      isClosed_eq (hc.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)
    exact (Padic.denseRange_ratCast p.val).induction_on x hcl (fun q => by
      change f (algebraMap _ _ (q : ℚ_[p.val])) = algebraMap _ _ (q : ℚ_[p.val])
      rw [map_ratCast, map_ratCast])
  ext x
  apply e'.injective
  exact (heq x).trans (apply_padMap e' x).symm

lemma padQ_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : padQ e = padQ e' := by
  unfold padQ Conjectures.Bsd.ShaAvCoarseV1.padQ
  rw [show Conjectures.Bsd.ShaAvCoarseV1.padMap e = Conjectures.Bsd.ShaAvCoarseV1.padMap e' from padMap_eq h]

lemma Pad.fixes_of_norm_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) :
    Fixes (e.trans e'.symm) (padQ e) := by
  rw [fixes_padQ]
  intro x
  change e'.symm (e _) = _
  rw [apply_padMap, padMap_eq h]
  rfl

/-- Algebraic over the local field. -/
def padAlg (e : Pad p) : Amb :=
  ((algebraicClosure ℚ_[p.val] (Cp p)).restrictScalars ℚ).comap e.toRingHom.toRatAlgHom

lemma mem_padAlg {e : Pad p} {x : ℂ} :
    x ∈ padAlg e ↔ IsAlgebraic ℚ_[p.val] (e x) :=
  mem_algebraicClosure_iff

lemma padQ_le (e : Pad p) : padQ e ≤ padAlg e := by
  rintro _ ⟨x,rfl⟩
  change padMap e x ∈ _
  rw [mem_padAlg, apply_padMap, ← mem_algebraicClosure_iff]
  exact IntermediateField.algebraMap_mem _ _

private lemma alg_le_padAlg_aux (q : ℕ) [Fact q.Prime] (e : ℂ ≃+* PadicComplex q)
    {x : ℂ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ_[q] (e x) :=
  ((hx.isIntegral.map e.toRingHom.toRatAlgHom).isAlgebraic.tower_top _)

lemma alg_le_padAlg (e : Pad p) : alg ≤ padAlg e := fun _ hx =>
  mem_padAlg.mpr (alg_le_padAlg_aux p.val e (mem_algebraicClosure_iff.mp hx))

lemma Fixes.cp_conj {e : Pad p} {g : AutC} (hg : Fixes g (padQ e)) (x : ℂ) :
    IsConjRoot ℚ_[p.val] (e x) (e (g x)) := by
  let σ : Gal(Cp p/ℚ_[p.val]) :=
    { e.symm.trans (g.trans e) with
      commutes' := fun y => show e (g (padMap e y)) = _ by
        rw [fixes_padQ.mp hg, apply_padMap] }
  have : σ (e x) = e (g x) := congrArg (fun z => e (g z)) (e.symm_apply_apply _)
  exact this ▸ isConjRoot_of_algEquiv _ σ

lemma Fixes.map_mem_padAlg {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    {x} (hx : x ∈ padAlg e) : g x ∈ padAlg e :=
  mem_padAlg.mpr ((hg.cp_conj x).isIntegral_iff.mp
    (mem_padAlg.mp hx).isIntegral).isAlgebraic

lemma Fixes.pad_norm {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    {x} (hx : x ∈ padAlg e) : ‖e (g x)‖ = ‖e x‖ := by
  obtain ⟨f,hf,h⟩ := cp_isometry (mem_padAlg.mp hx) (hg.cp_conj x)
  rw [← h]
  exact hf.norm_map_of_map_zero (map_zero f) _

end OAI.NumberTheory.ShaFiniteness
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Transport ===

-- === BEGIN OAI.NumberTheory.ShaAV.Metric.Size ===
section
/-!
# Size, peaks, and chordal distance

The chordal function uses the sup norm, not the Euclidean norm. We won't
need it to be a metric in the archimedean case.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*}

/-- Sup norm of Plücker coordinates of a pair. -/
def wedge (x y : ι → ℂ) : ℝ :=
  w.sup (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1)

end OAI.NumberTheory.RankCircuits.EC.World

namespace SAV.PV

variable (X : PV)

/-- Maximum norm of normalized coordinates. -/
def size (w : World) (x : X) : ℝ := w.sup (X.coord x)

/-- Maximum attained at coordinate `i`. -/
def Peak (w : World) (x : X) (i : X.ι) : Prop :=
  w.v (X.coord x i) = X.size w x

/-- Sup-norm chordal distance. -/
def chord (w : World) (x y : X) : ℝ :=
  w.wedge (X.coord x) (X.coord y) / (X.size w x * X.size w y)

lemma le_size (w : World) (x : X) (i : X.ι) : w.v (X.coord x i) ≤ X.size w x :=
  w.le_sup (X.coord x) i

lemma one_le_size (w : World) (x : X) : 1 ≤ X.size w x := by
  obtain ⟨i, hi, _⟩ := X.normalized x
  simpa [hi] using X.le_size w x i


lemma size_pos (w : World) (x : X) : 0 < X.size w x :=
  zero_lt_one.trans_le (X.one_le_size w x)

lemma exists_peak (w : World) (x : X) : ∃ i, X.Peak w x i :=
  have : Nonempty X.ι := ⟨X.lead x⟩
  w.exists_eq_sup (X.coord x)

lemma le_size' (w : World) (x : X) (i : X.ι) :
    w.v (X.coord x i) ≤ X.size w x ∧
    (w.v (X.coord x i) = X.size w x ↔ X.Peak w x i) :=
  ⟨X.le_size w x i, Iff.rfl⟩

variable {X} {w : World} {x : X} {i : X.ι}

lemma Peak.eq (h : X.Peak w x i) : w.v (X.coord x i) = X.size w x := h

lemma Peak.ne (h : X.Peak w x i) : X.coord x i ≠ 0 := fun h0 => by
  have := h.eq; rw [h0, map_zero] at this; linarith [X.size_pos w x]

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.Metric.Size ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Product ===
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Filter Real

lemma prod_embeddings (F : Type*) [Field F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∏ v : K →+* F, v x = (Algebra.norm ℚ x : F) := by
  rw [← eq_ratCast (algebraMap ℚ F), Algebra.norm_eq_prod_embeddings]
  exact (RingHom.equivRatAlgHom K F).prod_comp fun v => v x

lemma sum_log_norm_embeddings (F : Type*) [NormedField F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∑ v : K →+* F, log ‖v x‖ = log ‖(Algebra.norm ℚ x : F)‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← prod_embeddings, norm_prod, log_prod]
  exact fun v _ => norm_ne_zero_iff.mpr ((map_ne_zero v).mpr hx)


private def adel (x : ℚ) : ℝ := log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖

lemma cofinite_rat_log (x : ℚ) : ∀ᶠ p in cofinite, log ‖(x : Cp p)‖ = 0 := by
  by_cases hx : x = 0
  · subst hx; filter_upwards with p; simp
  have hnum : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have hden : x.den ≠ 0 := x.pos.ne'
  have hfin1 : ∀ᶠ p : Nat.Primes in cofinite, p.val ∉ x.num.natAbs.primeFactors := by
    simp only [eventually_cofinite, not_not]
    exact (x.num.natAbs.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn)
  have hfin2 : ∀ᶠ p : Nat.Primes in cofinite, p.val ∉ x.den.primeFactors := by
    simp only [eventually_cofinite, not_not]
    exact (x.den.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn)
  filter_upwards [hfin1, hfin2] with p hp1 hp2
  have h1 : ‖(x.num.natAbs : Cp p)‖ = 1 :=
    cp_norm_nat_unit.mpr fun hd => hp1 (Nat.mem_primeFactors.mpr ⟨p.prop, hd, hnum⟩)
  have h2 : ‖(x.den : Cp p)‖ = 1 :=
    cp_norm_nat_unit.mpr fun hd => hp2 (Nat.mem_primeFactors.mpr ⟨p.prop, hd, hden⟩)
  have hnum_n : ‖(x.num : Cp p)‖ = 1 :=
    cp_norm_int_unit.mpr fun hd => hp1 (Nat.mem_primeFactors.mpr ⟨p.prop, Int.natCast_dvd.mp hd, hnum⟩)
  have hxc : (x : Cp p) = (x.num : Cp p) / (x.den : Cp p) := by
    rw [Rat.cast_def]
  rw [hxc, norm_div, hnum_n, h2, div_one, Real.log_one]

private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x*y) = adel x + adel y := by
  have h p : log ‖((x*y:ℚ):Cp p)‖ = log ‖(x:Cp p)‖ + log ‖(y:Cp p)‖ := by
    rw [Rat.cast_mul, norm_mul, log_mul] <;> simp [hx,hy]
  simp only [adel, h, finsum_add_distrib (cofinite_rat_log x) (cofinite_rat_log y)]
  rw [Rat.cast_mul, abs_mul, log_mul] <;> try simp [hx,hy]
  ring

private lemma adel_nat (n : ℕ) : adel n = 0 := by
  induction n using Nat.recOnMul with
  | zero | one => simp [adel]
  | prime q hq =>
    simp only [adel, Rat.cast_natCast]
    rw [finsum_eq_single _ ⟨q,hq⟩]
    · rw [cp_norm_p (p:=⟨q,hq⟩)]
      simp
    · intro p hp
      rw [cp_norm_nat_unit.mpr, log_one]
      exact fun h => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop hq).mp h))
  | mul a b ha hb =>
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp_all [adel_mul]

private lemma adel_int (n : ℤ) : adel n = 0 := by
  cases n with
  | ofNat k => simpa using adel_nat k
  | negSucc k =>
    have h (x : ℚ) : adel (-x) = adel x := by simp [adel]
    change adel (↑(- (k+1 : ℕ) : ℤ)) = 0
    rw [Int.cast_neg, h, Int.cast_natCast, adel_nat]

lemma rat_product_formula (x : ℚ) : log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := adel_mul (by exact_mod_cast x.den_ne_zero) hx (x := x.den)
  rw [x.den_mul_eq_num, adel_nat, adel_int, zero_add] at h
  exact h.symm

lemma psum_split {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ᶠ p, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [cofinite_place, cofinite_finPlace, eventually_cofinite] at hf
  have h p (hp : p ∉ hf.toFinset) : ∀ v, f (.fin ⟨p,v⟩) = 0 := by simpa using hp
  rw [psum_finite hf.toFinset h, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  intro p hp
  exact by_contradiction fun hn => hp (Finset.sum_eq_zero fun v _ => h p hn v)

lemma psum_log (x : K) : psum (fun v => log (v.abs x)) = 0 := by
  rw [psum_split (cofinite_log x)]
  -- Retain the two absolute-value rewrites so the kernel need not reduce p-adic norms.
  have ha : ∀ σ : Arch K, (Place.arch σ).abs x = ‖σ x‖ := fun σ => Place.arch_abs σ x
  have hf : ∀ v : FinPlace K, (Place.fin v).abs x = ‖v.2 x‖ := fun v => Place.fin_abs v x
  rw [show (∑ σ : Arch K, log (Place.abs (Conjectures.Bsd.ShaAvCoarseV1.Place.arch σ) x)) =
      ∑ σ : Arch K, log ‖σ x‖ from Finset.sum_congr rfl fun σ _ => congrArg log (ha σ),
    show (∑ᶠ p : Nat.Primes, ∑ v : FinEmb K p, log (Place.abs (Conjectures.Bsd.ShaAvCoarseV1.Place.fin ⟨p, v⟩) x)) =
      ∑ᶠ p : Nat.Primes, ∑ v : FinEmb K p, log ‖v x‖ from
      finsum_congr fun p => Finset.sum_congr rfl fun v _ => congrArg log (hf ⟨p, v⟩)]
  simp_rw [sum_log_norm_embeddings]
  rw [Complex.norm_ratCast, rat_product_formula, zero_div]

lemma finsum_log (x : K) : ∑ᶠ v : Place K, log (v.abs x) = 0 := by
  simpa [psum, Module.finrank_pos.ne'] using psum_log x

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Product ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Weak ===
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

omit [NumberField K] in
section

lemma cp_p_lt (p : Nat.Primes) : ‖(p.val : Cp p)‖ < 1 := cp_norm_nat_lt.mpr dvd_rfl

abbrev FinPlace.av (v : FinPlace K) : AbsoluteValue K ℝ := (Place.fin v).abs

lemma FinPlace.nontriv (v : FinPlace K) : v.av.IsNontrivial := by
  have h : v.av v.1.val < 1 := by simpa [av] using cp_p_lt v.1
  exact ⟨_, fun hz => by
    have hz' := congrArg v.2 hz
    simp [v.1.prop.ne_zero] at hz', h.ne⟩

lemma FinPlace.prime_eq {v w : FinPlace K} (h : v.av.IsEquiv w.av) : v.1 = w.1 := by
  have h : w.av v.1.val < 1 := h.lt_one_iff.mp (by simp [av, cp_p_lt])
  rw [av, Place.fin_abs, map_natCast, cp_norm_nat_lt] at h
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq w.1.prop v.1.prop).mp h).symm)


lemma FinPlace.av_eq {v w : FinPlace K} (h : v.av.IsEquiv w.av) : v.av = w.av := by
  have h' := prime_eq h
  obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have e := congrFun hc (v.1.val : K)
  simp only [av, Place.fin_abs, map_natCast] at e
  rw [h'] at e
  have hp : 0 < ‖(w.1.val : Cp w.1)‖ := norm_pos_iff.mpr (by exact_mod_cast w.1.prop.ne_zero)
  have : c = 1 := by
    apply mul_right_cancel₀ (Real.log_neg hp (cp_p_lt _)).ne
    rw [← Real.log_rpow hp, e, one_mul]
  subst c
  ext x; simpa using congrFun hc x

lemma weak_basic (s : Finset (FinPlace K)) (b : s → K)
    (hb : ∀ v w : s, v.val.av = w.val.av → b v = b w)
    (r : s → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, ∀ v, v.val.av (x - b v) < r v := by
  let f (v : s) := v.val.av
  let g := fun v => Set.rangeFactorization f v
  let S := Set.range f
  let X := (u : S) → WithAbs u.val
  let U : Set X := ⋂ v, {x | dist (x (g v)) (WithAbs.toAbs _ (b v)) < r v}
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  have hx : U.Nonempty := by
    choose j hj using hg
    refine ⟨fun u => WithAbs.toAbs _ (b (j u)), Set.mem_iInter.mpr fun v => ?_⟩
    rw [Set.mem_ofPred_eq]
    beta_reduce
    rw [hb (j (g v)) v (congrArg Subtype.val (hj (g v))), dist_self]
    exact hr _
  have hd : DenseRange (algebraMap K X) := AbsoluteValue.denseRange_algebraMap_pi
    (by rintro ⟨_,v,rfl⟩; exact FinPlace.nontriv _)
    (by rintro ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ hn he; exact hn (Subtype.ext (FinPlace.av_eq he)))
  obtain ⟨x,hx⟩ := hd.exists_mem_open ho hx
  refine ⟨x, fun v => ?_⟩
  have h := Set.mem_iInter.mp hx v
  rw [Set.mem_ofPred_eq, dist_eq_norm_sub] at h
  exact h

end

lemma cp_norm_int_le_one (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ ≤ 1 :=
  cp_norm_int .. ▸ Padic.norm_int_le_one _

lemma cp_norm_int_lt (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ < 1 ↔ (p.val : ℤ) ∣ z := by
  rw [lt_iff_le_and_ne, eq_true (cp_norm_int_le_one _ _), true_and, ne_eq, cp_norm_int_unit, not_not]

def finRad (s : Finset Nat.Primes) : ℤ := ∏ q ∈ s, q.val

lemma finRad_ne (s : Finset Nat.Primes) : finRad s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q _ => by exact_mod_cast q.prop.ne_zero

lemma p_dvd_rad (s : Finset Nat.Primes) : (p.val : ℤ) ∣ finRad s ↔ p ∈ s := by
  rw [finRad, (Nat.prime_iff_prime_int.mp p.prop).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    have : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (by exact_mod_cast h))
    rwa [this]
  · exact fun h => ⟨p,h,dvd_rfl⟩

omit [NumberField K] in
lemma FinPlace.int_le (v : FinPlace K) (z : ℤ) : v.av z ≤ 1 := by simp [av, cp_norm_int_le_one]

omit [NumberField K] in
lemma FinPlace.ultra (v : FinPlace K) (x y : K) : v.av (x + y) ≤ max (v.av x) (v.av y) := by
  simp only [av, Place.fin_abs, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

open Topology

lemma exists_rad_pow (s : Finset Nat.Primes) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) (x : K) :
    ∃ n : ℕ, ∀ v : FinPlace K, v.1 ∈ s → v.av (↑(finRad s ^ n : ℤ) * x) < r v := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ v ∈ finPlaces K s, v.av (↑(finRad s ^ n : ℤ) * x) < r v by
    simpa only [mem_finPlaces] using h.exists
  rw [eventually_all_finset]
  intro v hv
  have h : v.av (finRad s) < 1 := by
    rw [FinPlace.av, Place.fin_abs, map_intCast, cp_norm_int_lt, p_dvd_rad]
    exact (mem_finPlaces ..).mp hv
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.av.nonneg _) h).mul_const (v.av x)
  rw [zero_mul] at t
  simpa only [map_mul, Int.cast_pow, map_pow] using t.eventually_lt_const (hr v)

lemma out_finset {α : Type*} {P : α → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ s : Finset α, ∀ a, a ∉ s → P a := by
  rw [eventually_cofinite] at h
  exact ⟨h.toFinset, by simp⟩

lemma cofinite_av_le (x : K) : ∀ᶠ v : FinPlace K in cofinite, v.av x ≤ 1 :=
  (cofinite_place _).mp (cofinite_abs_le_one x)

/-- Clear denominators outside s with arbitrary precision on s. -/
lemma clear_outside (s : Finset Nat.Primes) (x : K) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ z : ℤ, (∀ p ∈ s, ‖(z : Cp p)‖ = 1) ∧
      (∀ v : FinPlace K, v.1 ∈ s → v.av (z * x - x) < r v) ∧
      (∀ v : FinPlace K, v.1 ∉ s → v.av (z * x) ≤ 1) := by
  classical
  obtain ⟨S,hS⟩ := out_finset ((cofinite_finPlace _).mp (cofinite_av_le x))
  let t := S \ s
  obtain ⟨n, hn⟩ := exists_rad_pow s r hr x
  obtain ⟨m, hm⟩ := exists_rad_pow t (fun _ => 1) (by simp) x
  have h : IsCoprime (finRad s) (finRad t) :=
    IsCoprime.prod_left fun p hp =>
      (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr (by simp [p_dvd_rad,t,hp])
  obtain ⟨a,b,e⟩ : IsCoprime (finRad s^(n+1)) (finRad t^m) := h.pow
  refine ⟨b * finRad t^m, ?_, ?_, ?_⟩
  · intro p hp
    rw [cp_norm_int_unit]
    intro hd
    apply (Nat.prime_iff_prime_int.mp p.prop).not_dvd_one
    rw [← e, pow_succ]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _) _) hd
  · intro v hv
    have hz : b * finRad t ^ m = 1 + (-a * finRad s) * finRad s^n := by linear_combination e
    rw [hz, Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_cancel_left,
      Int.cast_mul, mul_assoc, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)) (hn v hv)
  · intro v hv
    by_cases h : v.1 ∈ S
    · rw [Int.cast_mul, mul_assoc, map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hm v (Finset.mem_sdiff.mpr ⟨h,hv⟩)).le
    · rw [map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hS _ h _)

lemma clear_p (x : K) (hx : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) :
    ∃ z : ℤ, ‖(z : Cp p)‖ = 1 ∧ IsIntegral ℤ (z * x) := by
  obtain ⟨z,hz,_,hh⟩ := clear_outside {p} x (fun _ => 1) (by simp)
  have hu := hz p (by simp)
  refine ⟨z,hu,integral_of_fin fun q w => ?_⟩
  by_cases h : q = p
  · subst q; simpa [norm_mul, hu] using hx w
  · exact hh ⟨q,w⟩ (by simpa)


lemma weak_finite (s : Finset Nat.Primes) (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.1 ∈ s → w.1 ∈ s → v.av = w.av → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, (∀ v : FinPlace K, v.1 ∈ s → v.av (x - b v) < r v) ∧
      ∀ v : FinPlace K, v.1 ∉ s → v.av x ≤ 1 := by
  obtain ⟨x,hx⟩ := weak_basic (finPlaces K s) (fun v => b v) (fun v w =>
    hb _ _ ((mem_finPlaces ..).mp v.prop) ((mem_finPlaces ..).mp w.prop)) (fun v => r v)
    (fun _ => hr _)
  obtain ⟨z,_,h,hh⟩ := clear_outside s x r hr
  refine ⟨z * x, fun v hv => ?_, hh⟩
  rw [← sub_add_sub_cancel (z * x) x]
  exact lt_of_le_of_lt (v.ultra ..) (max_lt (h v hv) (hx ⟨v,(mem_finPlaces ..).mpr hv⟩))

lemma weak_fin (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.av = w.av → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v)
    (hc : ∀ᶠ v in cofinite, b v = 0 ∧ r v = 1) :
    ∃ x, ∀ v, v.av (x - b v) ≤ r v := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_finPlace _).mp hc)
  obtain ⟨x,h,h'⟩ := weak_finite s b (fun v w _ _ => hb v w) r hr
  refine ⟨x, fun v => ?_⟩
  by_cases hv : v.1 ∈ s
  · exact (h v hv).le
  · have hv' : b v = 0 ∧ r v = 1 := hs _ hv _
    simpa [hv'.1,hv'.2] using h' v hv

abbrev padAV (v : FinEmb K p) : AbsoluteValue K ℝ := FinPlace.av ⟨p,v⟩

lemma weak_int (b : FinEmb K p → K) (hb : ∀ v w, padAV v = padAV w → b v = b w)
    (h : ∀ v : FinEmb K p, ‖v (b v)‖ ≤ 1) (r : FinEmb K p → ℝ) (hr : ∀ v : FinEmb K p, 0 < r v) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, ‖v x - v (b v)‖ < r v := by
  classical
  let t (v : FinPlace K) := if hv : v.1 = p then b (hv ▸ v.2) else 0
  let s (v : FinPlace K) := if hv : v.1 = p then min (r (hv ▸ v.2)) 1 else 1
  obtain ⟨x,hx,hx'⟩ := weak_finite {p} t (by
    rintro ⟨q,v⟩ ⟨u,w⟩ hq hu he
    simp at hq hu
    subst q u
    simpa [t] using hb v w he) s (by intro v; unfold s; split <;> simp [hr])
  have hv (v : FinEmb K p) : ‖v x - v (b v)‖ < r v ∧ ‖v x - v (b v)‖ < 1 := by
    simpa [FinPlace.av,t,s] using hx ⟨p,v⟩ (by simp)
  refine ⟨⟨x,integral_of_fin fun q w => ?_⟩, fun v => (hv v).1⟩
  by_cases hq : q = p
  · subst q
    rw [← sub_add_cancel (w x) (w (b w))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hv w).2.le (h w))
  · exact hx' ⟨_,w⟩ (by simpa)

lemma weak_single (v : FinEmb K p) (x : K) (hx : ‖v x‖ ≤ 1)
    (r : FinEmb K p → ℝ) (hr : ∀ w, 0 < r w) :
    ∃ y : 𝓞 K, (∀ w : FinEmb K p, padAV w = padAV v → ‖w y - w x‖ < r w) ∧
      ∀ w : FinEmb K p, padAV w ≠ padAV v → ‖w y‖ < r w := by
  classical
  obtain ⟨y,hy⟩ := weak_int (fun w => if padAV w = padAV v then x else 0)
    (by intros _ _ h; rw [h]) (by
      intro w; split
      · rename_i h
        change padAV w x ≤ 1; rw [h]; exact hx
      · simp) r hr
  exact ⟨y, (by intros w h; simpa [h] using hy w), by intros w h; simpa [h] using hy w⟩

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Weak ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Green.Embeddings ===
section
/-!
# Expectation over embeddings and restriction
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Module Filter

open scoped BigOperators

variable {K L A : Type*} [Field K] [Field L]

def restrictPlace (i : K →+* L) : Place L → Place K
  | .arch v => .arch (v.comp i)
  | .fin v => .fin ⟨v.1,v.2.comp i⟩

variable [NumberField K] [NumberField L] [Field A] [CharZero A] [IsAlgClosed A]

omit [CharZero A] in
lemma card_embeddings_over [Algebra K L] (g : K →+* A) :
    Nat.card {v : L →+* A // v.comp (algebraMap K L) = g} = finrank K L := by
  let := g.toAlgebra
  rw [← AlgHom.card _ _ A, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr {
    toFun v := { v.1 with commutes' := RingHom.congr_fun v.2 }
    invFun v := ⟨v, RingHom.ext v.commutes⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }

lemma expect_embeddings_restrict (i : K →+* L) (f : (K →+* A) → ℝ) :
    (𝔼 v : L →+* A, f (v.comp i)) = 𝔼 v, f v := by
  classical
  let := i.toAlgebra
  change (𝔼 v : L →+* A, f (v.comp (algebraMap K L))) = _
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card]
  rw [← Fintype.sum_fiberwise' _ f, ← finrank_mul_finrank ℚ K L]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_embeddings_over,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  have : 0 < finrank K L := finrank_pos
  rw [mul_comm (finrank ℚ K : ℝ), mul_div_mul_left _ _ (by positivity)]

variable {f : Place K → ℝ}

lemma cofinite_restrict (i : K →+* L) (hf : ∀ᶠ v in cofinite, f v = 0) :
    ∀ᶠ v in cofinite, f (restrictPlace i v) = 0 := by
  rw [cofinite_place, cofinite_finPlace] at hf ⊢
  exact hf.mono fun p hp v => hp (v.comp i)

lemma psum_expect (s : Finset Nat.Primes)
    (hf : ∀ p ∉ s, ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = (𝔼 v, f (.arch v)) + ∑ p ∈ s, 𝔼 v, f (.fin ⟨p,v⟩) := by
  rw [psum_finite s hf]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card, add_div, Finset.sum_div]

lemma psum_restrict (i : K →+* L) (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum (fun v => f (restrictPlace i v)) = psum f := by
  rw [cofinite_place,cofinite_finPlace,eventually_cofinite] at hf
  have h : ∀ p ∉ hf.toFinset, ∀ v, f (.fin ⟨p,v⟩) = 0 := by simp
  rw [psum_expect hf.toFinset (fun p hp v => h p hp (v.comp i)), psum_expect _ h]
  exact congrArg₂ (·+·) (expect_embeddings_restrict i fun v => f (.arch v))
    (Finset.sum_congr rfl fun p _ => expect_embeddings_restrict i fun v => f (.fin ⟨p,v⟩))

end OAI.NumberTheory.ShaFiniteness
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Green.Embeddings ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.North.Axis ===
section
/-! # Cyclotomic actions -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section exponent
variable {M : Type*} [Monoid M] {x : M} {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma root_nat (hx : x ^ n = 1) (i : ℕ) : x ^ (i : ZMod n).val = x ^ i := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod i hx]

lemma root_add (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a+b).val = x ^ a.val * x ^ b.val := by
  simpa using (root_nat hx (a.val+b.val)).trans (pow_add ..)

lemma root_mul (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a*b).val = (x ^ a.val) ^ b.val := by
  simpa using (root_nat hx (a.val*b.val)).trans (pow_mul ..)

omit [NeZero n] in
lemma root_cast (hx : x ^ n = 1) {m : ℕ} [NeZero m] (d : n ∣ m) (b : ZMod m) :
    x ^ (ZMod.castHom d (ZMod n) b).val = x ^ b.val := by
  convert root_nat hx b.val using 3
  simp

end exponent

lemma root_injective {M : Type*} [CommMonoid M] {x : M} {n : ℕ} [NeZero n]
    (hx : IsPrimitiveRoot x n) : Injective (fun a : ZMod n => x ^ a.val) :=
  fun _ _ h => ZMod.val_injective n (hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

lemma root_neg {M : Type*} [GroupWithZero M] {x : M} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (a : ZMod n) : x ^ (-a).val = (x ^ a.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← root_add hx]; simp)

lemma root_one {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hx : x ^ n = 1) : x ^ (1 : ZMod n).val = x := by simpa using root_nat hx 1

lemma zeta_conj (n : ℕ) : conjInf (zeta n) = (zeta n)⁻¹ := by
  apply arch.injective
  rw [arch_conjInf, map_inv₀, arch_zeta, ← Complex.exp_neg, ← Complex.exp_conj]
  simp [neg_div, map_ofNat]

lemma cycl_ext (g : GQ) (c : ℤ_[p])
    (h : ∀ n : ℕ, g (zeta ((p : ℕ)^n)) = zeta ((p : ℕ)^n) ^ (PadicInt.toZModPow n c).val) :
    (cycl p g : ℤ_[p]) = c := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  have hz := primitive_zeta (pow_ne_zero n p.2.ne_zero)
  exact root_injective hz ((cycl_pow p g hz.pow_eq_one).symm.trans (h n))

lemma cycl_conjInf : cycl p conjInf = -1 := by
  refine Units.ext (cycl_ext p _ (-1) fun n => ?_)
  have hz := (primitive_zeta (pow_ne_zero n p.2.ne_zero)).pow_eq_one
  rw [zeta_conj, map_neg, map_one, root_neg hz, root_one hz]

lemma cycl₁_conjInf : cycl₁ p conjInf = -1 := by
  ext
  rw [cycl₁_val, cycl_conjInf]
  simp

lemma cast_toZModPow_one (x : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self _ (by decide : (1:ℕ) ≠ 0)) (ZMod p) (PadicInt.toZModPow 1 x) =
      PadicInt.toZMod x := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq ((continuous_of_discreteTopology).comp (continuous_toZModPow _)) continuous_toZMod) ?_
  intro n
  simp

lemma cycl₁_pow (g : GQ) {x : QB} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p g : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow p g (by simpa using hx)

lemma via_primitive (q : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (via q (zeta n)) n :=
  (primitive_zeta hn).map_of_injective (via q).injective

lemma via_contains {n : ℕ} (hn : n ≠ 0) (x : QL p) (hx : x ^ n = 1) :
    ∃ y, via p y = x := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, _, hi⟩ := (via_primitive p hn).eq_pow_of_pow_eq_one hx
  exact ⟨zeta n ^ i, by rw [map_pow, hi]⟩

lemma cycl_pow_loc (q : Nat.Primes) (g : GLoc q) {n : ℕ} {x : QL q} (hx : x ^ (p : ℕ) ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycl p (loc q g) : ℤ_[p])).val := by
  obtain ⟨x, rfl⟩ := via_contains q (pow_ne_zero n p.2.ne_zero) x hx
  rw [← via_loc, ← map_pow]
  exact congrArg _ (cycl_pow p _ ((via q).injective (by rw [map_pow, hx, map_one])))

lemma cycl₁_pow_loc (q : Nat.Primes) (g : GLoc q) {x : QL q} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p (loc q g) : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow_loc p q g (by simpa using hx)
end OAI.NumberTheory.RankCircuits.XL.North
end
end
-- === END OAI.NumberTheory.RankCircuits.XL.North.Axis ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.North.Seal ===
section
/-! # Integers and residue -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

private def ice : ValuationSubring (QL p) where
  carrier := {x | ‖x‖ ≤ 1}; add_mem' hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' := by simp
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq, norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    exact (le_total _ _).imp_right fun h => by rw [norm_inv]; exact inv_le_one_of_one_le₀ h

/-- Integers in QL. -/
def OL : Type := ice p

instance : NormedCommRing (OL p) := inferInstanceAs (NormedCommRing (ice p).toSubring)
instance : IsDomain (OL p) := inferInstanceAs (IsDomain (ice p))
instance : ValuationRing (OL p) := inferInstanceAs (ValuationRing (ice p))
instance : Algebra (OL p) (QL p) := inferInstanceAs (Algebra (ice p) (QL p))
instance : IsFractionRing (OL p) (QL p) := inferInstanceAs (IsFractionRing (ice p) (QL p))
instance : Coe (OL p) (QL p) := ⟨algebraMap (OL p) (QL p)⟩

lemma norm_ratQL (x : ℚ_[p]) : ‖algebraMap ℚ_[p] (QL p) x‖ = ‖x‖ := by
  rw [norm_algebraMap, norm_one, mul_one]

lemma norm_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p], norm_ratQL]
  rfl

lemma bound_intQL (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (QL p) x‖ ≤ 1 := by
  rw [norm_intQL]
  apply PadicInt.norm_le_one

lemma norm_p : ‖((p : ℕ) : QL p)‖ = ((p : ℕ) : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL, Padic.norm_p]

lemma norm_p_lt_one : ‖((p : ℕ) : QL p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (QL p)), norm_ratQL]
  exact Padic.norm_p_lt_one

instance : NormSMulClass ℤ_[p] (QL p) :=
  ⟨fun _ _ => by rw [Algebra.smul_def, norm_mul, norm_intQL]⟩

instance : Algebra ℤ_[p] (OL p) :=
  ((algebraMap ℤ_[p] (QL p)).codRestrict (ice p).toSubring (bound_intQL p)).toAlgebra

instance : IsScalarTower ℤ_[p] (OL p) (QL p) := IsScalarTower.of_algebraMap_eq fun _ => rfl

namespace OL
variable {p}

def mk (x : QL p) (h : ‖x‖ ≤ 1) : OL p := ⟨x,h⟩

@[simp] lemma coe_mk (x : QL p) (h : ‖x‖ ≤ 1) : (mk x h : QL p) = x := by rfl

lemma coe_injective : Function.Injective ((↑) : OL p → QL p) := Subtype.val_injective

lemma ext {x y : OL p} : (x : QL p) = y → x = y := fun h => coe_injective h

@[simp] lemma norm_coe (x : OL p) : ‖(x : QL p)‖ = ‖x‖ := by rfl

lemma bound (x : OL p) : ‖(x : QL p)‖ ≤ 1 := x.2

lemma norm_le_one (x : OL p) : ‖x‖ ≤ 1 := x.2

lemma coe_int (x : ℤ_[p]) :
    (algebraMap _ (OL p) x : QL p) = algebraMap ℤ_[p] (QL p) x := by rfl

instance : CharZero (OL p) := by
  constructor
  intro m n h
  simpa using congrArg (algebraMap (OL p) (QL p)) h

instance : IsUltrametricDist (OL p) := inferInstanceAs (IsUltrametricDist (ice p))

instance : NormMulClass (OL p) :=
  ⟨fun x y => norm_mul (x : QL p) y⟩

instance : NormSMulClass ℤ_[p] (OL p) := ⟨fun a x => by
  rw [Algebra.smul_def, norm_mul, ← norm_coe (algebraMap _ _ a), coe_int, norm_intQL]⟩

instance : NormSMulClass (OL p) (QL p) :=
  ⟨fun a x => norm_mul (a : QL p) x⟩

lemma isometry_coe : Isometry ((↑) : OL p → QL p) :=
  AddMonoidHomClass.isometry_of_norm _ norm_coe

lemma dvd_iff {x y : OL p} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) t.norm_le_one
  intro h
  obtain rfl | hx := eq_or_ne x 0
  · simp_all
  have hx' : (x : QL p) ≠ 0 := (map_ne_zero_iff _ coe_injective).mpr hx
  refine ⟨mk ((y : QL p) / x) ?_, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.mpr hx'), norm_coe, norm_coe]
    exact h
  · apply OL.ext
    rw [map_mul, coe_mk, mul_div_cancel₀ _ hx']

instance : NormOneClass (OL p) := NormMulClass.toNormOneClass

lemma isUnit_iff {x : OL p} : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff, norm_one, x.norm_le_one.ge_iff_eq]

end OL

open IsLocalRing

/-- Residue field. -/
def kL : Type := ResidueField (OL p)

instance : Field (kL p) := inferInstanceAs (Field (ResidueField (OL p)))
instance : TopologicalSpace (kL p) := ⊥
instance : DiscreteTopology (kL p) := ⟨rfl⟩

instance : Algebra (OL p) (kL p) := (residue (OL p)).toAlgebra

abbrev red : OL p →+* kL p := algebraMap (OL p) (kL p)

lemma red_surjective : Surjective (red p) := residue_surjective

lemma red_zero_iff {x : OL p} : red p x = 0 ↔ ‖x‖ < 1 := by
  refine (residue_eq_zero_iff x).trans ?_
  change ¬IsUnit x ↔ _
  rw [OL.isUnit_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right x.norm_le_one)).symm

lemma red_eq_iff {x y : OL p} : red p x = red p y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, red_zero_iff]

instance : CharP (kL p) p := by
  rw [CharP.charP_iff_prime_eq_zero p.2, ← map_natCast (red p), red_zero_iff, ← OL.norm_coe, map_natCast]
  exact norm_p_lt_one p

instance : Algebra (ZMod p) (kL p) := ZMod.algebra _ _

lemma locally_red : IsLocallyConstant (red p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rwa [red_eq_iff, ← dist_eq_norm]

lemma continuous_red : Continuous (red p) := (locally_red p).continuous

lemma red_int (x : ℤ_[p]) :
    red p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_red p).comp (continuous_algebraMap ..))
      (continuous_of_discreteTopology.comp continuous_toZMod)
  · simp

instance : ContinuousSMul (OL p) (kL p) := continuousSMul_of_algebraMap _ _ (continuous_red p)

/-- Reduction (zero on nonintegers). -/
def small (x : QL p) : kL p := if h : ‖x‖ ≤ 1 then red p (OL.mk x h) else 0

lemma small_coe (x : OL p) : small p x = red p x := by
  simp only [small, dite_eq_left x.bound]
  rfl

lemma small_of_bound {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = red p (OL.mk x hx) :=
  dite_eq_left hx

lemma small_out {x : QL p} (hx : ¬‖x‖ ≤ 1) : small p x = 0 := dite_eq_right hx

lemma small_zero_iff {x : QL p} (hx : ‖x‖ ≤ 1) : small p x = 0 ↔ ‖x‖ < 1 := by
  rw [small_of_bound p hx, red_zero_iff]
  rfl

lemma small_ne_zero {x : QL p} : small p x ≠ 0 ↔ ‖x‖ = 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [Ne, small_zero_iff p hx, not_lt, hx.ge_iff_eq]
  · simp [small_out p hx, (lt_of_not_ge hx).ne']

lemma small_eq_iff {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p x = small p y ↔ ‖x - y‖ < 1 := by
  rw [small_of_bound p hx, small_of_bound p hy, red_eq_iff]
  rfl

lemma small_int (x : ℤ_[p]) :
    small p (algebraMap _ _ x) = algebraMap (ZMod p) _ (PadicInt.toZMod x) := by
  rw [← OL.coe_int, small_coe, red_int]

@[simp] lemma small_zero : small p 0 = 0 := by simpa using small_int p 0
@[simp] lemma small_one : small p 1 = 1 := by simpa using small_int p 1
@[simp] lemma small_natCast (n : ℕ) : small p n = n := by simpa using small_int p n
@[simp] lemma small_intCast (n : ℤ) : small p n = n := by simpa using small_int p n

lemma small_add {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x+y) = small p x + small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_add, small_coe, small_coe, small_coe, map_add]

lemma small_sub {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x-y) = small p x - small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_sub, small_coe, small_coe, small_coe, map_sub]

lemma small_mul {x y : QL p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    small p (x*y) = small p x * small p y := by
  rw [← OL.coe_mk x hx, ← OL.coe_mk y hy, ← map_mul, small_coe, small_coe, small_coe, map_mul]

@[simp] lemma small_neg (x : QL p) : small p (-x) = -small p x := by
  by_cases hx : ‖x‖ ≤ 1
  · simpa using small_sub p (by simp : ‖(0 : QL p)‖ ≤ 1) hx
  rw [small_out p (by simpa using hx), small_out p hx, neg_zero]

@[simp] lemma small_pow (x : QL p) (n : ℕ) : small p (x^n) = small p x ^ n := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, ← map_pow, small_coe, small_coe, map_pow]
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have : 1 < ‖x^n‖ := by rw [norm_pow]; exact one_lt_pow₀ (lt_of_not_ge hx) hn
  rw [small_out p this.not_ge, small_out p hx, zero_pow hn]

@[simp] lemma small_inv (x : QL p) : small p x⁻¹ = (small p x)⁻¹ := by
  by_cases hx : ‖x‖ = 1
  · apply eq_inv_of_mul_eq_one_left
    rw [← small_mul p (by simp [hx]) hx.le, inv_mul_cancel₀, small_one]
    intro h; simp [h] at hx
  have h (x : QL p) : ‖x‖ ≠ 1 → small p x = 0 := by simpa using (small_ne_zero p (x := x)).not.mpr
  rw [h _ hx, h _ (by simpa using hx), inv_zero]

lemma small_of_close {x y : QL p} (h : ‖x - y‖ < 1) : small p x = small p y := by
  have trans (x y : QL p) (h : ‖x - y‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (x-y) y).trans (max_le h.le hy)
  by_cases hy : ‖y‖ ≤ 1
  · exact (small_eq_iff p (trans x y h hy) hy).mpr h
  rw [small_out p (mt (trans y x (by rwa [norm_sub_rev])) hy), small_out p hy]

lemma locally_small : IsLocallyConstant (small p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  exact small_of_close p (by rwa [← dist_eq_norm])

instance : IsLocalHom (red p) :=
  inferInstanceAs (IsLocalHom (residue (OL p)))

lemma OL.norm_int (x : ℤ_[p]) : ‖algebraMap _ (OL p) x‖ = ‖x‖ := norm_intQL p x

instance : IsLocalHom (algebraMap ℤ_[p] (OL p)) where
  map_nonunit x := by rw [OL.isUnit_iff, OL.norm_int, PadicInt.isUnit_iff]; exact id

open Polynomial

instance : IsIntegrallyClosed (OL p) := inferInstanceAs (IsIntegrallyClosed (ice p))

lemma integral_iff (x : QL p) : IsIntegral ℤ_[p] x ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    have : IsIntegral (OL p) x := h.tower_top
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact y.bound
  intro hx
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have h := (spectralValue_le_one_iff hm).mp (show spectralNorm ℚ_[p] (QL p) x ≤ 1 by
    rwa [← NormedAlgebra.norm_eq_spectralNorm])
  have hl : minpoly ℚ_[p] x ∈ lifts (algebraMap ℤ_[p] ℚ_[p]) :=
    (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, he, _, hf⟩ := lifts_and_degree_eq_and_monic hl hm
  refine ⟨f, hf, ?_⟩
  change aeval x f = 0
  rw [← aeval_map_algebraMap ℚ_[p], he, minpoly.aeval]

instance : Algebra.IsIntegral ℤ_[p] (OL p) :=
  ⟨fun x => (isIntegral_algebraMap_iff).mp ((integral_iff p _).mpr x.bound)⟩

instance : IsAlgClosed (kL p) := by
  refine IsAlgClosed.of_exists_root _ ?_
  intro f hf hir
  have hl : f ∈ lifts (red p) := (lifts_iff_coeff_lifts _).mpr fun _ => red_surjective p _
  obtain ⟨g, he, hd, hg⟩ := lifts_and_degree_eq_and_monic hl hf
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (k := QL p) OL.coe_injective g
    (by rw [hd]; exact hir.degree_pos.ne')
  have hint : IsIntegral (OL p) x := ⟨g, hg, hx⟩
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hx0 : g.eval x = 0 := by simpa using hx
  exact ⟨red p x, by rw [← he, eval_map, eval₂_at_apply, hx0, map_zero]⟩

instance : IsAlgClosure (ZMod p) (kL p) := by
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact (IsIntegral.map_of_comp_eq PadicInt.toZMod (red p)
    (RingHom.ext fun x => (red_int p x).symm)
    (Algebra.IsIntegral.isIntegral x)).isAlgebraic
end OAI.NumberTheory.RankCircuits.XL.North
end
end
-- === END OAI.NumberTheory.RankCircuits.XL.North.Seal ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.Seed.NFBridge ===
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North
open scoped Topology

/-! Embeddings of number fields in the algebraic closure, and
specification for the orbit labels at primes. -/

def Emb (K : Type) [Field K] := K →+* QB

namespace Emb

variable {K L M : Type} [Field K] [Field L] [Field M]

instance : FunLike (Emb K) K QB := inferInstanceAs (FunLike (K →+* QB) K QB)
instance : RingHomClass (Emb K) K QB := inferInstanceAs (RingHomClass (K →+* QB) K QB)

/-- As a ring hom. -/
def hom (a : Emb K) : K →+* QB := a

@[simp] lemma hom_apply (a : Emb K) (x : K) : a.hom x = a x := rfl
lemma injective (a : Emb K) : Function.Injective a := a.hom.injective

lemma ext {a b : Emb K} (h : ∀ x, a x = b x) : a = b := DFunLike.ext _ _ h

def comp (a : Emb L) (f : K →+* L) : Emb K := a.hom.comp f

@[simp] lemma comp_apply (a : Emb L) (f : K →+* L) (x : K) : a.comp f x = a (f x) := rfl

instance : MulAction GQ (Emb K) where
  smul g a := g.toAlgHom.toRingHom.comp a.hom
  one_smul _ := ext fun _ ↦ rfl
  mul_smul _ _ _ := ext fun _ ↦ rfl

@[simp] lemma smul_apply (g : GQ) (a : Emb K) (x : K) : (g • a) x = g (a x) := rfl

lemma smul_comp (g : GQ) (a : Emb L) (f : K →+* L) :
    (g • a).comp f = g • a.comp f := rfl

def alg [CharZero K] : Emb K ≃ (K →ₐ[ℚ] QB) := RingHom.equivRatAlgHom K QB
@[simp] lemma alg_apply [CharZero K] (a : Emb K) (x : K) : alg a x = a x := rfl

variable [NumberField K]

instance : Fintype (Emb K) := Fintype.ofEquiv _ alg.symm

lemma card (K : Type) [Field K] [NumberField K] :
    Fintype.card (Emb K) = Module.finrank ℚ K :=
  (Fintype.card_congr alg).trans (AlgHom.card ..)

instance : Nonempty (Emb K) := Fintype.card_pos_iff.mp (by rw [card]; exact Module.finrank_pos)

lemma trans (a b : Emb K) : ∃ g : GQ, g • a = b := by
  let := a.hom.toAlgebra
  exact ⟨AlgEquiv.ofBijective ((alg b).liftNormal QB) (AlgHom.normal_bijective ℚ QB QB _),
    ext ((alg b).liftNormal_commutes QB)⟩

lemma extend [NumberField L] (a : Emb K) (f : K →+* L) : ∃ b : Emb L, b.comp f = a := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Emb L))
  obtain ⟨g,h⟩ := trans (b.comp f) a
  exact ⟨g • b,h⟩

lemma generator (K : Type) [Field K] [NumberField K] :
    ∃ x : K, Function.Injective (fun a : Emb K ↦ a x) := by
  obtain ⟨x,h⟩ := Field.exists_primitive_element ℚ K
  exact ⟨x,fun {a b} e ↦ alg.injective
    ((Field.primitive_element_iff_algHom_eq_of_eval ℚ QB
      (fun _ ↦ IsAlgClosed.splits _) x (alg a)).mp h (alg b) e)⟩

lemma eventually_smul (a : Emb K) (g : GQ) : ∀ᶠ h in 𝓝 g, h • a = g • a := by
  obtain ⟨x,h⟩ := generator K
  exact (eventually_eval ℚ g (a x)).mono (fun _ e ↦ h e)

end Emb

structure IsPlaceMap {K : Type} [Field K] [NumberField K] (p : Nat.Primes)
    (v : Emb K → V K) : Prop where
  prime : ∀ a, (v a).p = p
  norm_pow : ∀ a : Emb K, ∀ x : K, x ≠ 0 →
    ‖via p (a x)‖ ^ (v a).e = (p.val : ℝ) ^ (-(v a).ord x)
  fiber : ∀ a b, v a = v b ↔ ∃ g : GLoc p, loc p g • a = b
  count : ∀ w : V K, w.p = p → Set.ncard {a | v a = w} = w.e * w.f
  inertia_count : ∀ a, Set.ncard {b | ∃ g ∈ inertia p, loc p g • a = b} = (v a).e

class NFBridge : Prop where
  places (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    ∃ v : Emb K → V K, IsPlaceMap p v
  approx {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (a : Emb K)
    (y : QL p) : (∀ g : GLoc p, loc p g • a = a → g y = y) →
    ∀ ε : ℝ, 0 < ε → ∃ x : K, ‖via p (a x) - y‖ < ε
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
-- === END OAI.NumberTheory.RankCircuits.XL.Seed.NFBridge ===

-- === BEGIN OAI.NumberTheory.ShaAV.AV.Basic ===
section
/-!
# Classical abelian varieties in projective coordinates

This file introduces an abelian variety (`AV`) in the setting of classical
projective varieties (`PV`) over the ambient ℂ. We use *all* field
automorphisms over the base; `Defined` expresses that coordinate conjugation
gives a Galois action on points (respecting the group law in the AV case).
-/

noncomputable section

namespace SAV

open OAI.NumberTheory.ShaFiniteness

/-- An irreducible projective variety with a commutative group structure
whose addition and negation are regular. -/
structure AV extends PV where
  [add : AddCommGroup toPV]
  irred : toPV.Irred
  reg_add : PV.Reg (toPV.prod toPV) toPV fun x => x.1 + x.2
  reg_neg : PV.Reg toPV toPV fun x => -x

instance instAVAdd (X : AV) : AddCommGroup X.pts := X.add

instance : Coe AV PV := ⟨AV.toPV⟩
instance : CoeSort AV Type := ⟨fun X => X.pts⟩

namespace PV

variable (X : PV)

open Classical in
/-- Coordinate conjugation; return the input point if the result lies
outside the variety (we use it only when this doesn't happen). -/
def act (g : AutC) (x : X) : X :=
  if h : ∃ y, X.coord y = g ∘ X.coord x then h.choose else x

/-- Stability under `g` and its inverse. -/
structure Stable (g : AutC) : Prop where
  coord_act (x : X) (i : X.ι) : X.coord (X.act g x) i = g (X.coord x i)
  coord_act_inv (x : X) (i : X.ι) : X.coord (X.act g⁻¹ x) i = g⁻¹ (X.coord x i)

def Defined (F : Amb) : Prop :=
  ∀ ⦃g : AutC⦄, Fixes g F → X.Stable g

/-- Rationality of a point. -/
def Rat (F : Amb) (x : X) : Prop :=
  ∀ i, X.coord x i ∈ F

end PV

namespace AV

variable (X : AV)

structure Stable (g : AutC) : Prop extends X.toPV.Stable g where
  act_add (x y : X) : X.act g (x+y) = X.act g x + X.act g y

def Defined (F : Amb) : Prop :=
  ∀ ⦃g : AutC⦄, Fixes g F → X.Stable g

class Algebraic : Prop where
  exists_defined : ∃ F : Amb, NumberField F ∧ X.Defined F

end AV

variable {F K : Amb} {g h : AutC}

namespace PV

variable {X : PV} {x : X}

theorem act_eq {y : X} (h : X.coord y = g ∘ X.coord x) : X.act g x = y := by
  unfold act
  split
  · rename_i e
    exact X.coord_injective (e.choose_spec.trans h.symm)
  · rename_i he
    exact (he ⟨_,h⟩).elim

theorem stable_of_exists
    (h : ∀ x, ∃ y, X.coord y = g ∘ X.coord x)
    (h' : ∀ x, ∃ y, X.coord y = (g⁻¹ : AutC) ∘ X.coord x) : X.Stable g where
  coord_act x i := by obtain ⟨y,e⟩ := h x; rw [act_eq e, e]; rfl
  coord_act_inv x i := by obtain ⟨y,e⟩ := h' x; rw [act_eq e, e]; rfl

theorem defined_of_exists
    (h : ∀ g : AutC, Fixes g F → ∀ x, ∃ y, X.coord y = g ∘ X.coord x) : X.Defined F :=
  fun _ hg => stable_of_exists (h _ hg) (h _ hg.inv)

@[simp] theorem act_one (X : PV) (x : X) : X.act 1 x = x := act_eq rfl

theorem Stable.mul (hg : X.Stable g) (hh : X.Stable h) : X.Stable (g*h) := by
  apply stable_of_exists
  · exact fun x => ⟨X.act g (X.act h x),
      funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl⟩
  · rw [mul_inv_rev]
    exact fun x => ⟨X.act h⁻¹ (X.act g⁻¹ x),
      funext fun i => by rw [hh.coord_act_inv, hg.coord_act_inv]; rfl⟩

theorem Stable.inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.coord_act_inv, by simpa only [inv_inv] using hg.coord_act⟩

theorem Stable.act_mul (hg : X.Stable g) (hh : X.Stable h) (x : X) :
    X.act (g*h) x = X.act g (X.act h x) :=
  act_eq (funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl)

theorem Stable.act_inv_act (hg : X.Stable g) (x : X) :
    X.act g⁻¹ (X.act g x) = x := by
  rw [← hg.inv.act_mul hg, inv_mul_cancel, act_one]

theorem Stable.act_act_inv (hg : X.Stable g) (x : X) :
    X.act g (X.act g⁻¹ x) = x := by
  rw [← hg.act_mul hg.inv, mul_inv_cancel, act_one]

theorem Stable.bijective (hg : X.Stable g) : Function.Bijective (X.act g) :=
  (Equiv.mk _ _ hg.act_inv_act hg.act_act_inv).bijective

theorem Stable.surjective (hg : X.Stable g) : Function.Surjective (X.act g) :=
  hg.bijective.surjective

theorem Defined.mono (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (hg.mono hFK)

theorem Rat.mono (hx : X.Rat F x) (hFK : F ≤ K) : X.Rat K x :=
  fun i => hFK (hx i)

theorem Rat.act (hx : X.Rat F x) (hg : Fixes g F) : X.act g x = x :=
  act_eq (funext fun i => (hg _ (hx i)).symm)

theorem Defined.rat_iff (h : X.Defined F) : X.Rat F x ↔ ∀ g, Fixes g F → X.act g x = x := by
  refine ⟨fun hx _ hg => hx.act hg, fun hx i => mem_iff_fixed.mpr fun g hg => ?_⟩
  rw [← (h hg).coord_act, hx g hg]

end PV

namespace AV

variable {X : AV}

theorem Stable.act_mul (hg : X.Stable g) (hh : X.Stable h) (x : X) :
    X.act (g*h) x = X.act g (X.act h x) :=
  hg.toStable.act_mul hh.toStable x

theorem Stable.act_zero (hg : X.Stable g) : X.act g 0 = 0 :=
  by exact add_left_cancel (show X.act g 0 + _ = _ from by rw [← hg.act_add, add_zero, add_zero])

def Stable.actEquiv (hg : X.Stable g) : X ≃+ X where
  toFun := X.act g
  invFun := X.act g⁻¹
  left_inv := hg.act_inv_act
  right_inv := hg.act_act_inv
  map_add' := hg.act_add

@[simp] theorem Stable.actEquiv_apply (hg : X.Stable g) (x : X) :
    hg.actEquiv x = X.act g x := rfl

theorem Stable.act_neg (hg : X.Stable g) (x : X) :
    X.act g (-x) = -X.act g x :=
  map_neg hg.actEquiv x

theorem Stable.act_sub (hg : X.Stable g) (x y : X) :
    X.act g (x - y) = X.act g x - X.act g y :=
  map_sub hg.actEquiv x y

theorem Stable.act_nsmul (hg : X.Stable g) (n : ℕ) (x : X) :
    X.act g (n • x) = n • X.act g x :=
  map_nsmul hg.actEquiv n x

theorem Stable.act_zsmul (hg : X.Stable g) (n : ℤ) (x : X) :
    X.act g (n • x) = n • X.act g x :=
  map_zsmul hg.actEquiv n x

theorem Stable.mul (hg : X.Stable g) (hh : X.Stable h) : X.Stable (g*h) :=
  ⟨hg.toStable.mul hh.toStable, fun x y => by
    rw [hg.act_mul hh, hg.act_mul hh, hg.act_mul hh, hh.act_add, hg.act_add]⟩

theorem Stable.inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.toStable.inv, map_add hg.actEquiv.symm⟩

theorem Defined.mono (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (hg.mono hFK)

theorem Defined.pv (h : X.Defined F) : X.toPV.Defined F :=
  fun _ hg => (h hg).toStable

variable {x y : X}

theorem Defined.rat_iff (h : X.Defined F) :
    X.Rat F x ↔ ∀ g, Fixes g F → X.act g x = x :=
  h.pv.rat_iff

theorem Defined.rat_zero (h : X.Defined F) : X.Rat F 0 :=
  h.rat_iff.mpr fun _ hg => (h hg).act_zero

theorem Defined.rat_add (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x+y) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_add, hx.act hg, hy.act hg]

theorem Defined.rat_neg (h : X.Defined F) (hx : X.Rat F x) : X.Rat F (-x) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_neg, hx.act hg]

theorem Defined.rat_sub (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x-y) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_sub, hx.act hg, hy.act hg]

theorem Defined.rat_nsmul (h : X.Defined F) (n : ℕ) (hx : X.Rat F x) :
    X.Rat F (n • x) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_nsmul, hx.act hg]

theorem Defined.algebraic (h : X.Defined F) [NumberField F] : X.Algebraic :=
  ⟨F, inferInstance, h⟩

end AV

theorem PV.Defined.up {X : AV} (hp : X.toPV.Defined F)
    (hadd : ∀ g, Fixes g F → ∀ x y, X.act g (x+y) = X.act g x + X.act g y) :
    X.Defined F :=
  fun g hg => ⟨hp hg, hadd g hg⟩

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.AV.Basic ===

-- === BEGIN OAI.NumberTheory.ShaAV.Statement.Finiteness ===
section

noncomputable section


namespace SAV

/-- Choose an embedding of the algebraic closure of `K` into that of its completion. -/
def Place.lift {K : Type} [Field K] [NumberField K] (v : Place K)
    (k : Type) [Field k] [Algebra k K] : Lift k K v.Completion :=
  Lift.of (IsScalarTower.toAlgHom k K v.Completion)

namespace AbVar

variable {k : Type} [Field k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

/-- Localization at all places of `K`. -/
def localization : A.H1 K →+ (∀ v : Place K, A.H1 v.Completion) :=
  AddMonoidHom.pi fun v => A.res (v.lift k)

def Sha : AddSubgroup (A.H1 K) :=
  (A.localization K).ker

end AbVar

def Theorem1_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (A : AbVar k), Finite (A.Sha k)

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Statement.Finiteness ===

-- === BEGIN OAI.NumberTheory.ShaAV.Statement.Points ===
section
/-!
# Descent of points

Work in one affine chart to reduce to the fixed-element property of the field.
-/


noncomputable section


namespace SAV

open AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k]
variable {X : Over (Spec (.of k))}
variable (A : AbVar k)
variable {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- Scheme points inject after field extension. -/
lemma spec_injective (e : K →ₐ[k] L) :
    Function.Injective (fun p : spec k K ⟶ X => specMap e ≫ p) := by
  intro p q hpq
  obtain ⟨R, _, _, i, f, _, rfl⟩ := point_in_patch p
  letI : Unique (spec k K).left := spec_singleton
  letI : Unique (spec k L).left := spec_singleton
  obtain ⟨g, rfl⟩ := lift_spec_patch i q (by
    rintro _ ⟨y, rfl⟩
    let x : (spec k L).left := default
    replace hpq := congrArg (fun z => z.left x) hpq
    simp only [Over.comp_left, Scheme.Hom.comp_apply] at hpq
    rw [Subsingleton.elim y ((specMap e).left x), ← hpq]
    exact Set.mem_range_self _)
  beta_reduce at hpq
  rw [← Category.assoc, ← specMap_comp, ← Category.assoc (specMap e),
    ← specMap_comp] at hpq
  have h := specMap_patch_injective i hpq
  have eq : f = g := AlgHom.ext fun x => e.injective (DFunLike.congr_fun h x)
  rw [eq]

/-- Descend a point if fixed under a family of field endomorphisms with
fixed elements lying in the smaller field. -/
lemma spec_descent_of_fixed (e : K →ₐ[k] L) {ι : Type*} (s : ι → L →ₐ[k] L)
    (hs : ∀ x, (∀ i, s i x = x) → x ∈ Set.range e)
    (p : spec k L ⟶ X) (h : ∀ i, specMap (s i) ≫ p = p) :
    ∃ q : spec k K ⟶ X, specMap e ≫ q = p := by
  obtain ⟨R, _, _, j, f, _, rfl⟩ := point_in_patch p
  have hr : ∀ x, f x ∈ e.range := by
    intro x
    apply hs
    intro i
    specialize h i
    rw [← Category.assoc, ← specMap_comp] at h
    exact DFunLike.congr_fun (specMap_patch_injective j h) x
  let f' := f.codRestrict _ hr
  let e' := AlgEquiv.ofInjective e e.injective
  let g := e'.symm.toAlgHom.comp f'
  have eq : e.comp g = f :=
    AlgHom.ext fun x => congrArg Subtype.val (e'.apply_symm_apply (f' x))
  exact ⟨specMap g ≫ j, by rw [← Category.assoc, ← specMap_comp, eq]⟩

/-- Inclusion into the algebraic closure as a `k`-algebra homomorphism. -/
abbrev toClosure (k K : Type) [Field k] [Field K] [Algebra k K] :
    K →ₐ[k] AlgebraicClosure K :=
  IsScalarTower.toAlgHom _ _ _

lemma galHom_toClosure (σ : GK K) :
    (galHom k σ).comp (toClosure k K) = toClosure k K :=
  AlgHom.ext σ.commutes

lemma Lift.top_toClosure (f : Lift k K L) :
    f.top.comp (toClosure k K) = (toClosure k L).comp f.base :=
  AlgHom.ext f.comm

/-- Galois descent for a point over the algebraic closure. -/
lemma spec_descent [CharZero K] (p : spec k (AlgebraicClosure K) ⟶ X)
    (h : ∀ σ : GK K, specMap (galHom k σ) ≫ p = p) :
    ∃ q : spec k K ⟶ X, specMap (toClosure k K) ≫ q = p :=
  spec_descent_of_fixed _ _ (fun x => (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr) p h

namespace AbVar

lemma map_injective (f : K →ₐ[k] L) : Function.Injective (A.map f) :=
  spec_injective (X := A.sch) f

lemma act_toClosure (σ : GK K) (P) :
    A.act σ (A.map (toClosure k K) P) = A.map (toClosure k K) P := by
  rw [act, ← map_comp, galHom_toClosure]

lemma map_toClosure (f : Lift k K L) (P) :
    A.map f.top (A.map (toClosure k K) P) =
      A.map (toClosure k L) (A.map f.base P) := by
  rw [← map_comp, f.top_toClosure, map_comp]

lemma descent [CharZero K] (P) (h : ∀ σ : GK K, A.act σ P = P) :
    ∃ Q, A.map (toClosure k K) Q = P :=
  spec_descent (X := A.sch) P h

lemma d_eq_zero_iff [CharZero K] (P) :
    A.d K P = 0 ↔ ∃ Q, A.map (toClosure k K) Q = P := by
  constructor
  · intro h
    apply A.descent
    intro σ
    exact sub_eq_zero.mp (congrArg (fun z => z.val σ) h)
  · rintro ⟨Q, rfl⟩
    apply Subtype.ext; funext σ
    exact sub_eq_zero.mpr (A.act_toClosure σ Q)

end AbVar

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Statement.Points ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Twist.Fixer ===
section
/-!
# Galois correspondence for open subgroups in the ambient-field convention
-/

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Module

section
variable {G X : Type*} [Group G]

lemma index_of_surjective (H : Subgroup G) (f : G → X) (hf : Function.Surjective f)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card X := by
  let F : G ⧸ H → X := Quotient.lift f fun g h e =>
    (he g h).mpr (QuotientGroup.eq.mp (Quotient.sound e))
  have bi : Function.Bijective F := by
    constructor
    · intro g h
      induction g, h using Quotient.inductionOn₂ with
      | _ g h => exact fun e => QuotientGroup.eq.mpr ((he g h).mp e)
    · intro x
      obtain ⟨g,rfl⟩ := hf x
      exact ⟨↑g,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective _ bi)

lemma index_range (H : Subgroup G) (f : G → X)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card (Set.range f) :=
  index_of_surjective H (Set.rangeFactorization f) Set.rangeFactorization_surjective
    fun g h => Subtype.ext_iff.trans (he g h)

end

/-- Fixing subgroup. -/
def fixer (K : Amb) : Subgroup AutC where
  carrier := {g | Fixes g K}
  one_mem' := Fixes.one _
  mul_mem' := Fixes.mul
  inv_mem' := Fixes.inv

variable {K L : Amb} {g h : AutC}

lemma mem_fixer : g ∈ fixer K ↔ Fixes g K := Iff.rfl

lemma fixer_le : fixer K ≤ fixer L ↔ L ≤ K :=
  ⟨fun h _ hx => mem_iff_fixed.mpr fun g hg => h (show g ∈ fixer K from hg) _ hx,
   fun h _ hg => Fixes.mono hg h⟩

lemma fixer_sup (K L : Amb) : fixer (K ⊔ L) = fixer K ⊓ fixer L :=
  Subgroup.ext fun _ => fixes_sup

lemma fixer_bot : fixer ⊥ = ⊤ :=
  top_unique fun _ _ => fixes_bot _

lemma mem_fixer_iff : g⁻¹ * h ∈ fixer K ↔ ∀ x ∈ K, g x = h x := by
  change (∀ x ∈ K, g.symm (h x) = x) ↔ _
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← g.injective.eq_iff, g.apply_symm_apply, eq_comm]

/-- Restriction to a subfield. -/
def embC (K : Amb) (g : AutC) : K →ₐ[ℚ] ℂ :=
  g.toRingHom.toRatAlgHom.comp K.val

lemma embC_apply (x : K) : embC K g x = g x := rfl

lemma embC_eq : embC K g = embC K h ↔ g⁻¹ * h ∈ fixer K := by
  rw [mem_fixer_iff, DFunLike.ext_iff]
  simp only [embC_apply, Subtype.forall]

open Cardinal in
theorem countable_alg (F : Type) [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] :
    Countable F :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ F).trans
    (max_le mk_le_aleph0 le_rfl))

lemma embC_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] : Function.Surjective (embC K) :=
  fun j => by
    have := countable_alg K
    obtain ⟨g,hg⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair K.val.toRingHom j.toRingHom
    exact ⟨g,DFunLike.ext _ _ hg⟩

lemma index_fixer (K : Amb) [NumberField K] : (fixer K).index = finrank ℚ K := by
  rw [index_of_surjective _ _ (embC_surjective K) (fun _ _ => embC_eq),
    Nat.card_eq_fintype_card, AlgHom.card]

instance (K : Amb) [NumberField K] : (fixer K).FiniteIndex :=
  ⟨by rw [index_fixer]; exact finrank_pos.ne'⟩

open Polynomial

/-- Monic polynomial with given simple roots. -/
def rootsPoly (S : Finset ℂ) : ℂ[X] :=
  ∏ x ∈ S, (X - C x)

lemma eval_rootsPoly (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = ∏ x ∈ S, (z - x) := by
  simp [rootsPoly, eval_prod]

lemma eval_rootsPoly_eq_zero (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = 0 ↔ z ∈ S := by
  simp [eval_rootsPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma map_rootsPoly {S T : Finset ℂ} {g : AutC}
    (h : ∀ z, z ∈ S ↔ g z ∈ T) :
    (rootsPoly S).map g.toRingHom = rootsPoly T := by
  unfold rootsPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_nbij' g g.symm (fun z => (h z).mp)
    (fun z hz => (h _).mpr (by rwa [g.apply_symm_apply]))
    (fun _ _ => g.symm_apply_apply _) (fun _ _ => g.apply_symm_apply _)
    (fun z _ => ?_)
  simp

lemma rootsPoly_coeff_mem (H : Subgroup AutC) (S : Finset ℂ)
    (hs : ∀ g ∈ H, ∀ z ∈ S, g z ∈ S) (i : ℕ) :
    (rootsPoly S).coeff i ∈ invariants H := by
  intro g hg
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    apply map_rootsPoly
    intro z
    refine ⟨hs g hg z, fun hz => ?_⟩
    exact g.symm_apply_apply z ▸ hs g⁻¹ (H.inv_mem hg) _ hz
  simpa [coeff_map] using congrArg (fun P => P.coeff i) e

lemma le_fixer_invariants (H : Subgroup AutC) : H ≤ fixer (invariants H) :=
  fun _ hg _ hz => hz _ hg

lemma invariants_le {H : Subgroup AutC} (h : fixer K ≤ H) : invariants H ≤ K :=
  fixer_le.mp (h.trans (le_fixer_invariants H))

/-- Recovery of an open subgroup. -/
lemma fixer_invariants (H : Subgroup AutC) (K : Amb) [NumberField K]
    (h : fixer K ≤ H) : fixer (invariants H) = H := by
  classical
  refine le_antisymm (fun g hg => ?_) (le_fixer_invariants H)
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x : ℂ := pb.gen
  let s := {y | ∃ τ ∈ H, τ x = y}
  have hs : s.Finite := by
    apply (Set.finite_range (fun f : K →ₐ[ℚ] ℂ => f pb.gen)).subset
    rintro _ ⟨τ,_,rfl⟩
    exact ⟨embC K τ,rfl⟩
  let S := hs.toFinset
  have hc : ∀ τ ∈ H, ∀ z ∈ S, τ z ∈ S := by
    intro τ hτ z hz
    obtain ⟨σ,hσ,rfl⟩ := hs.mem_toFinset.mp hz
    exact hs.mem_toFinset.mpr ⟨τ*σ,H.mul_mem hτ hσ,rfl⟩
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    ext i
    rw [coeff_map]
    exact hg _ (rootsPoly_coeff_mem H S hc i)
  have hx : g.toRingHom x ∈ S := by
    rw [← eval_rootsPoly_eq_zero, ← e, eval_map_apply, map_eq_zero,
      eval_rootsPoly_eq_zero]
    exact hs.mem_toFinset.mpr ⟨1,H.one_mem,rfl⟩
  obtain ⟨τ,hτ,eq⟩ := hs.mem_toFinset.mp hx
  have efg : embC K τ = embC K g := pb.algHom_ext eq
  exact (mul_inv_cancel_left τ g) ▸ H.mul_mem hτ (h (embC_eq.mp efg))

lemma padRes_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] (p : Nat.Primes) :
    Function.Surjective (padRes (p := p) K) :=
  fun v => by
    have := countable_alg K
    obtain ⟨e,h⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair_Cp K.val.toRingHom v
    exact ⟨e,DFunLike.ext _ _ h⟩

end OAI.NumberTheory.ShaFiniteness
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Twist.Fixer ===

-- === BEGIN OAI.NumberTheory.ShaAV.Metric.Chord ===
section
/-!
# Chordal estimates

We give the basic Plücker inequalities for the sup-norm chord. In
particular it's ultrametric at nonarchimedean places. Elsewhere we use
a crude max-type triangle inequality instead of needing a metric.
-/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*} (x y z : ι → ℂ)

lemma wedge_comm : w.wedge x y = w.wedge y x := by
  apply w.sup_congr
  intro p
  rw [← w.v.map_neg]
  congr 1
  ring

@[simp] lemma wedge_self : w.wedge x x = 0 := by
  simp only [wedge, mul_comm, sub_self]
  exact w.sup_zero

variable [Finite ι]

lemma wedge_nonneg : 0 ≤ w.wedge x y :=
  w.sup_nonneg _

lemma le_wedge (i j : ι) : w.v (x i * y j - x j * y i) ≤ w.wedge x y :=
  w.le_sup (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1) (i,j)

lemma wedge_eq_zero :
    w.wedge x y = 0 ↔ ∀ i j, x i * y j = x j * y i := by
  simp [wedge, funext_iff, sub_eq_zero]

@[simp] lemma wedge_smul_left (a : ℂ) :
    w.wedge (a • x) y = w.v a * w.wedge x y := by
  unfold wedge
  rw [← sup_smul]
  congr 1
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

@[simp] lemma wedge_smul_right (a : ℂ) :
    w.wedge x (a • y) = w.v a * w.wedge x y := by
  rw [wedge_comm, wedge_smul_left, wedge_comm]

lemma wedge_le : w.wedge x y ≤ w.loss 2 * w.sup x * w.sup y := by
  refine w.sup_le (mul_nonneg (mul_nonneg (w.loss_pos two_pos).le (w.sup_nonneg x)) (w.sup_nonneg y)) ?_
  rintro ⟨i,j⟩
  refine (w.v_sub (x i * y j) (x j * y i)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (w.loss_pos two_pos).le
  · rw [map_mul]; exact mul_le_mul (w.le_sup x i) (w.le_sup y j) (w.v.nonneg _) (w.sup_nonneg x)
  · rw [map_mul]; exact mul_le_mul (w.le_sup x j) (w.le_sup y i) (w.v.nonneg _) (w.sup_nonneg x)

lemma wedge_le_sub : w.wedge x y ≤ w.loss 2 * w.sup (x - y) * w.sup y := by
  have : w.wedge x y = w.wedge (x-y) y := by
    apply w.sup_congr
    intro p
    simp only [Pi.sub_apply]
    congr 1
    ring
  rw [this]
  exact w.wedge_le ..

lemma wedge_le_sub' : w.wedge x y ≤ w.loss 2 * w.sup (x - y) * w.sup x := by
  rw [wedge_comm, sup_sub_comm]
  exact w.wedge_le_sub ..

lemma sup_sub_le_wedge (i : ι) :
    w.sup (y i • x - x i • y) ≤ w.wedge x y := by
  refine w.sup_le (w.wedge_nonneg ..) fun j => ?_
  simpa [mul_comm] using w.le_wedge x y j i

lemma sub_le_wedge {x y : ι → ℂ} {i : ι} (hx : x i = 1) (hy : y i = 1) :
    w.sup (x - y) ≤ w.wedge x y := by
  simpa [hx, hy] using w.sup_sub_le_wedge x y i

lemma wedge_triangle :
    w.wedge x z * w.sup y ≤ w.loss 2 ^ 2 *
      max (w.wedge x y * w.sup z) (w.wedge y z * w.sup x) := by
  cases isEmpty_or_nonempty ι
  · simp only [sup_of_isEmpty, mul_zero, max_self, le_refl]
  obtain ⟨k, hk⟩ := w.exists_eq_sup y
  obtain ⟨⟨i,j⟩, hij⟩ := w.exists_eq_sup
    (fun p : ι × ι => x p.1 * z p.2 - x p.2 * z p.1)
  change w.v (x i * z j - x j * z i) = w.wedge x z at hij
  rw [← hk, ← hij, ← map_mul]
  have : (x i * z j - x j * z i) * y k =
    (x i * y k - x k * y i) * z j - (x j * y k - x k * y j) * z i +
      (y i * z j - y j * z i) * x k := by ring
  rw [this]
  refine (w.v_add _ _).trans ?_
  have hl := (w.loss_pos two_pos).le
  have h1 : w.v ((x i * y k - x k * y i) * z j) ≤ w.wedge x y * w.sup z := by
    rw [map_mul]; exact mul_le_mul (w.le_wedge x y i k) (w.le_sup z j) (w.v.nonneg _) (w.wedge_nonneg x y)
  have h2 : w.v ((x j * y k - x k * y j) * z i) ≤ w.wedge x y * w.sup z := by
    rw [map_mul]; exact mul_le_mul (w.le_wedge x y j k) (w.le_sup z i) (w.v.nonneg _) (w.wedge_nonneg x y)
  have h3 : w.v ((y i * z j - y j * z i) * x k) ≤ w.wedge y z * w.sup x := by
    rw [map_mul]; exact mul_le_mul (w.le_wedge y z i j) (w.le_sup x k) (w.v.nonneg _) (w.wedge_nonneg y z)
  have h12 : w.v ((x i * y k - x k * y i) * z j - (x j * y k - x k * y j) * z i) ≤
      w.loss 2 * (w.wedge x y * w.sup z) :=
    (w.v_sub _ _).trans (mul_le_mul_of_nonneg_left (max_le h1 h2) hl)
  have h1l : 1 ≤ w.loss 2 := w.one_le_loss (by norm_num)
  have h3' : w.v ((y i * z j - y j * z i) * x k) ≤ w.loss 2 * (w.wedge y z * w.sup x) :=
    h3.trans (le_mul_of_one_le_left (mul_nonneg (w.wedge_nonneg y z) (w.sup_nonneg x)) h1l)
  calc _ ≤ w.loss 2 * max (w.loss 2 * (w.wedge x y * w.sup z)) (w.loss 2 * (w.wedge y z * w.sup x)) :=
        mul_le_mul_of_nonneg_left (max_le_max h12 h3') hl
    _ = _ := by rw [← mul_max_of_nonneg _ _ hl]; ring

end OAI.NumberTheory.RankCircuits.EC.World

namespace SAV.PV

variable (X : PV) (w : World) (x y z : X)

lemma chord_comm : X.chord w x y = X.chord w y x := by
  unfold chord
  rw [World.wedge_comm, mul_comm]

@[simp] lemma chord_self : X.chord w x x = 0 := by
  simp [chord]

lemma chord_nonneg : 0 ≤ X.chord w x y := div_nonneg (w.wedge_nonneg ..) (mul_nonneg (X.size_pos w x).le (X.size_pos w y).le)

lemma wedge_coord : w.wedge (X.coord x) (X.coord y) =
    X.chord w x y * X.size w x * X.size w y := by
  unfold chord; rw [mul_assoc, div_mul_cancel₀ _ (mul_pos (X.size_pos w x) (X.size_pos w y)).ne']

@[simp] lemma chord_eq_zero {x y : X} : X.chord w x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hw : w.wedge (X.coord x) (X.coord y) = 0 := by simp [X.wedge_coord, h]
    exact X.ext ((w.wedge_eq_zero ..).mp hw)
  · rintro rfl; exact X.chord_self ..

lemma chord_pos {x y : X} : 0 < X.chord w x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne]; exact ⟨fun h e => h.2 (by simp [e]), fun h => ⟨X.chord_nonneg w x y, fun e => h (X.chord_eq_zero w |>.mp e.symm)⟩⟩

lemma chord_le : X.chord w x y ≤ w.loss 2 := by
  have h : w.wedge (X.coord x) (X.coord y) ≤ w.loss 2 * X.size w x * X.size w y :=
    w.wedge_le ..
  exact (div_le_iff₀ (mul_pos (X.size_pos w x) (X.size_pos w y))).mpr (by simpa [mul_assoc] using h)

lemma sup_coord : w.sup (X.coord x) = X.size w x := rfl

lemma chord_triangle :
    X.chord w x z ≤ w.loss 2 ^ 2 * max (X.chord w x y) (X.chord w y z) := by
  have h := w.wedge_triangle (X.coord x) (X.coord y) (X.coord z)
  have hx := X.size_pos w x; have hy := X.size_pos w y; have hz := X.size_pos w z
  have h1 : w.wedge (X.coord x) (X.coord z) * X.size w y =
      X.chord w x z * (X.size w x * X.size w y * X.size w z) := by rw [X.wedge_coord]; ring
  have h2 : w.wedge (X.coord x) (X.coord y) * X.size w z =
      X.chord w x y * (X.size w x * X.size w y * X.size w z) := by rw [X.wedge_coord]; ring
  have h3 : w.wedge (X.coord y) (X.coord z) * X.size w x =
      X.chord w y z * (X.size w x * X.size w y * X.size w z) := by rw [X.wedge_coord]; ring
  change w.wedge (X.coord x) (X.coord z) * X.size w y ≤
    w.loss 2 ^ 2 * max (w.wedge (X.coord x) (X.coord y) * X.size w z)
      (w.wedge (X.coord y) (X.coord z) * X.size w x) at h
  have hP : 0 < X.size w x * X.size w y * X.size w z := mul_pos (mul_pos hx hy) hz
  rw [h1, h2, h3, ← max_mul_of_nonneg _ _ hP.le] at h
  rw [← mul_assoc (w.loss 2 ^ 2)] at h
  exact le_of_mul_le_mul_right h hP

lemma chord_triangle_ultra [Mist.Ultra w.v] :
    X.chord w x z ≤ max (X.chord w x y) (X.chord w y z) := by
  simpa [w.loss_ultra] using X.chord_triangle w x y z

lemma minor_le_chord (i j : X.ι) :
    w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i) ≤
      X.chord w x y * X.size w x * X.size w y := by
  rw [← X.wedge_coord]; exact w.le_wedge ..

lemma wedge_rep (a b : ℂ) :
    w.wedge (a • X.coord x) (b • X.coord y) =
      X.chord w x y * w.sup (a • X.coord x) * w.sup (b • X.coord y) := by
  rw [w.wedge_smul_left, w.wedge_smul_right, X.wedge_coord,
    w.sup_smul, w.sup_smul, X.sup_coord, X.sup_coord]
  ring

lemma chord_le_sub (a b : ℂ) :
    X.chord w x y * w.sup (a • X.coord x) ≤
      w.loss 2 * w.sup (a • X.coord x - b • X.coord y) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul, sub_zero]
    exact mul_le_mul_of_nonneg_right (X.chord_le w x y) (w.sup_nonneg _)
  exact le_of_mul_le_mul_right (by rw [← X.wedge_rep]; exact w.wedge_le_sub ..)
    (show 0 < w.sup (b • X.coord y) by
      rw [w.sup_smul]; exact mul_pos (w.v.pos_iff.mpr hb) (X.size_pos w y))

lemma coord_le_chord (i : X.ι) :
    w.v (X.coord x i) / X.size w x ≤
      w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) := by
  obtain ⟨j, hj⟩ := X.exists_peak w y
  have h := w.v_add
    (X.coord x i * X.coord y j - X.coord x j * X.coord y i)
    (X.coord x j * X.coord y i)
  rw [sub_add_cancel] at h
  have hx := X.size_pos w x; have hy := X.size_pos w y
  have h1 : w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i) ≤
      (X.chord w x y) * (X.size w x * X.size w y) := by simpa [mul_assoc] using X.minor_le_chord w x y i j
  have h2 : w.v (X.coord x j * X.coord y i) ≤
      (w.v (X.coord y i) / X.size w y) * (X.size w x * X.size w y) := by
    rw [map_mul]
    calc w.v (X.coord x j) * w.v (X.coord y i)
        ≤ X.size w x * w.v (X.coord y i) := mul_le_mul_of_nonneg_right (X.le_size w x j) (w.v.nonneg _)
      _ = (w.v (X.coord y i) / X.size w y) * (X.size w x * X.size w y) := by field_simp
  have h3 : w.v (X.coord x i) * X.size w y ≤
      w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) * (X.size w x * X.size w y) := by
    rw [← hj.eq, ← map_mul]
    calc _ ≤ w.loss 2 * max (w.v (X.coord x i * X.coord y j - X.coord x j * X.coord y i))
              (w.v (X.coord x j * X.coord y i)) := h
      _ ≤ w.loss 2 * max ((X.chord w x y) * (X.size w x * X.size w y))
              ((w.v (X.coord y i) / X.size w y) * (X.size w x * X.size w y)) :=
            mul_le_mul_of_nonneg_left (max_le_max h1 h2) (w.loss_pos two_pos).le
      _ = _ := by rw [← max_mul_of_nonneg _ _ (mul_pos hx hy).le, hj.eq]; ring
  rw [div_le_iff₀ hx]
  have h4 : w.v (X.coord x i) * X.size w y ≤
      (w.loss 2 * max (X.chord w x y) (w.v (X.coord y i) / X.size w y) * X.size w x) * X.size w y := by
    linarith [h3]
  exact le_of_mul_le_mul_right h4 hy

lemma Peak.of_chord_lt_one {X : PV} {w : World} [Mist.Ultra w.v] {x y : X} {i : X.ι}
    (hx : X.Peak w x i) (h : X.chord w x y < 1) : X.Peak w y i := by
  unfold Peak
  have h1 := X.coord_le_chord w x y i
  rw [w.loss_ultra, one_mul, hx.eq, div_self (X.size_pos w x).ne'] at h1
  have hle : w.v (X.coord y i) / X.size w y ≤ 1 := (div_le_one (X.size_pos w y)).mpr (X.le_size w y i)
  have hge : 1 ≤ w.v (X.coord y i) / X.size w y := by
    by_contra hlt; push_neg at hlt
    have : max (X.chord w x y) (w.v (X.coord y i) / X.size w y) < 1 := max_lt h hlt
    linarith
  exact (div_eq_one_iff_eq (X.size_pos w y).ne').mp (le_antisymm hle hge)

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.Metric.Chord ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Divisor ===
section

noncomputable section


namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Filter Real

/-- Radius data: allowed log-norms indexed by places. -/
structure Divisor (K : Type*) [Field K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v in cofinite, val v = 0
  consistent : ∀ {v w : Place K}, v.abs = w.abs → val v = val w
  realized : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖ = exp (val (.fin v))

namespace Divisor

section
omit [NumberField K]

instance : CoeFun (Divisor K) fun _ => Place K → ℝ := ⟨val⟩

lemma injective : Function.Injective (α := Divisor K) val := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

lemma ext {a b : Divisor K} (h : ∀ v, a v = b v) : a = b :=
  injective (funext h)


instance : Zero (Divisor K) := ⟨{
  val := fun _ => 0
  cofinite := by simp
  consistent := by simp
  realized := fun _ => ⟨1, by simp⟩
}⟩

instance : Add (Divisor K) := ⟨fun a b => {
  val := fun v => a v + b v
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    obtain ⟨y,hy⟩ := b.realized v
    exact ⟨x*y, by rw [map_mul, norm_mul, hx, hy, exp_add]⟩
}⟩

instance : Neg (Divisor K) := ⟨fun a => {
  val := fun v => -a v
  cofinite := by simpa using a.cofinite
  consistent := by intro _ _ h; rw [a.consistent h]
  realized := by
    intro v
    obtain ⟨x,hx⟩ := a.realized v
    exact ⟨x⁻¹, by rw [map_inv₀, norm_inv, hx, exp_neg]⟩
}⟩

variable (a b : Divisor K) (v : Place K)
@[simp] lemma zero_apply : (0 : Divisor K) v = 0 := rfl
@[simp] lemma add_apply : (a+b) v = a v + b v := rfl
@[simp] lemma neg_apply : (-a) v = -a v := rfl

instance : AddCommGroup (Divisor K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add := (by intros; apply Divisor.ext; intro v; simp); add_zero := (by intros; apply Divisor.ext; intro v; simp); add_assoc := (by intros; apply Divisor.ext; intro v; simp [add_assoc]); add_comm := (by intros; apply Divisor.ext; intro v; simp [add_comm])
  neg_add_cancel := (by intros; apply Divisor.ext; intro v; simp)

def eval (v : Place K) : Divisor K →+ ℝ where
  toFun a := a v
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma eval_apply : eval v a = a v := rfl

@[simp] lemma sub_apply : (a-b) v = a v - b v := map_sub (eval v) a b
@[simp] lemma nsmul_apply (n : ℕ) : (n • a) v = n • a v := map_nsmul (eval v) n a
@[simp] lemma zsmul_apply (n : ℤ) : (n • a) v = n • a v := map_zsmul (eval v) n a
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := map_sum (eval v) f s

instance : LE (Divisor K) := ⟨fun a b => a.val ≤ b.val⟩
instance : LT (Divisor K) := ⟨fun a b => a.val < b.val⟩

instance : Max (Divisor K) := ⟨fun a b => {
  val := fun v => max (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases max_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Min (Divisor K) := ⟨fun a b => {
  val := fun v => min (a v) (b v)
  cofinite := by filter_upwards [a.cofinite, b.cofinite]; simp +contextual
  consistent := by intro _ _ h; rw [a.consistent h, b.consistent h]
  realized := by
    intro v
    rcases min_choice (a (.fin v)) (b (.fin v)) with h|h
    · rw [h]; exact a.realized v
    · rw [h]; exact b.realized v
}⟩

instance : Lattice (Divisor K) :=
  injective.lattice _ .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid (Divisor K) :=
  Function.Injective.isOrderedAddMonoid val (fun _ _ => rfl) .rfl

lemma le_iff : a ≤ b ↔ ∀ v, a v ≤ b v := .rfl

@[simp] lemma sup_apply : (a ⊔ b) v = max (a v) (b v) := rfl
@[simp] lemma inf_apply : (a ⊓ b) v = min (a v) (b v) := rfl

lemma arch_fin_ne (σ : Arch K) (w : FinPlace K) :
    (Place.arch σ).abs ≠ (Place.fin w).abs := by
  intro h
  have : (w.1.val : ℝ) = (w.1.val : ℝ)⁻¹ := by
    simpa [cp_norm_p] using congr($h (w.1.val : K))
  have hgt : (1:ℝ) < w.1.val := by exact_mod_cast w.1.prop.one_lt
  exact ((inv_lt_one_of_one_lt₀ hgt).trans hgt).ne' this

/-- The predicate that the divisor covers an element. -/
def Cost (a : Divisor K) (x : K) := ∀ v : Place K, v.abs x ≤ exp (a v)

@[simp] lemma cost_zero : a.Cost 0 := fun v => by rw [map_zero]; positivity
@[simp] lemma cost_neg {x : K} : a.Cost (-x) ↔ a.Cost x := by simp [Cost]

lemma Cost.mono {a b : Divisor K} {x : K} (h : a.Cost x) (hle : a ≤ b) :
    b.Cost x := fun v => (h v).trans (exp_le_exp.mpr (hle v))


lemma Cost.mul {a b : Divisor K} {x y : K} (hx : a.Cost x) (hy : b.Cost y) :
    (a+b).Cost (x*y) := by
  intro v
  rw [map_mul, add_apply, exp_add]
  exact mul_le_mul (hx v) (hy v) (v.abs.nonneg _) (exp_pos _).le

end

def degree : Divisor K →+ ℝ where
  toFun a := psum a
  map_zero' := by simp [psum]
  map_add' a b := psum_add a.cofinite b.cofinite

/-- Degree, divided by [K:ℚ]. -/
def deg (a : Divisor K) : ℝ := degree a

lemma deg_def (a : Divisor K) : a.deg = psum a := rfl

@[simp] lemma degree_apply (a : Divisor K) : degree a = a.deg := rfl
@[simp] lemma deg_zero : (0 : Divisor K).deg = 0 := map_zero degree
@[simp] lemma deg_add (a b : Divisor K) : (a+b).deg = a.deg + b.deg := map_add degree a b
@[simp] lemma deg_neg (a : Divisor K) : (-a).deg = -a.deg := map_neg degree a
@[simp] lemma deg_sub (a b : Divisor K) : (a-b).deg = a.deg - b.deg := map_sub degree a b
@[simp] lemma deg_sum {ι : Type*} (s : Finset ι) (f : ι → Divisor K) :
    (∑ i ∈ s, f i).deg = ∑ i ∈ s, (f i).deg := map_sum degree f s

lemma deg_mono : Monotone (deg (K := K)) :=
  fun a b h => psum_mono a.cofinite b.cofinite h


/-- Log absolute value. Sends zero to zero. -/
def prin (x : K) : Divisor K where
  val v := log (v.abs x)
  cofinite := cofinite_log x
  consistent := by intro _ _ h; rw [h]
  realized v := by
    by_cases h : x = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨x, (exp_log ((Place.fin v).abs.pos h)).symm⟩

lemma prin_apply (x : K) (v : Place K) : prin x v = log (v.abs x) := rfl
@[simp] lemma prin_zero : prin (0:K) = 0 := by apply Divisor.ext; intro v; simp [prin_apply]
@[simp] lemma prin_one : prin (1:K) = 0 := by apply Divisor.ext; intro v; simp [prin_apply]
@[simp] lemma prin_neg (x : K) : prin (-x) = prin x := by apply Divisor.ext; intro v; simp [prin_apply]
@[simp] lemma prin_inv (x : K) : prin (x⁻¹) = -prin x := by apply Divisor.ext; intro v; simp [prin_apply]
@[simp] lemma prin_pow (x : K) (n : ℕ) : prin (x^n) = n • prin x := by
  apply Divisor.ext; intro v; simp [prin_apply, log_pow]

lemma prin_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : prin (x*y) = prin x + prin y := by
  apply Divisor.ext; intro v
  rw [prin_apply, map_mul, log_mul (v.abs.pos hx).ne' (v.abs.pos hy).ne']
  rfl

lemma cost_iff {a : Divisor K} {x : K} (hx : x ≠ 0) : a.Cost x ↔ prin x ≤ a :=
  forall_congr' fun v => (log_le_iff_le_exp (v.abs.pos hx)).symm

lemma cost_prin (x : K) : (prin x).Cost x := by
  classical
  exact if hx : x = 0 then by simp [hx] else (cost_iff hx).mpr le_rfl


@[simp] lemma deg_prin (x : K) : (prin x).deg = 0 := psum_log x

lemma Cost.deg_nonneg {a : Divisor K} {x : K} (h : a.Cost x) (hx : x ≠ 0) : 0 ≤ a.deg := by
  simpa using deg_mono ((cost_iff hx).mp h)

def arch' (r : ℝ) : Divisor K where
  val
    | .arch _ => r
    | .fin _ => 0
  cofinite := (cofinite_place _).mpr (Eventually.of_forall fun _ => rfl)
  consistent := by
    rintro (σ|v) (τ|w) h
    · rfl
    · exact (arch_fin_ne _ _ h).elim
    · exact (arch_fin_ne _ _ h.symm).elim
    · rfl
  realized _ := ⟨1, by simp⟩

/-- Archimedean twist. -/
def arch : ℝ →+ Divisor K where
  toFun := arch'
  map_zero' := by apply Divisor.ext; intro v; cases v <;> rfl
  map_add' x y := by apply Divisor.ext; intro v; cases v <;> simp [arch']

@[simp] lemma arch_arch (r : ℝ) (σ : Arch K) : arch r (.arch σ) = r := rfl
@[simp] lemma arch_fin (r : ℝ) (v : FinPlace K) : arch r (.fin v) = 0 := rfl

lemma arch_mono : Monotone (arch (K := K)) := by
  intro x y h v
  cases v <;> simp [h]

@[simp] lemma deg_arch (r : ℝ) : (arch (K := K) r).deg = r := by
  rw [deg_def, psum_finite ∅ (by simp)]
  simp [Arch, Embeddings.card, Module.finrank_pos.ne']


lemma cost_arch {r : ℝ} {x : K} :
    (arch r).Cost x ↔ IsIntegral ℤ x ∧ ∀ σ : Arch K, ‖σ x‖ ≤ exp r := by
  constructor
  · intro h
    exact ⟨integral_of_fin fun p v => by
      have hv := h (.fin ⟨p, v⟩)
      rw [arch_fin, exp_zero, show Place.abs (Conjectures.Bsd.ShaAvCoarseV1.Place.fin ⟨p, v⟩) x = ‖v x‖ from Place.fin_abs ⟨p, v⟩ x] at hv
      exact hv, fun σ => h (.arch σ)⟩
  · rintro ⟨hx,h⟩ (σ|v)
    · exact h σ
    · rw [arch_fin, exp_zero, show Place.abs (Conjectures.Bsd.ShaAvCoarseV1.Place.fin v) x = ‖v.2 x‖ from Place.fin_abs v x]
      exact finEmb_norm_le_one v.2 ⟨x, hx⟩

lemma cost_sum {a : Divisor K} {ι : Type*} (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, a.Cost (x i)) :
    (a + arch (log s.card)).Cost (∑ i ∈ s, x i) := by
  rcases Finset.eq_empty_or_nonempty s with rfl|hne
  · simp
  rintro (σ|v)
  · rw [add_apply, arch_arch, show Place.abs (Conjectures.Bsd.ShaAvCoarseV1.Place.arch σ) _ = ‖σ _‖ from rfl, map_sum, exp_add, exp_log (by exact_mod_cast hne.card_pos)]
    refine (norm_sum_le ..).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => hx i hi (.arch σ)
  · rw [add_apply, arch_fin, add_zero, show Place.abs (Conjectures.Bsd.ShaAvCoarseV1.Place.fin v) _ = ‖v.2 _‖ from rfl, map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le fun i hi =>
      hx i hi (.fin v)

lemma Cost.add {a : Divisor K} {x y : K} (hx : a.Cost x) (hy : a.Cost y) :
    (a + arch (log 2)).Cost (x+y) := by
  simpa using cost_sum Finset.univ ![x,y] (by intro i _; fin_cases i <;> assumption)


/-- Smallest nonnegative divisor covering x. -/
def bill (x : K) : Divisor K := prin x ⊔ 0

lemma bill_nonneg (x : K) : 0 ≤ bill x := le_sup_right

lemma cost_bill (x : K) : (bill x).Cost x := (cost_prin x).mono le_sup_left

lemma Cost.bill_le {a : Divisor K} {x : K} (h : a.Cost x) (ha : 0 ≤ a) :
    bill x ≤ a := by
  refine sup_le ?_ ha
  by_cases hx : x = 0
  · simpa [hx] using ha
  exact (cost_iff hx).mp h

@[simp] lemma bill_zero : bill (0:K) = 0 := by simp [bill]
@[simp] lemma bill_one : bill (1:K) = 0 := by simp [bill]
@[simp] lemma bill_neg (x : K) : bill (-x) = bill x := by simp [bill]

lemma bill_inv (x : K) : bill x⁻¹ = bill x - prin x := by
  apply Divisor.ext; intro v
  simp [bill]
  rcases le_total (prin x v) 0 with h|h <;> simp [h]

@[simp] lemma bill_pow (x : K) (n : ℕ) : bill (x^n) = n • bill x := by
  apply Divisor.ext; intro v
  simp [bill, nsmul_eq_mul, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

lemma bill_mul_le (x y : K) : bill (x*y) ≤ bill x + bill y :=
  ((cost_bill x).mul (cost_bill y)).bill_le (add_nonneg (bill_nonneg x) (bill_nonneg y))

lemma bill_apply (x : K) (v : Place K) : bill x v = posLog (v.abs x) := by
  simp [bill, prin_apply, posLog, max_comm]


lemma ht_eq (x : K) : ht x = (bill x).deg := by simp only [ht, ← bill_apply, deg_def]

lemma Cost.ht_le {a : Divisor K} {x : K} (h : a.Cost x) (ha : 0 ≤ a) :
    ht x ≤ a.deg := by
  rw [ht_eq]; exact deg_mono (h.bill_le ha)

end Divisor
open Divisor

lemma ht_nonneg (x : K) : 0 ≤ ht x :=
  psum_nonneg fun _ => posLog_nonneg

@[simp] lemma ht_zero : ht (0:K) = 0 := by simp [ht_eq]
@[simp] lemma ht_one : ht (1:K) = 0 := by simp [ht_eq]
@[simp] lemma ht_neg (x : K) : ht (-x) = ht x := by simp [ht_eq]
@[simp] lemma ht_inv (x : K) : ht x⁻¹ = ht x := by simp [ht_eq, bill_inv]
@[simp] lemma ht_pow (x : K) (n : ℕ) : ht (x^n) = n * ht x := by
  rw [ht_eq, ht_eq, bill_pow, ← nsmul_eq_mul]
  exact map_nsmul degree _ _

lemma ht_mul_le (x y : K) : ht (x*y) ≤ ht x + ht y := by
  simpa [ht_eq] using deg_mono (bill_mul_le x y)

lemma ht_div_le (x y : K) : ht (x/y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using ht_mul_le x y⁻¹

lemma Divisor.log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases n with _|n
  · simp
  · exact log_nonneg (by exact_mod_cast Nat.succ_pos n)


lemma ht_sum_le {ι : Type*} (s : Finset ι) (x : ι → K) :
    ht (∑ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) + log s.card := by
  have h i (hi : i ∈ s) : (∑ j ∈ s, bill (x j)).Cost (x i) :=
    (cost_bill _).mono (Finset.single_le_sum (fun j _ => bill_nonneg (x j)) hi)
  have h' := (cost_sum s x h).ht_le (add_nonneg (Finset.sum_nonneg fun _ _ => bill_nonneg _)
    (by simpa using arch_mono (K:=K) (log_nat_nonneg s.card)))
  simpa [ht_eq] using h'

lemma ht_add_le (x y : K) : ht (x+y) ≤ ht x + ht y + log 2 := by
  simpa using ht_sum_le Finset.univ ![x,y]

lemma ht_sub_le (x y : K) : ht (x-y) ≤ ht x + ht y + log 2 := by
  simpa [sub_eq_add_neg] using ht_add_le x (-y)

lemma Divisor.bill_natCast (n : ℕ) : bill (n:K) = arch (log n) := by
  apply Divisor.ext; intro v
  cases v with
  | arch σ =>
    rw [bill_apply, arch_arch, show Place.abs (Conjectures.Bsd.ShaAvCoarseV1.Place.arch σ) (n:K) = ‖σ (n:K)‖ from rfl, map_natCast, Complex.norm_natCast]
    exact (max_eq_right (log_nat_nonneg n))
  | fin v =>
    rw [bill_apply, show Place.abs (Conjectures.Bsd.ShaAvCoarseV1.Place.fin v) (n:K) = ‖v.2 (n:K)‖ from rfl, arch_fin]
    apply max_eq_left
    exact log_nonpos (norm_nonneg _)
      (by simpa using finEmb_norm_le_one v.2 n)

lemma ht_natCast (n : ℕ) : ht (n:K) = log n := by simp [ht_eq, bill_natCast]

lemma ht_intCast (n : ℤ) : ht (n:K) = log n := by
  cases n with
  | ofNat => simpa using ht_natCast _
  | negSucc n =>
    rw [Int.negSucc_eq, Int.cast_neg, ht_neg, Int.cast_neg, log_neg_eq_log]
    exact_mod_cast ht_natCast (K:=K) (n+1)

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Divisor ===

end Conjectures.Bsd.ShaAvCoarsePoincareDescent
