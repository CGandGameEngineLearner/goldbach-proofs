import Mathlib
import Conjectures.LanglandsBridges.V4IntegralInnerTwistTrivialization
import Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness
import Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift
open Filter Topology TMA EnvB ITw ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3.FrobWork
namespace TwistJ
noncomputable section
open IsLocalRing

namespace UR

variable {F K : Type} [Field F] [Field K]
variable {L : IntermediateField F (B F)} {V : ValuationSubring (B F)}

def A (L : IntermediateField F (B F)) (V : ValuationSubring (B F)) : Subring (B F) := by
  let S : Set (B F) := {x | ∀ g : G F, g x ∈ L ∧ g x ∈ V}
  refine Subring.mk' S ⟨⟨S,?_⟩,?_⟩ ⟨⟨⟨S,?_⟩,?_⟩,?_⟩ rfl rfl
  · intro a b h k g
    rw [map_mul]
    exact ⟨mul_mem (h g).1 (k g).1,mul_mem (h g).2 (k g).2⟩
  · intro g; rw [map_one];exact ⟨one_mem _,one_mem _⟩
  · intro a b h k g
    rw [map_add]
    exact ⟨add_mem (h g).1 (k g).1,add_mem (h g).2 (k g).2⟩
  · intro g; rw [map_zero];exact ⟨zero_mem _,zero_mem _⟩
  · intro a h g
    rw [map_neg]
    exact ⟨neg_mem (h g).1,neg_mem (h g).2⟩

abbrev D (V : ValuationSubring (B F)) := A (⊤ : IntermediateField F (B F)) V

def act (L : IntermediateField F (B F)) (V : ValuationSubring (B F)) (g : G F) :
    A L V →+* A L V :=
  (g.toRingHom.comp (A L V).subtype).codRestrict _ (fun x h => x.property (h * g))

def intoV (L : IntermediateField F (B F)) (V : ValuationSubring (B F)) : A L V →+* V :=
  (A L V).subtype.codRestrict V (fun x => (x.property 1).2)
def red (L : IntermediateField F (B F)) (V : ValuationSubring (B F)) : A L V →+* ResidueField V :=
  (residue V).comp (intoV L V)

lemma inert (g : G F) (hp : ∀ x : D V, red ⊤ V (act ⊤ V g x) = red ⊤ V x) :
    g ∈ (V.inertiaSubgroup F).map (V.decompositionSubgroup F).subtype := by
  apply (Exc4.inertia V g).mpr
  intro x hx
  obtain ⟨y,z,hz,ey,hy,hz'⟩ := fraction_all V ⟨x,hx⟩
  let b : D V := ⟨y.val,fun σ => ⟨by simp,hy σ⟩⟩
  let d : D V := ⟨z.val,fun σ => ⟨by simp,hz' σ⟩⟩
  let b' := intoV ⊤ V (act ⊤ V g b)
  let d' := intoV ⊤ V (act ⊤ V g d)
  have rb : residue V b' = residue V y := hp b
  have rd : residue V d' = residue V z := hp d
  have hn : residue V d' ≠ 0 := rd ▸ (hz.map (residue V)).ne_zero
  have hu := isUnit_of_map_unit (residue V) d' (isUnit_iff_ne_zero.mpr hn)
  let a : V := b' * ↑hu.unit⁻¹
  have ha : a * d' = b' := by
    change (b' * ↑hu.unit⁻¹) * ↑hu.unit = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  have eq : a.val = g x := by
    apply mul_right_cancel₀ (hu.map V.subtype).ne_zero
    change V.subtype a * V.subtype d' = g x * V.subtype d'
    rw [← map_mul, ha]
    change g y.val = g x * g z.val
    rw [← map_mul, ← ey]
    rfl
  have hr : residue V a = residue V ⟨x,hx⟩ := by
    apply mul_right_cancel₀ hn
    rw [← map_mul, ha, rb, rd, ← map_mul, ey]
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff] at hr
  rw [←eq]
  exact hr

/- The linear-form orbit argument here extends the construction in
Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift to relative subgroups. -/
section Orbit
variable {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S]

def linForm (x : ι → R) : MvPolynomial ι R :=
  ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i

lemma linForm_inj : Function.Injective (linForm (ι := ι) (R := R)) := by
  classical
  intro x y h
  funext i
  have he := congrArg (MvPolynomial.eval (fun j => if i = j then (1 : R) else 0)) h
  simpa [linForm] using he

def bundle (U : Finset (ι → R)) : Polynomial (MvPolynomial ι R) :=
  ∏ u ∈ U, (Polynomial.X - Polynomial.C (linForm u))

lemma bundle_map (U : Finset (ι → R)) (f : R →+* S) :
    (bundle U).map (MvPolynomial.map f) =
    ∏ u ∈ U, (Polynomial.X - Polynomial.C (linForm (fun i => f (u i)))) := by
  simp only [bundle, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  simp only [linForm,map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.map_X]

lemma bundle_root [IsDomain S] (U : Finset (ι → R)) (f : R →+* S) (v : ι → S) :
    ((bundle U).map (MvPolynomial.map f)).eval (linForm v) = 0 ↔
      ∃ u ∈ U, v = fun i => f (u i) := by
  rw [bundle_map, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
    linForm_inj.eq_iff]

def trn (g : G F) (x : ι → A L V) : ι → A L V := fun i => act L V g (x i)

lemma finite_tuple (H : Subgroup (G F)) (x : ι → A L V) :
    (Set.range (fun g : H => trn g.val x)).Finite := by
  classical
  let W : ι → Set (A L V) := fun i =>
    (A L V).subtype ⁻¹' (↑((minpoly F (x i).val).aroots (B F)).toFinset : Set (B F))
  have hW (i : ι) : (W i).Finite :=
    Finset.finite_toSet _ |>.preimage (A L V).subtype_injective.injOn
  apply (Set.Finite.pi' hW).subset
  rintro _ ⟨σ,rfl⟩ i
  change σ.val (x i).val ∈ ((minpoly F (x i).val).aroots (B F)).toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
  change Polynomial.aeval (σ.val.toAlgHom (x i).val) (minpoly F (x i).val) = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

def tuples (H : Subgroup (G F)) (x : ι → A L V) : Finset (ι → A L V) :=
  (finite_tuple H x).toFinset

lemma mem_tuples (H : Subgroup (G F)) (x y : ι → A L V) :
    y ∈ tuples H x ↔ ∃ g : H, trn g.val x = y := Set.Finite.mem_toFinset _

lemma self_tuple (H : Subgroup (G F)) (x : ι → A L V) : x ∈ tuples H x :=
  (mem_tuples _ _ _).mpr ⟨1,rfl⟩

lemma bundle_fixed (H : Subgroup (G F)) (x : ι → A L V) (s : H) (n : ℕ) (d : ι →₀ ℕ) :
    let z := ((bundle (tuples H x)).coeff n).coeff d
    s.val z.val = z.val := by
  have eq : (bundle (tuples H x)).map (MvPolynomial.map (act L V s.val)) =
      bundle (tuples H x) := by
    rw [bundle_map,bundle]
    refine Finset.prod_bij (fun u _ => trn s.val u) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨g,rfl⟩ := (mem_tuples _ _ _).mp hu
      exact (mem_tuples _ _ _).mpr ⟨s * g,rfl⟩
    · intro u hu v hv he
      funext i
      apply Subtype.ext
      apply s.val.injective
      exact congrArg Subtype.val (congrFun he i)
    · intro v hv
      obtain ⟨g,rfl⟩ := (mem_tuples _ _ _).mp hv
      refine ⟨_,(mem_tuples H x _).mpr ⟨s⁻¹ * g,rfl⟩,?_⟩
      change trn (s * (s⁻¹ * g)).val x = trn g.val x
      rw [mul_inv_cancel_left]
    · intro u hu
      rfl
  have h := congrArg (fun P : Polynomial (MvPolynomial ι (A L V)) =>
    (P.coeff n).coeff d) eq
  simp only [Polynomial.coeff_map, MvPolynomial.coeff_map] at h
  exact congrArg Subtype.val h
end Orbit

lemma fixed_to_pow (p : ℕ) [Fact p.Prime] [CharP F p]
    (x : B F) (h : ∀ s : L.fixingSubgroup, s.val x = x) :
    ∃ n : ℕ, x ^ p ^ n ∈ L := by
  classical
  have : Algebra.IsAlgebraic L (B F) := Algebra.IsAlgebraic.tower_top (K := F) L
  have : CharP L p := charP_of_injective_ringHom (algebraMap F L).injective p
  suffices hw : ∃ n : ℕ, x ^ p ^ n ∈ (algebraMap L (B F)).range by
    obtain ⟨n,y,hy⟩ := hw
    exact ⟨n,hy ▸ y.property⟩
  apply (minpoly.natSepDegree_eq_one_iff_pow_mem p).mp
  rw [Polynomial.natSepDegree_eq_of_isAlgClosed (B F), Finset.card_eq_one]
  refine ⟨x,?_⟩
  ext y
  simp only [Multiset.mem_toFinset,Polynomial.mem_aroots,Finset.mem_singleton]
  have ha : IsAlgebraic L x := Algebra.IsAlgebraic.isAlgebraic x
  constructor
  · rintro ⟨_,hy⟩
    obtain ⟨σ,e⟩ := minpoly.exists_algEquiv_of_root' ha hy
    have ht : σ.restrictScalars F ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      exact σ.commutes ⟨z,hz⟩
    exact e.symm.trans (h ⟨_,ht⟩)
  · rintro rfl
    exact ⟨minpoly.ne_zero ha.isIntegral,minpoly.aeval L _⟩

lemma move_sep (p : ℕ) [Fact p.Prime] [CharP F p] [Normal F L]
    (hi : ∀ g ∈ V.inertiaSubgroup F, ∀ y ∈ L, g.val y = y)
    (g : G F) (x : B F) (hx : x ∈ L) (hg : g x ≠ x) :
    ∃ y : A L V, red L V (act L V g y) ≠ red L V y := by
  classical
  have : CompactSpace (G F) := compact_aut F
  have : CharP (B F) p := charP_of_injective_ringHom (algebraMap F (B F)).injective p
  have hp : (ringChar (B F)).Prime := by rw [ringChar.eq (B F) p];exact Fact.out
  have : CharP (ResidueField V) p := CharP.congr _ ((residue_characteristic V hp).trans
    (ringChar.eq (B F) p))
  by_contra! hu
  let r := red (⊤ : IntermediateField F (B F)) V
  let t := r.comp (act ⊤ V g)
  have fx (z : D V) (hz : ∀ s : L.fixingSubgroup, s.val z.val = z.val) : t z = r z := by
    obtain ⟨n,hn⟩ := fixed_to_pow p _ hz
    have hm : z.val ^ p ^ n ∈ A L V := by
      intro a
      refine ⟨?_,(show z.val ^ p ^ n ∈ D V from pow_mem z.property _) a |>.2⟩
      rw [← show ((⟨z.val ^ p ^ n,hn⟩ : L) : B F) = z.val ^ p ^ n from rfl,
          ← AlgEquiv.restrictNormal_apply]
      exact Subtype.property _
    apply (iterateFrobenius (ResidueField V) p n).injective
    rw [iterateFrobenius_def,iterateFrobenius_def,←map_pow,←map_pow]
    exact hu ⟨_,hm⟩
  let W : Set (G F) := {a | a x = g x}
  have hw : IsClosed W := by
    apply isClosed_of_closure_subset
    intro a ha
    obtain ⟨b,hb,he⟩ := ((mem_closure_iff_frequently.mp ha).and_eventually (ev_agree a x)).exists
    exact he.symm.trans hb
  let S (y : D V) : Set (G F) := {a | r (act ⊤ V a y) = r y}
  have hs (y : D V) : IsClosed (S y) := by
    apply isClosed_of_closure_subset
    intro a ha
    obtain ⟨b,hb,he⟩ := ((mem_closure_iff_frequently.mp ha).and_eventually (ev_agree a y.val)).exists
    exact (congrArg r (show act ⊤ V a y = act ⊤ V b y from Subtype.ext he.symm)).trans hb
  have hf (s : Finset (D V)) : (W ∩ ⋂ y ∈ s, S y).Nonempty := by
    let w : ↥s → D V := fun i => i.val
    let U := tuples L.fixingSubgroup w
    have he : (bundle U).map (MvPolynomial.map t) =
        (bundle U).map (MvPolynomial.map r) := by
      ext n : 2
      rw [Polynomial.coeff_map,Polynomial.coeff_map]
      apply MvPolynomial.ext
      intro d
      rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map]
      exact fx _ (fun a => bundle_fixed L.fixingSubgroup w a n d)
    let v := fun i => r (w i)
    have root := (bundle_root U r v).mpr ⟨w,self_tuple _ _,rfl⟩
    rw [←he] at root
    obtain ⟨u,hu,eu⟩ := (bundle_root U t v).mp root
    obtain ⟨a,rfl⟩ := (mem_tuples _ _ _).mp hu
    refine ⟨g * a.val,?_,Set.mem_iInter₂.mpr ?_⟩
    · have h := a.property
      rw [IntermediateField.mem_fixingSubgroup_iff] at h
      exact congrArg g (h x hx)
    intro y hy
    exact (congrFun eu ⟨y,hy⟩).symm
  obtain ⟨a,ha,h'a⟩ := hw.isCompact.inter_iInter_nonempty S hs hf
  obtain ⟨s,hs,rfl⟩ := inert (V:=V) a (Set.mem_iInter.mp h'a)
  exact hg ((show s.val x = g x from ha).symm.trans (hi s hs x hx))

def ovInc (V : ValuationSubring (B F)) : V →+* O V :=
  ((coeV V).comp V.subtype).codRestrict _ (fun x => (memO V _).mpr x.property)

def co (L : IntermediateField F (B F)) (V : ValuationSubring (B F)) : A L V →+* O V :=
  (ovInc V).comp (intoV L V)

def ro (L : IntermediateField F (B F)) (V : ValuationSubring (B F)) :
    A L V →+* ResidueField (O V) := (residue (O V)).comp (co L V)

lemma ro_sep {x y : A L V} (h : red L V x ≠ red L V y) : ro L V x ≠ ro L V y := by
  rw [← sub_ne_zero, ←map_sub] at h ⊢
  exact (residue_ne_zero_iff_isUnit _).mpr (((residue_ne_zero_iff_isUnit
    (intoV L V (x-y))).mp h).map (ovInc V))

variable [FiniteDimensional F L] [IsGalois F L]

lemma base_coeff {v : Place F} {u : PS K →+* E V}
    (hv : V.comap (algebraMap F (B F)) = v.val) (hu : IntegralPS v V u)
    (x : A L V) (h : ∀ s : (⊤ : Subgroup (G F)), s.val x.val = x.val) :
    co L V x ∈ (u.codRestrict (O V) hu.mem).range := by
  let y : L := ⟨x.val,(x.property 1).1⟩
  have hy : y ∈ Set.range (algebraMap F L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed y).mpr
    intro σ
    obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=L) (B F) σ
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact h ⟨g,by simp⟩
  obtain ⟨z,hz⟩ := hy
  have e : algebraMap F (B F) z = x.val := congrArg Subtype.val hz
  have hm : z ∈ v.val := by
    rw [←hv]
    change algebraMap F (B F) z ∈ V
    rw [e]
    exact (x.property 1).2
  obtain ⟨a,ha⟩ := hu.base z hm
  exact ⟨a,Subtype.ext (ha.trans (congrArg (coeV V) e))⟩

omit [FiniteDimensional F L] in
lemma witness (p : ℕ) [Fact p.Prime] [CharP F p]
    (hi : ∀ g ∈ V.inertiaSubgroup F, ∀ y ∈ L, g.val y = y) (x : A L V) :
    ∃ w : Option (L ≃ₐ[F] L) → A L V, w none = x ∧
      ∀ g : G F, trn g w ≠ w →
      (fun i => ro L V (trn g w i)) ≠ fun i => ro L V (w i) := by
  classical
  let proj (a : A L V) : L := ⟨a.val,(a.property 1).1⟩
  have rel (g : G F) (a : A L V) : proj (act L V g a) = g.restrictNormal L (proj a) := by
    apply Subtype.ext
    rw [AlgEquiv.restrictNormal_apply]
    rfl
  have aux (σ : L ≃ₐ[F] L) : ∃ y : A L V, ∀ g : G F, g.restrictNormal L = σ →
      σ ≠ 1 → ro L V (act L V g y) ≠ ro L V y := by
    by_cases hs : σ = 1
    · exact ⟨0,fun _ _ h => False.elim (h hs)⟩
    obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=L) (B F) σ
    change g.restrictNormal L = σ at hg
    have hn : ∃ z : L, σ z ≠ z := by
      by_contra! h
      exact hs (AlgEquiv.ext h)
    obtain ⟨z,hz⟩ := hn
    have ht : g z.val ≠ z.val := by
      rw [←AlgEquiv.restrictNormal_apply,hg]
      exact fun e => hz (Subtype.ext e)
    obtain ⟨y,hy⟩ := move_sep p hi g z.val z.property ht
    refine ⟨y,?_⟩
    intro a ha _
    have he : proj (act L V a y) = proj (act L V g y) := by rw [rel,rel,ha,hg]
    rw [show act L V a y = act L V g y from Subtype.ext (congrArg (fun z : L => z.val) he)]
    exact ro_sep hy
  choose y hy using aux
  let w : Option (L ≃ₐ[F] L) → A L V := fun i => Option.elim i x y
  refine ⟨w,rfl,?_⟩
  intro g hg he
  apply hy (g.restrictNormal L) g rfl _ (congrFun he (some (g.restrictNormal L)))
  intro e
  apply hg
  funext i
  have h := rel g (w i)
  rw [e] at h
  exact Subtype.ext (congrArg (fun z : L => z.val) h)

section Lifting
variable {ι R T k : Type} [Fintype ι] [CommRing R] [CommRing T] [IsDomain T] [Field k]
    {u : PS K →+* T} {r : T →+* k}

lemma saturated (hu : Function.Injective u)
    (hr : r (u PowerSeries.X) = 0) {b : PS K} (hb : b ≠ 0) {x : T}
    (h : u b * x ∈ u.range) : x ∈ u.range := by
  obtain ⟨a,ha⟩ := h
  have hn : u b ≠ 0 := (map_ne_zero_iff u hu).mpr hb
  rcases ValuationRing.dvd_total b a with ⟨c,rfl⟩|⟨c,rfl⟩
  · rw [map_mul] at ha
    exact ⟨c,mul_left_cancel₀ hn ha⟩
  · rw [map_mul] at ha
    have e : u c * x = 1 := by
      apply mul_left_cancel₀ (show u a ≠ 0 by intro ez; rw [map_mul,ez,zero_mul] at hn;exact hn rfl)
      rw [←mul_assoc,←ha,mul_one]
    have hc : IsUnit c := by
      rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
      intro hz
      obtain ⟨d,hd⟩ := (PowerSeries.X_dvd_iff).mpr hz
      have eq := congrArg r e
      rw [hd,map_mul,map_mul,map_mul,hr,zero_mul,zero_mul,map_one] at eq
      exact zero_ne_one eq
    obtain ⟨d,hd⟩ := hc.exists_right_inv
    exact ⟨d,mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e) (by rw [←map_mul,hd,map_one,e])⟩

omit [IsDomain T] in
lemma specialize (f : R →+* T) (P : MvPolynomial ι R) (a : ι → PS K)
    (h : ∀ d, f (P.coeff d) ∈ u.range) :
    MvPolynomial.eval₂Hom f (fun i => u (a i)) P ∈ u.range := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  exact u.range.sum_mem (fun d _ => u.range.mul_mem (h d) (u.range.prod_mem
    (fun i _ => u.range.pow_mem (show u (a i) ∈ u.range from ⟨_,rfl⟩) _)))

lemma lift_root [IsAlgClosed K] (hu : Function.Injective u) (hr : r (u PowerSeries.X) = 0)
    {β : Type} (U : Finset β) (x : β → T) {w : β} (hw : w ∈ U)
    (hc : ∀ n, (∏ y ∈ U, (Polynomial.X - Polynomial.C (x y))).coeff n ∈ u.range)
    (he : ∀ y ∈ U, y ≠ w → r (x y) ≠ r (x w)) : x w ∈ u.range := by
  classical
  let P := ∏ y ∈ U, (Polynomial.X - Polynomial.C (x y))
  have hp : P ∈ (Polynomial.mapRingHom u).range := by rw [Polynomial.mem_map_range]; exact hc
  obtain ⟨Q,hq⟩ := hp
  change Q.map u = P at hq
  have hQ : Q.Monic := hu.monic_map_iff.mpr (hq.symm ▸ Polynomial.monic_prod_X_sub_C x U)
  let T' := ∏ y ∈ U.erase w, (Polynomial.X - Polynomial.C (x y))
  have eq : P = (Polynomial.X - Polynomial.C (x w)) * T' :=
    (Finset.mul_prod_erase U (fun y => Polynomial.X - Polynomial.C (x y)) hw).symm
  apply henselPS r u hr Q hQ (x w)
  · rw [Polynomial.eval₂_eq_eval_map,hq,eq,Polynomial.eval_mul,Polynomial.eval_sub,
        Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_mul]
  rw [Polynomial.eval₂_eq_eval_map,←Polynomial.derivative_map,hq,eq,
    Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_X,
    Polynomial.derivative_C,sub_zero,one_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_mul,add_zero]
  unfold T'
  rw [Polynomial.eval_prod,map_prod,Ne,Finset.prod_eq_zero_iff]
  rintro ⟨y,hy,h⟩
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,map_sub,sub_eq_zero] at h
  exact he y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy) h.symm

omit [IsDomain T] in
lemma sep_point [IsAlgClosed K] (u : PS K →+* T) (r : T →+* k)
    (f : R →+* T) (U : Finset (ι → R)) (w : ι → R)
    (h : ∀ y ∈ U, y ≠ w → (fun i => r (f (y i))) ≠ fun i => r (f (w i))) :
    ∃ a : ι → PS K, ∀ y ∈ U, y ≠ w →
      (∑ i, r (f (y i)) * r (u (a i))) ≠ ∑ i, r (f (w i)) * r (u (a i)) := by
  classical
  let c : K →+* k := (r.comp u).comp PowerSeries.C
  let Q (y : ι → R) := linForm (fun i => r (f (y i)))
  let P := ∏ y ∈ U.erase w, (Q y - Q w)
  have hn : P ≠ 0 := by
    unfold P
    rw [Ne,Finset.prod_eq_zero_iff]
    rintro ⟨y,hy,he⟩
    exact h y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
      (linForm_inj (sub_eq_zero.mp he))
  have ex : ∃ z ∈ Set.pi Set.univ (fun _ : ι => Set.range c), MvPolynomial.eval z P ≠ 0 := by
    by_contra! hz
    exact hn (MvPolynomial.funext_set _ (fun _ => Set.infinite_range_of_injective c.injective)
      (fun z h => (hz z h).trans (map_zero _).symm))
  obtain ⟨z,hz,ez⟩ := ex
  have exz (i : ι) : ∃ a : K, c a = z i := hz i (Set.mem_univ i)
  choose a ha using exz
  have ha' : z = fun i => r (u (PowerSeries.C (a i))) := funext fun i => (ha i).symm
  refine ⟨fun i => PowerSeries.C (a i),?_⟩
  intro y hy hyw he
  apply ez
  unfold P
  rw [map_prod,Finset.prod_eq_zero_iff]
  refine ⟨y,Finset.mem_erase.mpr ⟨hyw,hy⟩,?_⟩
  rw [map_sub,sub_eq_zero,ha']
  simpa only [Q,linForm,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X] using he

lemma coord [IsAlgClosed K] (hu : Function.Injective u) (hr : r (u PowerSeries.X) = 0)
    (f : R →+* T) (U : Finset (ι → R)) (w : ι → R) (hw : w ∈ U)
    (hc : ∀ n d, f (((bundle U).coeff n).coeff d) ∈ u.range)
    (h : ∀ y ∈ U, y ≠ w → (fun i => r (f (y i))) ≠ fun i => r (f (w i)))
    (j : ι) : f (w j) ∈ u.range := by
  classical
  obtain ⟨a,ha⟩ := sep_point u r f U w h
  let val (b : ι → PS K) (y : ι → R) := ∑ i, f (y i) * u (b i)
  have lift (b : ι → PS K) (hb : ∀ i, r (u (b i)) = r (u (a i))) :
      val b w ∈ u.range := by
    apply lift_root hu hr U (val b) hw
    · intro n
      let e := MvPolynomial.eval₂Hom f (fun i => u (b i))
      have eq : ∏ y ∈ U, (Polynomial.X - Polynomial.C (val b y)) = (bundle U).map e := by
        simp only [bundle,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
        simp only [linForm,e,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',val]
      rw [eq,Polynomial.coeff_map]
      exact specialize f _ b (hc n)
    intro y hy he
    simp only [val,map_sum,map_mul,hb]
    exact ha y hy he
  let b : ι → PS K := fun i => a i + if i = j then PowerSeries.X else 0
  have hb (i : ι) : r (u (b i)) = r (u (a i)) := by
    by_cases hij : i = j <;> simp [b,hij,hr]
  have eq : val b w - val a w = u PowerSeries.X * f (w j) := by
    simp only [val,b,map_add,mul_add,Finset.sum_add_distrib,add_sub_cancel_left]
    simp [apply_ite u,mul_ite,mul_comm]
  apply saturated hu hr PowerSeries.X_ne_zero
  rw [←eq]
  exact u.range.sub_mem (lift b hb) (lift a (fun _ => rfl))
end Lifting

lemma global_hit (p : ℕ) [Fact p.Prime] [CharP F p] [IsAlgClosed K]
    {v : Place F} (hv : V.comap (algebraMap F (B F)) = v.val)
    (hi : ∀ g ∈ V.inertiaSubgroup F, ∀ y ∈ L, g.val y = y)
    {u : PS K →+* E V} (hu : IntegralPS v V u) (x : A L V) :
    co L V x ∈ (u.codRestrict (O V) hu.mem).range := by
  classical
  let := Fintype.ofFinite (L ≃ₐ[F] L)
  obtain ⟨w,hx,hw⟩ := witness p hi x
  let z := u.codRestrict (O V) hu.mem
  have hz : Function.Injective z := by
    intro a b he
    exact hu.inj (congrArg Subtype.val he)
  have hr : residue (O V) (z PowerSeries.X) = 0 := by
    rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact hu.ini
  have hh (y) (hy : y ∈ tuples ⊤ w) (he : y ≠ w) :
      (fun i => ro L V (y i)) ≠ fun i => ro L V (w i) := by
    obtain ⟨g,rfl⟩ := (mem_tuples _ _ _).mp hy
    exact hw g.val he
  rw [←hx]
  exact coord hz hr (co L V) (tuples ⊤ w) w (self_tuple _ _)
    (fun n d => base_coeff hv hu _ (fun g => bundle_fixed _ w g n d)) hh none

lemma all_denom {v : Place F} (hv : V.comap (algebraMap F (B F)) = v.val)
    {x : B F} (hx : x ∈ L) :
    ∃ a : v.val, a ≠ 0 ∧ algebraMap F (B F) a.val * x ∈ A L V := by
  classical
  let := Fintype.ofFinite (L ≃ₐ[F] L)
  let z : L := ⟨x,hx⟩
  choose d hd hm using fun g : L ≃ₐ[F] L => TMA.denom v V hv (g z).val
  let a := ∏ g, d g
  refine ⟨a,Finset.prod_ne_zero_iff.mpr (fun g _ => hd g),?_⟩
  intro σ
  rw [map_mul,σ.commutes,show σ x = (σ.restrictNormal L z).val from
    (AlgEquiv.restrictNormal_apply L σ z).symm]
  refine ⟨L.mul_mem (L.algebraMap_mem a.val) (Subtype.property _),?_⟩
  have ht : d (σ.restrictNormal L) ∣ a := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
  obtain ⟨b,hb⟩ := ht
  have hm' : algebraMap F (B F) b.val ∈ V := by
    rw [←ValuationSubring.mem_comap,hv]
    exact b.property
  rw [hb,mul_comm _ b,Subring.coe_mul,map_mul,mul_assoc]
  exact mul_mem hm' (hm _)

end UR

lemma inertUnram {F K : Type} [Field F] [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p]
    {L : IntermediateField F (B F)} [FiniteDimensional F L] [IsGalois F L]
    {v : Place F} {V : ValuationSubring (B F)} [Finite (ResidueField v.val)]
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (hi : ∀ g ∈ V.inertiaSubgroup F, ∀ y ∈ L, g.val y = y)
    {x : B F} (hx : x ∈ L) (hxv : x ∈ V) : Unram K v V x := by
  intro u hu
  let z := u.codRestrict (O V) hu.mem
  have hz : Function.Injective z := by
    intro a b he
    exact hu.inj (congrArg Subtype.val he)
  have hr : residue (O V) (z PowerSeries.X) = 0 := by
    rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact hu.ini
  obtain ⟨a,ha,hm⟩ := UR.all_denom hv hx
  obtain ⟨b,hb⟩ := hu.base a.val a.property
  have hn : b ≠ 0 := by
    intro h
    rw [h,map_zero] at hb
    exact ha (Subtype.ext ((map_eq_zero (emb V)).mp hb.symm))
  let y : O V := ⟨coeV V x,(memO V x).mpr hxv⟩
  have ht : z b * y = UR.co L V ⟨_,hm⟩ := by
    apply Subtype.ext
    change u b * coeV V x = coeV V (algebraMap F (B F) a.val * x)
    rw [hb,map_mul]
    rfl
  have hmem : z b * y ∈ z.range := by
    rw [ht]
    exact UR.global_hit p hv hi hu _
  obtain ⟨c,hc⟩ := UR.saturated hz hr hn hmem
  exact ⟨c,congrArg Subtype.val hc⟩

end
end TwistJ

namespace TwistFiber

open scoped TensorProduct

private lemma finite_alg (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.FiniteType K L] : Algebra.IsAlgebraic K L := by
  have := finite_of_finite_type_of_isJacobsonRing K L
  infer_instance

/-- A closed point of the generic fibre gives a domain quotient
in which one common multiplier makes any finite list integral. -/
theorem integral_fiber {A D T : Type} [CommRing A] [IsDomain A] [CommRing D]
    [IsDomain D] [Algebra A D] [FaithfulSMul A D] [Algebra.FiniteType A D] [Finite T]
    (d : T → D) :
    ∃ (I : Ideal D) (h : A), h ≠ 0 ∧ I.IsPrime ∧ I.comap (algebraMap A D) = ⊥ ∧
      ∀ t, IsIntegral A ((Ideal.Quotient.mk I) (algebraMap A D h * d t)) := by
  classical
  let K := FractionRing A
  let R := K ⊗[A] D
  have : Nontrivial R := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    A K D (IsFractionRing.injective A K) (FaithfulSMul.algebraMap_injective A D)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Algebra.IsAlgebraic A (R ⧸ m) := IsFractionRing.comap_isAlgebraic_iff.mpr
    (finite_alg K (R ⧸ m))
  let f : D →ₐ[A] (R ⧸ m) :=
    (Ideal.Quotient.mkₐ A m).comp Algebra.TensorProduct.includeRight
  let I := RingHom.ker f
  have : Algebra.IsAlgebraic A (D ⧸ I) :=
    Algebra.IsAlgebraic.of_injective (Ideal.kerLiftAlg f) (Ideal.kerLiftAlg_injective f)
  let := Fintype.ofFinite T
  obtain ⟨h,ne,integral⟩ := Algebra.IsAlgebraic.exists_integral_multiples A
    (Finset.univ.image (fun t => Ideal.Quotient.mk I (d t)))
  refine ⟨I,h,ne,?_,?_,?_⟩
  · exact RingHom.ker_isPrime f
  · ext a
    rw [Ideal.mem_comap, RingHom.mem_ker, f.commutes, Ideal.mem_bot]
    rw [IsScalarTower.algebraMap_apply A K, map_eq_zero, IsFractionRing.to_map_eq_zero_iff]
  intro t
  have s := integral _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  rw [Algebra.smul_def] at s
  rw [map_mul]
  exact s

end TwistFiber

namespace TwistFiber
open scoped Pointwise

private lemma over_integral {A S L : Type} [CommRing A] [CommRing S] [Algebra A S]
    [Algebra.IsIntegral A S] [FaithfulSMul A S] [Field L] [IsAlgClosed L]
    (φ : A →+* L) :
    ∃ e : S →+* L, ∀ a, e (algebraMap A S a) = φ a := by
  let p := RingHom.ker φ
  have : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q,hQ,lies⟩ := (inferInstance : Nonempty (Ideal.primesOver p S)).some
  let : Algebra (A ⧸ p) L := (RingHom.kerLift φ).toAlgebra
  have : Module.IsTorsionFree (A ⧸ p) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective φ)
  have : Module.IsTorsionFree (A ⧸ p) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  let u : (S ⧸ Q) →ₐ[A ⧸ p] L := IsAlgClosed.lift
  exact ⟨u.toRingHom.comp (Ideal.Quotient.mk Q),fun a => u.commutes (Ideal.Quotient.mk p a)⟩

private lemma clear_denominators {A R L : Type} [CommRing A] [CommRing R] [Algebra A R]
    [Field L] (S : Subalgebra A R) (e : S →+* L) (s : S) (ne : e s ≠ 0)
    (clear : ∀ x : R, ∃ k : ℕ, (s : R)^k * x ∈ S) :
    ∃ f : R →+* L, ∀ a : S, f a = e a := by
  let Rel (x : R) (y : L) : Prop :=
    ∃ (k : ℕ) (a : S), (a : R) = (s : R)^k * x ∧ e a = e s ^ k * y
  have total (x : R) : ∃ y, Rel x y := by
    obtain ⟨k,hk⟩ := clear x
    let a : S := ⟨_,hk⟩
    exact ⟨e a / e s ^ k,k,a,rfl,(mul_div_cancel₀ _ (pow_ne_zero k ne)).symm⟩
  have uniq {x y z} (u : Rel x y) (v : Rel x z) : y = z := by
    obtain ⟨k,a,ax,ay⟩ := u
    obtain ⟨l,b,bx,bz⟩ := v
    have eq : s ^ l * a = s ^ k * b := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul,Subalgebra.coe_pow,ax,bx]
      ring
    have eq' := congrArg e eq
    rw [map_mul,map_mul,map_pow,map_pow,ay,bz] at eq'
    exact mul_left_cancel₀ (pow_ne_zero (l+k) ne) (by
      rw [← mul_assoc, ← mul_assoc, mul_comm (e s ^ k)] at eq'; rw [pow_add]; exact eq')
  have base (a : S) : Rel (a : R) (e a) := ⟨0,a,by simp,by simp⟩
  choose f read using total
  have hit (a : S) : f a = e a := uniq (read _) (base a)
  refine ⟨{ toFun := f
            map_zero' := by simpa using hit 0
            map_one' := by simpa using hit 1
            map_add' := ?_
            map_mul' := ?_ }, hit⟩
  · intro x y
    apply uniq (read _)
    obtain ⟨k,a,ax,af⟩ := read x
    obtain ⟨l,b,by',bf⟩ := read y
    refine ⟨k+l,a*b,?_,?_⟩
    · simp only [Subalgebra.coe_mul,ax,by',pow_add]
      ring
    simp only [map_mul,af,bf,pow_add]
    ring
  · intro x y
    apply uniq (read _)
    obtain ⟨k,a,ax,af⟩ := read x
    obtain ⟨l,b,by',bf⟩ := read y
    refine ⟨k+l,s^l*a + s^k*b,?_,?_⟩
    · simp only [Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_pow,ax,by',pow_add]
      ring
    simp only [map_add,map_mul,map_pow,af,bf,pow_add]
    ring
private lemma clear_generators {A D R T : Type} [CommRing A] [CommRing D] [CommRing R]
    [Algebra A D] [Algebra A R] (q : D →ₐ[A] R) (surj : Function.Surjective q)
    (d : T → D) (gen : Algebra.adjoin A (Set.range d) = ⊤)
    (h : A) (int : ∀ t, IsIntegral A (q (algebraMap A D h * d t))) :
    ∀ x : R, ∃ k : ℕ, algebraMap A R h ^ k * x ∈ integralClosure A R := by
  let S := (integralClosure A R).comap q
  have lim : h • (Set.range d) ⊆ (↑S : Set D) := by
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    change h • d t ∈ S
    rw [Algebra.smul_def]
    exact int t
  intro x
  obtain ⟨y,rfl⟩ := surj x
  obtain ⟨k,hk⟩ := Algebra.pow_smul_mem_of_smul_subset_of_mem_adjoin
    h (Set.range d) S lim (x := y) (by rw [gen]; trivial) (S.algebraMap_mem h)
  refine ⟨k,?_⟩
  have goal : q (h ^ k • y) ∈ integralClosure A R := hk k le_rfl
  rwa [map_smul,Algebra.smul_def,map_pow] at goal

private lemma specialize {A R L : Type} [CommRing A] [CommRing R] [Algebra A R]
    [FaithfulSMul A R] [Field L] [IsAlgClosed L] (φ : A →+* L) (h : A) (ne : φ h ≠ 0)
    (clear : ∀ x : R, ∃ k : ℕ, algebraMap A R h ^ k * x ∈ integralClosure A R) :
    ∃ f : R →+* L, ∀ a, f (algebraMap A R a) = φ a := by
  have : FaithfulSMul A (integralClosure A R) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact fun _ _ eq => FaithfulSMul.algebraMap_injective A R (congrArg Subtype.val eq)
  obtain ⟨e,he⟩ := over_integral (S := integralClosure A R) φ
  obtain ⟨f,ext⟩ := clear_denominators (integralClosure A R) e
    (algebraMap A (integralClosure A R) h) (by rwa [he]) clear
  exact ⟨f,fun a => (ext (algebraMap A (integralClosure A R) a)).trans (he a)⟩

private lemma open_lift_gen {A D T : Type} [CommRing A] [IsDomain A] [CommRing D]
    [IsDomain D] [Algebra A D] [FaithfulSMul A D] [Algebra.FiniteType A D] [Finite T]
    (d : T → D) (gen : Algebra.adjoin A (Set.range d) = ⊤) :
    ∃ (h : A) (p : T → Polynomial A), h ≠ 0 ∧ (∀ t, (p t).Monic) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (φ : A →+* L), φ h ≠ 0 →
        ∃ ψ : D →+* L, (∀ a, ψ (algebraMap A D a) = φ a) ∧
          ∀ t, Polynomial.eval₂ φ (φ h * ψ (d t)) (p t) = 0 := by
  obtain ⟨I,h,ne,pr,com,int⟩ := integral_fiber (A := A) d
  have : FaithfulSMul A (D ⧸ I) := by
    rw [faithfulSMul_iff_algebraMap_injective,RingHom.injective_iff_ker_eq_bot]
    ext a
    rw [RingHom.mem_ker,← Ideal.Quotient.mk_algebraMap,Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_comap (f := algebraMap A D) (K := I) (x := a)).symm.trans
      (by rw [com])
  let q := Ideal.Quotient.mkₐ A I
  have clear := clear_generators q (Ideal.Quotient.mkₐ_surjective A I) d gen h int
  unfold IsIntegral RingHom.IsIntegralElem at int
  choose p mono eq using int
  refine ⟨h,p,ne,mono,?_⟩
  intro L _ _ φ nv
  obtain ⟨f,hf⟩ := specialize φ h nv clear
  refine ⟨f.comp (Ideal.Quotient.mk I),fun a => hf a,?_⟩
  intro t
  have base : f.comp (algebraMap A (D ⧸ I)) = φ := RingHom.ext hf
  have w := congrArg f (eq t)
  rw [Polynomial.hom_eval₂,base,map_mul,map_mul,Ideal.Quotient.mk_algebraMap,hf,map_zero] at w
  exact w

/-- Simultaneous specialization over a nonempty principal open, with
monic relations chosen before the point and residue field. -/
theorem open_lift {A D T : Type} [CommRing A] [IsDomain A] [CommRing D]
    [IsDomain D] [Algebra A D] [FaithfulSMul A D] [Algebra.FiniteType A D] [Finite T]
    (d : T → D) :
    ∃ (h : A) (p : T → Polynomial A), h ≠ 0 ∧ (∀ t, (p t).Monic) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (φ : A →+* L), φ h ≠ 0 →
        ∃ ψ : D →+* L, (∀ a, ψ (algebraMap A D a) = φ a) ∧
          ∀ t, Polynomial.eval₂ φ (φ h * ψ (d t)) (p t) = 0 := by
  classical
  obtain ⟨s,gen⟩ := Algebra.FiniteType.out (R := A) (A := D)
  let d' : T ⊕ (↥s) → D := Sum.elim d Subtype.val
  have top : Algebra.adjoin A (Set.range d') = ⊤ := by
    apply eq_top_iff.mpr
    rw [← gen]
    exact Algebra.adjoin_mono fun x hx => ⟨Sum.inr ⟨x,hx⟩,rfl⟩
  obtain ⟨h,p,ne,mono,lift⟩ := open_lift_gen d' top
  refine ⟨h,fun t => p (Sum.inl t),ne,fun t => mono _,?_⟩
  intro L _ _ φ nv
  obtain ⟨ψ,e,r⟩ := lift L φ nv
  exact ⟨ψ,e,fun t => r (Sum.inl t)⟩

end TwistFiber

namespace TwistFiber

open Polynomial
open scoped nonZeroDivisors

private lemma clear_poly (A : Type) [CommRing A] [IsDomain A]
    {K : Type} [Field K] [Algebra A K] [IsFractionRing A K] (g : Polynomial K) :
    ∃ (b : A) (P : Polynomial A), b ≠ 0 ∧
      P.map (algebraMap A K) = C (algebraMap A K b) * g := by
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec A⁰ g
  refine ⟨b,IsLocalization.integerNormalization A⁰ g,nonZeroDivisors.ne_zero hb,?_⟩
  rw [h,← IsScalarTower.algebraMap_smul K b g,smul_eq_C_mul]

private lemma clear_identity (A : Type) [CommRing A] [IsDomain A]
    {K : Type} [Field K] [Algebra A K] [IsFractionRing A K] (g : Polynomial K)
    (sep : g.Separable) :
    ∃ (P U W : Polynomial A) (b c : A), P.leadingCoeff ≠ 0 ∧ b ≠ 0 ∧
      U * P + W * P.derivative = C b ∧ P.map (algebraMap A K) = C (algebraMap A K c) * g := by
  obtain ⟨c,P,nc,hp⟩ := clear_poly A g
  have nz : P.leadingCoeff ≠ 0 := by
    rw [Ne,leadingCoeff_eq_zero]
    intro eq
    apply mul_ne_zero (C_ne_zero.mpr (show algebraMap A K c ≠ 0 from
      fun h => nc (IsFractionRing.to_map_eq_zero_iff.mp h))) sep.ne_zero
    rw [← hp,eq,Polynomial.map_zero]
  obtain ⟨u,w,id⟩ := sep
  obtain ⟨a,U,na,hu⟩ := clear_poly A u
  obtain ⟨d,W,nd,hw⟩ := clear_poly A w
  refine ⟨P,C d * U,C a * W,c * a * d,c,nz,mul_ne_zero (mul_ne_zero nc na) nd,?_,hp⟩
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← derivative_map,hu,hw,hp,derivative_C_mul,RingHom.map_mul]
  rw [show C (algebraMap A K c) * C (algebraMap A K a) * C (algebraMap A K d) =
      C (algebraMap A K c) * C (algebraMap A K a) * C (algebraMap A K d) *
        (u * g + w * g.derivative) by rw [id,mul_one]]
  ring

private lemma field_equation {A K L : Type} [CommRing A] [IsDomain A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    (p : ℕ) [Fact p.Prime] [CharP A p] (x : L) (hx : IsAlgebraic A x) :
    ∃ (m : ℕ) (P U W : Polynomial A) (b : A), P.leadingCoeff ≠ 0 ∧ b ≠ 0 ∧
      U * P + W * P.derivative = C b ∧ P.eval₂ (algebraMap A L) (x ^ (p ^ m)) = 0 := by
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective A K) p
  have hi : IsIntegral K x := ((IsFractionRing.isAlgebraic_iff A K L).mp hx).isIntegral
  obtain ⟨m,g,sep,eq⟩ := Polynomial.exists_separable_of_irreducible p
    (minpoly.irreducible hi) (Fact.out : p.Prime).ne_zero
  have root : g.eval₂ (algebraMap K L) (x ^ (p ^ m)) = 0 := by
    rw [← aeval_def,← expand_aeval,eq,minpoly.aeval]
  obtain ⟨P,U,W,b,c,hp,hb,bez,rel⟩ := clear_identity A g sep
  refine ⟨m,P,U,W,b,hp,hb,bez,?_⟩
  rw [IsScalarTower.algebraMap_eq A K L,← eval₂_map,rel,eval₂_mul,root,mul_zero]

private lemma domain_equation {A R : Type} [CommRing A] [IsDomain A] [CommRing R]
    [IsDomain R] [Algebra A R] [FaithfulSMul A R]
    (p : ℕ) [Fact p.Prime] [CharP A p] (x : R) (hx : IsAlgebraic A x) :
    ∃ (m : ℕ) (P U W : Polynomial A) (b : A), P.leadingCoeff ≠ 0 ∧ b ≠ 0 ∧
      U * P + W * P.derivative = C b ∧ P.eval₂ (algebraMap A R) (x ^ (p ^ m)) = 0 := by
  let L := FractionRing R
  have : FaithfulSMul A L := by
    rw [faithfulSMul_iff_algebraMap_injective,IsScalarTower.algebraMap_eq A R L]
    exact (IsFractionRing.injective R L).comp (FaithfulSMul.algebraMap_injective A R)
  let := FractionRing.liftAlgebra A L
  have := FractionRing.isScalarTower_liftAlgebra A L
  have alg : IsAlgebraic A (algebraMap R L x) :=
    hx.algHom (IsScalarTower.toAlgHom A R L)
  obtain ⟨m,P,U,W,b,hp,hb,bez,root⟩ := field_equation (K := FractionRing A) p _ alg
  refine ⟨m,P,U,W,b,hp,hb,bez,?_⟩
  apply IsFractionRing.injective R L
  rw [Polynomial.hom_eval₂,← IsScalarTower.algebraMap_eq A R L,map_pow,map_zero,root]

/-- On a principal open, every algebraically closed point lifts to an
extension whose designated coordinates, after fixed Frobenius powers,
satisfy polynomial equations with invertible leading coefficients and
Bézout certificates for their derivatives. -/
theorem separable_lift {A D T : Type} [CommRing A] [IsDomain A] [CommRing D]
    [IsDomain D] [Algebra A D] [FaithfulSMul A D] [Algebra.FiniteType A D] [Finite T]
    (p : ℕ) [Fact p.Prime] [CharP A p] (d : T → D) :
    ∃ (h : A) (m : T → ℕ) (P U W : T → Polynomial A) (b : T → A), h ≠ 0 ∧
      (∀ i, (P i).leadingCoeff ∣ h ∧ b i ∣ h ∧
        U i * P i + W i * (P i).derivative = Polynomial.C (b i)) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (φ : A →+* L), φ h ≠ 0 →
        ∃ ψ : D →+* L, (∀ a, ψ (algebraMap A D a) = φ a) ∧
          ∀ i, Polynomial.eval₂ φ (ψ (d i) ^ (p ^ m i)) (P i) = 0 := by
  classical
  obtain ⟨s,gen⟩ := Algebra.FiniteType.out (R := A) (A := D)
  let d' : T ⊕ (↥s) → D := Sum.elim d Subtype.val
  have top : Algebra.adjoin A (Set.range d') = ⊤ := by
    apply eq_top_iff.mpr
    rw [← gen]
    exact Algebra.adjoin_mono fun x hx => ⟨Sum.inr ⟨x,hx⟩,rfl⟩
  obtain ⟨I,h,ne,pr,com,int⟩ := integral_fiber (A := A) d'
  have : FaithfulSMul A (D ⧸ I) := by
    rw [faithfulSMul_iff_algebraMap_injective,RingHom.injective_iff_ker_eq_bot]
    ext a
    rw [RingHom.mem_ker,← Ideal.Quotient.mk_algebraMap,Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_comap (f := algebraMap A D) (K := I) (x := a)).symm.trans (by rw [com])
  let q := Ideal.Quotient.mkₐ A I
  have clear := clear_generators q (Ideal.Quotient.mkₐ_surjective A I) d' top h int
  have alg (t : T) : IsAlgebraic A (Ideal.Quotient.mk I (d t)) := by
    refine IsAlgebraic.iff_exists_smul_integral.mpr ⟨h,ne,?_⟩
    rw [Algebra.smul_def,← Ideal.Quotient.mk_algebraMap,← RingHom.map_mul]
    exact int (Sum.inl t)
  choose m P U W b lc nb bez root using fun t => domain_equation p _ (alg t)
  let := Fintype.ofFinite T
  let k := ∏ t, (P t).leadingCoeff * b t
  have nk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => mul_ne_zero (lc t) (nb t)
  refine ⟨h*k,m,P,U,W,b,mul_ne_zero ne nk,?_,?_⟩
  · intro t
    have dvt : (P t).leadingCoeff * b t ∣ h*k :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) h
    exact ⟨(dvd_mul_right _ _).trans dvt,(dvd_mul_left _ _).trans dvt,bez t⟩
  intro L _ _ φ nv
  have nv' : φ h ≠ 0 := fun eq => nv (by rw [RingHom.map_mul,eq,zero_mul])
  obtain ⟨f,hf⟩ := specialize φ h nv' clear
  refine ⟨f.comp (Ideal.Quotient.mk I),fun a => hf a,?_⟩
  intro t
  have base : f.comp (algebraMap A (D ⧸ I)) = φ := RingHom.ext hf
  have w := congrArg f (root t)
  rw [Polynomial.hom_eval₂,base,map_pow,map_zero] at w
  exact w

end TwistFiber
open Filter Topology TMA ResearchSupport.Defs.Ramanujan
namespace ITw
noncomputable section
open EnvB IsLocalRing Polynomial

variable {K F : Type} [Field K] [Field F] {v : Place F} {V : ValuationSubring (B F)}

variable {x y : B F}

lemma Unram.inv (hu : Unram K v V x) (hi : x⁻¹ ∈ V) : Unram K v V x⁻¹ := by
  intro w hw
  by_cases hn : x = 0
  · exact ⟨0, by simp [hn]⟩
  obtain ⟨z,hz⟩ := hu _ hw
  let r := w.codRestrict (O V) hw.mem
  have hr : residue (O V) (r PowerSeries.X) = 0 := by
    rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
    exact hw.ini
  have hzr : residue (O V) (r z) ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit,isUnit_iff_exists_inv]
    refine ⟨⟨_,(memO V _).mpr hi⟩,Subtype.ext ?_⟩
    change w z * coeV V x⁻¹ = 1
    rw [hz,←map_mul,mul_inv_cancel₀ hn,map_one]
  have hzu : IsUnit z := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    intro hh
    obtain ⟨t,ht⟩ := PowerSeries.X_dvd_iff.mpr hh
    exact hzr (by rw [ht,map_mul,map_mul,hr,zero_mul])
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hzu
  refine ⟨t,?_⟩
  have hz' := congrArg w ht
  rw [map_mul,map_one,hz] at hz'
  rw [map_inv₀]
  exact (inv_eq_of_mul_eq_one_right hz').symm

lemma Unram.mul (hx : Unram K v V x) (hy : Unram K v V y) : Unram K v V (x*y) := by
  intro w hw
  obtain ⟨z,hz⟩ := hx w hw
  obtain ⟨t,ht⟩ := hy w hw
  exact ⟨z*t,by rw [map_mul,hz,ht,map_mul]⟩

lemma Unram.pow (hx : Unram K v V x) (n : ℕ) : Unram K v V (x^n) := by
  intro w hw
  obtain ⟨z,hz⟩ := hx w hw
  exact ⟨z^n,by rw [map_pow,hz,map_pow]⟩

variable {P : Polynomial (B F)}

lemma rootMemMonic (hm : P.Monic) (hc : ∀ n, P.coeff n ∈ V) (hx : P.eval x = 0) :
    x ∈ V := by
  let g := algebraMap V (B F)
  have hp : P ∈ (Polynomial.mapRingHom g).range := by
    rw [Polynomial.mem_map_range]
    exact fun n => ⟨⟨_,hc n⟩,rfl⟩
  obtain ⟨Q,hq⟩ := hp
  change Q.map g = P at hq
  have hi : IsIntegral V x := by
    refine ⟨Q,(IsFractionRing.injective V (B F)).monic_map_iff.mpr (hq.symm ▸ hm),?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    exact hq.symm ▸ hx
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ht ▸ t.property

lemma rootMem (hc : ∀ n, P.coeff n ∈ V)
    (hl : P.leadingCoeff ≠ 0) (hli : P.leadingCoeff⁻¹ ∈ V)
    (hx : P.eval x = 0) : x ∈ V := by
  refine rootMemMonic (monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.mp hl)) ?_ ?_
  · intro n
    rw [coeff_mul_C]
    exact mul_mem (hc _) hli
  · rw [eval_mul,hx,zero_mul]

lemma unramRootMonic [IsAlgClosed K] (hm : P.Monic) (hu : ∀ n, Unram K v V (P.coeff n))
    (h : x ∈ V) (hx : P.eval x = 0) (hd : P.derivative.eval x ≠ 0)
    (hdi : (P.derivative.eval x)⁻¹ ∈ V) : Unram K v V x := by
  intro w hw
  have hp : P.map (coeV V) ∈ (Polynomial.mapRingHom w).range := by
    rw [Polynomial.mem_map_range]
    intro n
    rw [Polynomial.coeff_map]
    exact hu n w hw
  obtain ⟨Q,hq⟩ := hp
  change Q.map w = P.map (coeV V) at hq
  have hQ : Q.Monic := hw.inj.monic_map_iff.mpr (hq.symm ▸ hm.map (coeV V))
  let a : O V := ⟨coeV V x,(memO V x).mpr h⟩
  let r := w.codRestrict (O V) hw.mem
  have hr : residue (O V) (r PowerSeries.X) = 0 := by
    rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
    exact hw.ini
  have ev (f : Polynomial (PS K)) (g : Polynomial (B F)) (e : f.map w = g.map (coeV V)) :
      (f.eval₂ r a).val = coeV V (g.eval x) := by
    change (O V).subtype (f.eval₂ r a) = coeV V (g.eval x)
    rw [Polynomial.hom_eval₂,Polynomial.eval₂_eq_eval_map,
      show (O V).subtype.comp r = w from rfl,e]
    exact Polynomial.eval_map_apply (coeV V) x
  have ht : Q.eval₂ r a = 0 := by
    apply Subtype.ext
    rw [ev _ _ hq,hx,map_zero]
    rfl
  have hz : residue (O V) (Q.derivative.eval₂ r a) ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit,isUnit_iff_exists_inv]
    refine ⟨⟨_,(memO V _).mpr hdi⟩,Subtype.ext ?_⟩
    have e : Q.derivative.map w = P.derivative.map (coeV V) := by
      rw [←Polynomial.derivative_map,←Polynomial.derivative_map,hq]
    change (Q.derivative.eval₂ r a).val * coeV V (P.derivative.eval x)⁻¹ = 1
    rw [ev _ _ e,←map_mul,mul_inv_cancel₀ hd,map_one]
  obtain ⟨z,hz⟩ := henselPS (residue _) r hr Q hQ a ht hz
  exact ⟨z,congrArg Subtype.val hz⟩

lemma unramRoot [IsAlgClosed K] (hc : ∀ n, P.coeff n ∈ V)
    (hu : ∀ n, Unram K v V (P.coeff n)) (hl : P.leadingCoeff ≠ 0)
    (hli : P.leadingCoeff⁻¹ ∈ V) (hx : P.eval x = 0)
    (hd : P.derivative.eval x ≠ 0) (hdi : (P.derivative.eval x)⁻¹ ∈ V) :
    x ∈ V ∧ Unram K v V x := by
  have h := rootMem hc hl hli hx
  have hm := monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.mp hl)
  have hd' : (P * C P.leadingCoeff⁻¹).derivative.eval x =
      P.derivative.eval x * P.leadingCoeff⁻¹ := by
    rw [derivative_mul,derivative_C,mul_zero,add_zero,eval_mul,eval_C]
  refine ⟨h,unramRootMonic hm ?_ h ?_ ?_ ?_⟩
  · intro n
    rw [coeff_mul_C]
    exact (hu n).mul ((hu P.natDegree).inv hli)
  · rw [eval_mul,hx,zero_mul]
  · rw [hd']
    exact mul_ne_zero hd (inv_ne_zero hl)
  · rw [hd',mul_inv_rev,inv_inv]
    exact mul_mem (hc P.natDegree) hdi

lemma unramBezout [IsAlgClosed K] (hc : ∀ n, P.coeff n ∈ V)
    (hu : ∀ n, Unram K v V (P.coeff n)) (hl : P.leadingCoeff ≠ 0)
    (hli : P.leadingCoeff⁻¹ ∈ V) (hx : P.eval x = 0)
    {U W : Polynomial (B F)} {b : B F}
    (hw : ∀ n, W.coeff n ∈ V) (hb : b ≠ 0) (hbi : b⁻¹ ∈ V)
    (e : U * P + W * P.derivative = C b) : x ∈ V ∧ Unram K v V x := by
  have h := rootMem hc hl hli hx
  have wh : W.eval x ∈ V := by
    rw [eval_eq_sum_range]
    exact V.sum_mem fun _ _ => mul_mem (hw _) (V.pow_mem h _)
  have eb := congrArg (eval x) e
  rw [eval_add,eval_mul,hx,mul_zero,zero_add,eval_mul,eval_C] at eb
  have hd : P.derivative.eval x ≠ 0 := fun he => hb (by rw [← eb,he,mul_zero])
  refine unramRoot hc hu hl hli hx hd ?_
  have he : (P.derivative.eval x)⁻¹ = W.eval x * b⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [←mul_assoc,mul_comm _ (W.eval x),eb,mul_inv_cancel₀ hb]
  rw [he]
  exact mul_mem wh hbi

variable {A : Type} [CommRing A]

lemma unramMapRoot [IsAlgClosed K] {h a : A} {Q H W : Polynomial A}
    (hl : Q.leadingCoeff ∣ h) (ha : a ∣ h)
    (e : H * Q + W * Q.derivative = C a)
    (φ : A →+* B F) (hφ : ∀ z, φ z ∈ V ∧ Unram K v V (φ z))
    (hne : φ h ≠ 0) (hi : (φ h)⁻¹ ∈ V) (hx : Q.eval₂ φ x = 0) :
    x ∈ V ∧ Unram K v V x := by
  have divs (q : A) (hq : q ∣ h) : φ q ≠ 0 ∧ (φ q)⁻¹ ∈ V := by
    obtain ⟨r,hr⟩ := hq
    have he : φ q * φ r = φ h := by rw [hr,map_mul]
    refine ⟨fun hz => hne (by rw [← he,hz,zero_mul]),?_⟩
    rw [show (φ q)⁻¹ = φ r * (φ h)⁻¹ by
      apply inv_eq_of_mul_eq_one_right
      rw [←mul_assoc,he,mul_inv_cancel₀ hne]]
    exact mul_mem (hφ r).1 hi
  obtain ⟨hln,hli⟩ := divs _ hl
  obtain ⟨han,hai⟩ := divs _ ha
  rw [eval₂_eq_eval_map] at hx
  have lc := leadingCoeff_map_of_leadingCoeff_ne_zero φ hln
  have em : H.map φ * Q.map φ + W.map φ * (Q.map φ).derivative = C (φ a) := by
    rw [derivative_map, ←Polynomial.map_mul, ←Polynomial.map_mul,
      ←Polynomial.map_add,e,Polynomial.map_C]
  refine unramBezout ?_ ?_ (lc.symm ▸ hln) (lc.symm ▸ hli) hx ?_ han hai em
  · intro i
    rw [coeff_map]
    exact (hφ _).1
  · intro i
    rw [coeff_map]
    exact (hφ _).2
  · intro i
    rw [coeff_map]
    exact (hφ _).1

lemma memOfPowV {n : ℕ} (hn : n ≠ (0 : ℕ)) (h : x ^ n ∈ V) : x ∈ V := by
  rw [← V.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le hn] at h
  exact (V.valuation_le_one_iff x).mp h

lemma unramLift {A D T : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Algebra A D] [FaithfulSMul A D] [Algebra.FiniteType A D] [Finite T]
    (p : ℕ) [Fact p.Prime] [CharP A p] (d : T → D)
    (K : Type) [Field K] [IsAlgClosed K] {F : Type} [Field F]
    (v : Place F) (V : ValuationSubring (B F))
    :
    ∃ h : A, h ≠ 0 ∧ ∀ φ : A →+* B F,
    (∀ a, φ a ∈ V ∧ Unram K v V (φ a)) → φ h ≠ 0 → (φ h)⁻¹ ∈ V →
    ∃ ψ : D →+* B F, (∀ a, ψ (algebraMap A D a) = φ a) ∧
    ∃ m : ℕ, ∀ i, ψ (d i) ∈ V ∧ Unram K v V (ψ (d i) ^ p^m) := by
  classical
  obtain ⟨h,m,P,U,W,b,hh,hb,hψ⟩ := TwistFiber.separable_lift (A:=A) p d
  refine ⟨h,hh,?_⟩
  intro φ hφ hne hi
  obtain ⟨ψ,hψ,hP⟩ := hψ _ φ hne
  let := Fintype.ofFinite T
  let M := Finset.univ.sup m
  refine ⟨ψ,hψ,M,?_⟩
  intro i
  obtain ⟨hc,hd,he⟩ := hb i
  obtain ⟨hx,hu⟩ := unramMapRoot hc hd he φ hφ hne hi (hP i)
  have hm : m i ≤ M := Finset.le_sup (f:=m) (Finset.mem_univ i)
  have hp : p.Prime := Fact.out
  refine ⟨memOfPowV (pow_ne_zero _ hp.ne_zero) hx,?_⟩
  rw [←Nat.add_sub_of_le hm, pow_add, pow_mul]
  exact hu.pow _

end
end ITw

open Filter Topology TMA ResearchSupport.Defs.Ramanujan
namespace ITw
noncomputable section
open EnvB

variable {K F I J T : Type} [Field K] [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype T] {v : Place F} {V : ValuationSubring (B F)}
    {p e : ℕ} {he : e ≠ 0} {f : K →+* K} {g : G F}
    {ι : K →+* B F} {u : PS K →+* E V}
    {H : Subgroup (U I K)} {H' : Subgroup (U I (B F))}
    {S : Set (MvPolynomial (ICv.Z I) ℤ)}
    {σ : G F →* Equiv.Perm I} {d : G F → U I (B F)}
    {l c : J → M I (B F)} {b₀ l₀ : T → M I K}
    {L : IntermediateField F (B F)} [IsGalois F L]

lemma cUn [IsAlgClosed K] (hk : finiteOver K p) (ι : K →+* B F) (x : K) :
    Unram K v V (ι x) := by
  intro w _
  obtain ⟨n,hq,hx⟩ := hk x
  obtain ⟨y,hy,_⟩ := algFixed (liftK w) hq (coeV V (ι x)) (by rw [←map_pow,←map_pow,hx])
  exact ⟨PowerSeries.C y,hy⟩

def unRing (K : Type) [Field K] (v : Place F) (V : ValuationSubring (B F)) :
    Subring (B F) := by
  let S : Set (B F) := {x | x ∈ V ∧ Unram K v V x}
  refine Subring.mk' S ⟨⟨S,?_⟩,?_⟩ ⟨⟨⟨S,?_⟩,?_⟩,?_⟩ rfl rfl
  · rintro x y ⟨hx,ux⟩ ⟨hy,uy⟩
    refine ⟨mul_mem hx hy,?_⟩
    intro w hw
    obtain ⟨a,ha⟩ := ux w hw
    obtain ⟨b,hb⟩ := uy w hw
    exact ⟨a*b, by rw [map_mul,ha,hb,map_mul]⟩
  · exact ⟨one_mem _,fun w _ => ⟨1,by rw [map_one,map_one]⟩⟩
  · rintro x y ⟨hx,ux⟩ ⟨hy,uy⟩
    refine ⟨add_mem hx hy,?_⟩
    intro w hw
    obtain ⟨a,ha⟩ := ux w hw
    obtain ⟨b,hb⟩ := uy w hw
    exact ⟨a+b, by rw [map_add,ha,hb,map_add]⟩
  · exact ⟨zero_mem _,fun w _ => ⟨0,by rw [map_zero,map_zero]⟩⟩
  · rintro x ⟨hx,ux⟩
    refine ⟨neg_mem hx,?_⟩
    intro w hw
    obtain ⟨a,ha⟩ := ux w hw
    exact ⟨-a, by rw [map_neg,ha,map_neg]⟩

lemma Chart.unG (h : Chart v V ι he f g u)
    (hL : ∀ x ∈ L, x ∈ V → Unram K v V x)
    {x : B F} (hx : x ∈ V ∧ x ∈ L) : g x ∈ unRing K v V := by
  obtain ⟨a,ha⟩ := hL x hx.2 hx.1 _ h.sub
  have hg : g x ∈ V := by
    apply (memO V _).mp
    rw [←h.act _ _ ha]
    exact h.mem _
  refine ⟨hg,hL _ ?_ hg⟩
  exact (IntermediateField.normal_iff_forall_map_le'.mp
    (inferInstance : Normal F L) g) ⟨_,hx.2,rfl⟩

omit [Fintype J] in
lemma biSplit (hl : bi l c) (σ : G F →* Equiv.Perm I) (g : G F) :
    bi (tw (splitD F I) σ g ∘ l) (tw (splitD F I) σ g ∘ c) := by
  intro i j
  rw [Function.comp_apply,Function.comp_apply,spEq,spEq]
  have e : proj (Matrix.of fun a b => g (l i ((σ g).symm a) ((σ g).symm b)))
      (Matrix.of fun a b => g (c j ((σ g).symm a) ((σ g).symm b))) = g (proj (l i) (c j)) := by
    simp only [proj,Matrix.of_apply,map_sum,map_mul]
    conv_rhs => rw [←Equiv.sum_comp (σ g).symm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Equiv.sum_comp (σ g).symm (fun b => g (c j ((σ g).symm t) b) * g (l i ((σ g).symm t) b))]
  rw [e,hl i j,apply_ite g,map_zero,map_one]

lemma unConj {R : Subring (B F)}
    (hc : Frame H' d σ c) (hdg : d g ∈ H') (hl : bi l c)
    (hlm : ∀ t, rm R (l t)) (hcm : ∀ t, rm R (c t))
    (hlt : ∀ t, rm R (tw (splitD F I) σ g (l t)))
    (hct : ∀ t, rm R (tw (splitD F I) σ g (c t)))
    (x : U I (B F)) (hx : x ∈ H') (hm : rm R x.val) :
    rm R (cj (d g) x.val) ∧ rm R (cj (d g)⁻¹ x.val) := by
  have e : cj (d g) ∘ c = tw (splitD F I) σ g ∘ c := by
    funext j
    exact (cjInv ((muEq (d:=d) (σ:=σ) g _).symm.trans ((hc.fix j).2 g))).symm
  constructor
  · obtain ⟨a,ha⟩ := hc.combine _ (gmem ⟨x,hx⟩)
    change lin c a = x.val at ha
    rw [←ha,cj_lin,e]
    refine rm.lin hct ?_
    intro t
    rw [←hl.read a t,ha]
    exact (hlm t).proj hm
  · have hy : cj (d g)⁻¹ x.val ∈ alg H' :=
      gmem ⟨d g * x * (d g)⁻¹,H'.mul_mem (H'.mul_mem hdg hx) (H'.inv_mem hdg)⟩
    obtain ⟨a,ha⟩ := hc.combine _ hy
    have eq : lin (tw (splitD F I) σ g ∘ c) a = x.val := by
      rw [←e,←cj_lin,ha,←cjMul,inv_mul_cancel]
      simp [cj]
    rw [←ha]
    refine rm.lin hcm ?_
    intro t
    rw [←(biSplit hl σ g).read a t,eq]
    exact (hlt t).proj hm

lemma Chart.adUn [IsAlgClosed K] (h : Chart v V ι he f g u)
    (hk : finiteOver K p) (hH : ∀ x, x ∈ H ↔ ICv.good S x)
    (hg : ∀ x, x ∈ H' ↔ ICv.good S x) (r : Rec H b₀ l₀)
    (hc : Frame H' d σ c) (hdg : d g ∈ H')
    (hcm : ∀ t i j, c t i j ∈ V ∧ c t i j ∈ L) (hl : bi l c)
    (hlm : ∀ t i j, l t i j ∈ V ∧ l t i j ∈ L)
    (hL : ∀ x ∈ L, x ∈ V → Unram K v V x) (t : T) :
    (UnM K v V (cj (d g) (ι.mapMatrix (b₀ t))) ∧
      UnM K v V (cj (d g)⁻¹ (ι.mapMatrix (b₀ t)))) ∧
    ∀ i j, cj (d g) (ι.mapMatrix (b₀ t)) i j ∈ V ∧
      cj (d g)⁻¹ (ι.mapMatrix (b₀ t)) i j ∈ V := by
  let R := unRing K v V
  have plain (z : M I (B F)) (hz : ∀ i j, z i j ∈ V ∧ z i j ∈ L) : rm R z :=
    fun i j => ⟨(hz i j).1,hL _ (hz i j).2 (hz i j).1⟩
  have shift (z : M I (B F)) (hz : ∀ i j, z i j ∈ V ∧ z i j ∈ L) :
      rm R (tw (splitD F I) σ g z) := by
    rw [spEq]
    exact fun i j => h.unG hL (hz _ _)
  obtain ⟨x,hx,heq⟩ := r.images t
  have hy := (hg _).mpr (ICv.go ι ((hH _).mp hx))
  have hm : rm R (ICv.mp ι x).val :=
    fun i j => ⟨cMem hk ι _ _, cUn hk ι _⟩
  obtain ⟨hu,hv⟩ := unConj hc hdg hl (fun t => plain _ (hlm t))
    (fun t => plain _ (hcm t)) (fun t => shift _ (hlm t)) (fun t => shift _ (hcm t)) _ hy hm
  rw [←heq]
  exact ⟨⟨fun i j => (hu i j).2,fun i j => (hv i j).2⟩,
    fun i j => ⟨(hu i j).1,(hv i j).1⟩⟩

end
end ITw

open Filter Topology TMA ResearchSupport.Defs.Ramanujan EnvB ITw
namespace AdjL
noncomputable section

section DInt
variable {F I J : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {L : IntermediateField F (B F)} {V : ValuationSubring (B F)} {c : J → M I (B F)}

lemma dual_int (hi : LinearIndependent (B F) c) (hl : ∀ t i j, c t i j ∈ L)
    (hint : ∀ u : J → E V, (∀ i j, lin ((coeV V).mapMatrix ∘ c) u i j ∈ O V) ↔ ∀ i, u i ∈ O V) :
    ∃ l : J → M I (B F), bi l c ∧ ∀ t i j, l t i j ∈ V ∧ l t i j ∈ L := by
  classical
  let R := V.toSubring ⊓ L.toSubfield.toSubring
  let A := Fintype.linearCombination (B F) c
  have AA (t : J) : A (Pi.single t 1) = c t := by
    simp [A,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  have wo (u : J → B F) : (∀ i j, A u i j ∈ V) ↔ ∀ i, u i ∈ V := by
    have H := hint ((coeV V) ∘ u)
    rw [←lin_mp] at H
    change (∀ i j, coeV V (A u i j) ∈ O V) ↔ ∀ i, coeV V (u i) ∈ O V at H
    simpa only [memO] using H
  have cm (t i j) : c t i j ∈ R := by
    refine ⟨?_,hl t i j⟩
    rw [← AA t]
    apply (wo _).mpr _ i j
    intro k
    rw [Pi.single_apply]
    split <;> simp
  have Am (u : J → B F) (hu : ∀ i, u i ∈ R) (i j) : A u i j ∈ R := by
    rw [show A u = lin c u from rfl,lin,Matrix.sum_apply]
    exact sum_mem fun t _ => mul_mem (hu t) (cm t i j)
  have aux (s : Finset J) : ∃ q : M I (B F) →ₗ[B F] (J → B F),
      (∀ t ∈ s, q (c t) = Pi.single t 1) ∧ (∀ x, ∀ t ∉ s, q x t = 0) ∧
      ∀ x : M I (B F), (∀ i j, x i j ∈ R) → ∀ t, q x t ∈ R := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp,by simp,fun _ _ _ => zero_mem _⟩
    | @insert a s ha ih =>
      obtain ⟨q,qc,q0,qm⟩ := ih
      let r : M I (B F) →ₗ[B F] M I (B F) := LinearMap.id - A.comp q
      let w := Pi.single a (1 : B F) - q (c a)
      have wa : w a = 1 := by simp [w,q0 _ _ ha]
      have wm (t) : w t ∈ R := by
        refine sub_mem ?_ (qm _ (cm a) _)
        rw [Pi.single_apply]
        split <;> simp
      have rm (x : M I (B F)) (hx : ∀ i j, x i j ∈ R) (i j) : r x i j ∈ R :=
        sub_mem (hx i j) (Am _ (qm x hx) i j)
      have rw' : A w = r (c a) := by simp only [w,map_sub,AA]; rfl
      have nonzero : ∃ ij : I × I, r (c a) ij.1 ij.2 ≠ 0 := by
        by_contra! no
        have z : A w = A 0 := by
          rw [rw',map_zero]
          ext i j
          exact no (i,j)
        have wz := linearIndependent_iff_injective_fintypeLinearCombination.mp hi z
        exact one_ne_zero (wa.symm.trans (congrFun wz a))
      obtain ⟨k,hk⟩ := nonzero
      obtain ⟨ij,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (I × I))
        (fun z => V.valuation (r (c a) z.1 z.2)) ⟨k,Finset.mem_univ k⟩
      let x := r (c a) ij.1 ij.2
      have ne : x ≠ 0 := by
        intro h
        have e := hm k (Finset.mem_univ _)
        change _ ≤ V.valuation x at e
        rw [h,map_zero,nonpos_iff_eq_zero,map_eq_zero] at e
        exact hk e
      have xm : x⁻¹ ∈ R := by
        refine ⟨?_,show x⁻¹ ∈ L from inv_mem (show x ∈ L from (rm _ (cm a) _ _).2)⟩
        suffices ∀ t, (x⁻¹ • w) t ∈ V by simpa [wa] using this a
        apply (wo _).mp
        intro i j
        rw [map_smul,rw',Matrix.smul_apply,smul_eq_mul,mul_comm,←div_eq_mul_inv,
          ←V.valuation_le_one_iff,map_div₀,div_le_one₀ (show 0 < V.valuation x by simp [pos_iff_ne_zero,ne])]
        exact hm (i,j) (Finset.mem_univ _)
      let Q : M I (B F) →ₗ[B F] (J → B F) :=
        { toFun := fun y => q y + (r y ij.1 ij.2 * x⁻¹) • w
          map_add' := by
            intro y z
            simp only [map_add,Matrix.add_apply,add_mul,add_smul]
            abel
          map_smul' := by
            intro b y
            simp only [map_smul,Matrix.smul_apply,smul_eq_mul,smul_add,mul_assoc,
              smul_smul,RingHom.id_apply] }
      refine ⟨Q,?_,?_,?_⟩
      · intro t ht
        change q (c t) + (r (c t) ij.1 ij.2 * x⁻¹) • w = _
        rcases Finset.mem_insert.mp ht with rfl | ht
        · rw [show r (c _) ij.1 ij.2 = x from rfl,mul_inv_cancel₀ ne,one_smul]
          simp only [w,add_sub_cancel]
        have rz : r (c t) = 0 := by
          change c t - A (q (c t)) = 0
          rw [qc t ht,AA,sub_self]
        rw [rz,Matrix.zero_apply,zero_mul,zero_smul,add_zero,qc t ht]
      · intro y t ht
        simp only [Finset.mem_insert,not_or] at ht
        change q y t + _ * w t = 0
        simp [q0 _ _ ht.2,w,ht.1]
      · intro y hy t
        exact add_mem (qm y hy t) (mul_mem (mul_mem (rm _ hy _ _) xm) (wm _))
  obtain ⟨q,hq,_,qm⟩ := aux Finset.univ
  refine ⟨fun t => Matrix.of fun i j => q (Matrix.single i j 1) t,?_,?_⟩
  · intro i j
    rw [projs,hq j (Finset.mem_univ _),Pi.single_apply]
  · intro t i j
    apply qm
    intro a b
    rw [Matrix.single_apply]
    split <;> simp
end DInt
section Finish
open MvPolynomial
variable {F K I J T : Type} [Field F] [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype T]
  {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I K)}
  {H' : Subgroup (U I (B F))} {σ : G F →* Equiv.Perm I}
  {d : G F → U I (B F)} {b c l : J → M I (B F)}
  {b₀ l₀ : T → M I K} {v : Place F} {V : ValuationSubring (B F)}
  {u : PS K →+* E V} {g : G F} {ι : K →+* B F}
  {p n m : ℕ} [Fact p.Prime] [CharP K p] [CharP F p] [IsAlgClosed K]
  {ep : p^m ≠ 0}

lemma finish [(vanI (pts H')).IsPrime]
    (h : Chart v V ι ep (fr K p n) g u)
    (hq : 1 < p ^ n)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hg : ∀ x, x ∈ H' ↔ ICv.good S x)
    (hs : stable H' σ) (r : Rec H b₀ l₀)
    (hb : Frame H' (splitD F I) σ b) (hc : Frame H' d σ c) (hl : bi l c)
    (hjb : ∀ u : J → E V, (∀ i j, lin ((coeV V).mapMatrix ∘ b) u i j ∈ O V) ↔ ∀ i, u i ∈ O V)
    (hjc : ∀ u : J → E V, (∀ i j, lin ((coeV V).mapMatrix ∘ c) u i j ∈ O V) ↔ ∀ i, u i ∈ O V)
    (hB : ∀ j, UnM K v V (b j)) (hC : ∀ j, UnM K v V (c j)) (hL : ∀ j, UnM K v V (l j))
    (z : U I (B F)) (heq : ∀ x ∈ alg H', cj z x = cj (d g) x) (hz : z ∈ H')
    (hd : ∀ i j, Unram K v V (z.val i j ^ p^m) ∧ Unram K v V (z.inv i j ^ p^m))
    (ht : ∀ t, UnM K v V (cj z (ι.mapMatrix (b₀ t))) ∧
      UnM K v V (cj z⁻¹ (ι.mapMatrix (b₀ t)))) :
    ∃ a : U I (E V), ICv.good S a ∧ (∀ i j, a.val i j ∈ O V ∧ a.inv i j ∈ O V) ∧
      (∃! q : U J (E V), ∀ i, cj a ((coeV V).mapMatrix (b i)) =
        lin ((coeV V).mapMatrix ∘ c) (fun j => q.val j i)) ∧
      ∀ q : U J (E V), (∀ i, cj a ((coeV V).mapMatrix (b i)) =
        lin ((coeV V).mapMatrix ∘ c) (fun j => q.val j i)) → ∀ i j,
        q.val i j ∈ ground (coeV V) ∧ q.inv i j ∈ ground (coeV V) ∧
        q.val i j ∈ O V ∧ q.inv i j ∈ O V := by
  classical
  let e : G F → U I (B F) := fun s => if s = g then z else d s
  have eg : e g = z := by simp [e]
  have hc' : Frame H' e σ c := by
    refine ⟨hc.ind,hc.span,fun i => ⟨(hc.fix i).1,fun s => ?_⟩⟩
    by_cases neq : s = g
    · subst s
      have he : tw (splitD F I) σ g (c i) = cj z (c i) := by
        rw [heq _ (hc.mem i)]
        exact cjInv ((muEq (d:=d) (σ:=σ) g _).symm.trans ((hc.fix i).2 g))
      change tw e σ g (c i) = _
      rw [muEq,eg,he,cj,←mul_assoc,←mul_assoc,z.val_inv,one_mul,mul_assoc,z.val_inv,mul_one]
    · rw [show e s = d s from by simp [e,neq]]
      exact (hc.fix i).2 s
  obtain ⟨a,y,ha,ta,ey,ea⟩ := h.solution hq hH hg hs r z hz hd ht
  let A := ICv.mp u a
  let φ := coeV V
  have good : ICv.good S A := ICv.go u ha
  have ma : rm (O V).toSubring A.val := fun i j => h.mem _
  have mai : rm (O V).toSubring A.inv := fun i j => h.mem _
  refine ⟨A,good,fun i j => ⟨ma i j,mai i j⟩,?_,?_⟩
  · obtain ⟨q,hq⟩ := hb.transform hc hg φ A good
    refine ⟨q,hq,fun r hr => ?_⟩
    apply Units.ext
    ext i j
    exact Fintype.linearIndependent_iffₛ.mp (hc.li φ) _ _ ((hr j).symm.trans (hq j)) i
  intro q eq
  have groundQ (i j : J) : q.val i j ∈ ground φ := by
    have ey' : ICv.mp u y = ICv.mp φ (e g) := by rw [eg]; exact ey
    refine h.groundLin hc' hC a y ey' ea _ (hb.fix j) (hB j) _ (eq j) ?_ i
    intro t
    have hread := (hl.map φ).read (fun k => q.val k j) t
    rw [←eq] at hread
    rw [←hread]
    exact (h.mun (hL t)).proj (h.conj hH hg r ta _ (hB j) (hb.mem j))
  have bv (u : J → E V) (hu : ∀ i, u i ∈ O V) :
      rm (O V).toSubring (lin (φ.mapMatrix ∘ b) u) := (hjb u).mpr hu
  have cv (u : J → E V) (hu : ∀ i, u i ∈ O V) :
      rm (O V).toSubring (lin (φ.mapMatrix ∘ c) u) := (hjc u).mpr hu
  have wq (u : J → E V) : (∀ i, q.val.mulVec u i ∈ O V) ↔ ∀ i, u i ∈ O V := by
    have e0 := changeLin q.val (φ.mapMatrix ∘ b) (φ.mapMatrix ∘ c) A eq u
    constructor
    · intro hu
      apply (hjb u).mp
      have w := cv _ hu
      rw [←e0] at w
      have w' := (ma.mul w).mul mai
      rw [cj,←mul_assoc,←mul_assoc,A.val_inv,one_mul,mul_assoc,A.val_inv,mul_one] at w'
      exact w'
    intro hu
    apply (hjc _).mp
    rw [←e0]
    exact (mai.mul (bv _ hu)).mul ma
  intro i j
  have onej (t : J) : (Pi.single j 1 : J → E V) t ∈ O V := by
    rw [Pi.single_apply]
    split <;> simp
  refine ⟨groundQ i j,subInv _ q groundQ i j,?_,?_⟩
  · simpa using (wq _).mpr onej i
  · have w := (wq (q.inv.mulVec (Pi.single j 1))).mp
    rw [Matrix.mulVec_mulVec,q.val_inv,Matrix.one_mulVec] at w
    simpa using w onej i
end Finish

end
end AdjL

open Filter Topology TMA ResearchSupport.Defs.Ramanujan EnvB ITw
namespace AdjL
noncomputable section

section Fns
variable {K L X : Type} [Field K] [Field L] [Algebra K L]
    (A : Subalgebra K (X → L)) (Y : Set X) (V : ValuationSubring L)
def DenseC := ∀ f ∈ A, f ≠ (0 : X → L) → ∃ y ∈ Y, f y ≠ 0
def ValC := ∀ f ∈ A, ∀ y ∈ Y, f y ∈ (algebraMap K L).range
def Bounded (x : X) := ∀ f ∈ A, f x ∈ V

lemma maxAux (hd : DenseC A Y) (hc : ValC A Y)
    (hk : ∀ a, algebraMap K L a ∈ V) {z : X} (hz : Bounded A V z)
    {J : Type} (s : Finset J) (c : J → L) (f : J → X → L)
    (hf : ∀ i ∈ s, f i ∈ A)
    (ha : ∀ y ∈ Y, V.valuation (∑ i ∈ s, c i * f i y) < 1) :
    V.valuation (∑ i ∈ s, c i * f i z) < 1 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s his ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs (j) (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    by_cases h0 : f i = 0
    · simp only [Finset.sum_insert his,h0,Pi.zero_apply,mul_zero,zero_add] at ha ⊢
      exact ih f hfs ha
    obtain ⟨y,hy,ne⟩ := hd _ hfi h0
    have he (j) (hj : j ∈ s) :
        (fun x => f j x - (f j y / f i y) * f i x) ∈ A := by
      obtain ⟨a,ea⟩ := hc _ (hfs j hj) _ hy
      obtain ⟨b,eb⟩ := hc _ hfi _ hy
      rw [←ea,←eb,←map_div₀]
      exact A.sub_mem (hfs j hj) (A.mul_mem (A.algebraMap_mem (a/b)) hfi)
    let r := ∑ j ∈ insert i s, c j * f j y
    have sm (x : X) (hx : Bounded A V x) : V.valuation (r * (f i x / f i y)) < 1 := by
      have hu : (f i y)⁻¹ ∈ V := by
        obtain ⟨b,eb⟩ := hc _ hfi _ hy
        rw [←eb,←map_inv₀]
        exact hk _
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr
        (by rw [div_eq_mul_inv]; exact mul_mem (hx _ hfi) hu))) (ha _ hy)
    have eq (x : X) :
        (∑ j ∈ s, c j * (f j x - (f j y / f i y) * f i x)) =
        (∑ j ∈ insert i s, c j * f j x) - r * (f i x / f i y) := by
      have t (j : J) : c j * (f j x - (f j y / f i y) * f i x) =
          c j * f j x - c j * f j y * (f i x / f i y) := by ring
      simp only [r,t,Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_insert his]
      field_simp
      ring
    have hb (x : X) (hx : x ∈ Y) : Bounded A V x := by
      intro a ha
      obtain ⟨b,eb⟩ := hc a ha _ hx
      rw [←eb]
      exact hk b
    have out := ih (fun j x => f j x - (f j y / f i y) * f i x) he (by
      intro x hx
      rw [eq]
      exact lt_of_le_of_lt (V.valuation.map_sub _ _) (max_lt (ha x hx) (sm x (hb x hx))))
    rw [eq] at out
    have key := lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt out (sm z hz))
    rwa [sub_add_cancel] at key

abbrev extS := Submodule.span L (A : Set (X → L))

lemma maxV (hd : DenseC A Y) (hc : ValC A Y)
    (hk : ∀ a, algebraMap K L a ∈ V) {z : X} (hz : Bounded A V z)
    {f : X → L} (hf : f ∈ extS A)
    (ha : ∀ y ∈ Y, V.valuation (f y) < 1) :
    V.valuation (f z) < 1 := by
  obtain ⟨c,t,ht,_,rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hf
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at ha ⊢
  exact maxAux A Y V hd hc hk hz t c id (fun _ hi => ht hi) ha

lemma extMul {f g : X → L} (hf : f ∈ extS A) (hg : g ∈ extS A) : f*g ∈ extS A := by
  have le : extS A * extS A ≤ extS A := by
    rw [extS,Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact A.mul_mem hx hy
  exact le (Submodule.mul_mem_mul hf hg)

lemma extConst (c : L) : (fun _ : X => c) ∈ extS A := by
  have h : (1 : X → L) ∈ extS A := Submodule.subset_span (A.one_mem)
  convert (extS A).smul_mem c h using 1
  ext
  simp
end Fns
section Move
variable {K L X : Type} [Field K] [Field L] [Algebra K L] [Group X]
    {A : Subalgebra K (X → L)} {Y : Set X} {V : ValuationSubring L}
lemma shiftPoint (hd : DenseC A Y) (hc : ValC A Y)
    (hk : ∀ a, algebraMap K L a ∈ V) {x : X}
    (hx : ∀ y ∈ Y, Bounded A V (x*y)) (hi : ∀ y ∈ Y, Bounded A V (x⁻¹*y))
    {h : X → L} (hh : h ∈ A) (hn : h ≠ 0)
    (ht : (fun z : X => h (x*z)) ∈ extS A) :
    ∃ y ∈ Y, h (x*y) ≠ 0 ∧ (h (x*y))⁻¹ ∈ V := by
  by_contra! he
  have ha (y : X) (hy : y ∈ Y) : V.valuation (h (x*y)) < 1 := by
    apply lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr (hx y hy _ hh))
    intro e
    have h0 : h (x*y) ≠ 0 := fun hz => zero_ne_one (by rw [hz,map_zero] at e; exact e)
    exact he y hy h0 ((V.valuation_le_one_iff _).mp (by rw [map_inv₀,e,inv_one]))
  obtain ⟨z,hz,hne⟩ := hd h hh hn
  have w := maxV A Y V hd hc hk (hi z hz) ht ha
  rw [mul_inv_cancel_left] at w
  obtain ⟨a,ea⟩ := hc h hh z hz
  have hu : (h z)⁻¹ ∈ V := by rw [←ea,←map_inv₀];exact hk _
  have hr := lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr hu)) w
  rw [←map_mul,mul_inv_cancel₀ hne,map_one] at hr
  exact (lt_irrefl _) hr
end Move

section Coordinates
open MvPolynomial
variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
    {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I K)} (P : Subgroup (U I L))
def xyz (i : Z I) (x : P) := ICv.coord x.val i
def coordA (K : Type) [Field K] [Algebra K L] :=
  Algebra.adjoin K (Set.range (xyz P))
def constY (H : Subgroup (U I K)) : Set P :=
  {y | ∃ k ∈ H, ICv.mp (algebraMap K L) k = y.val}
lemma coordPoly {f : P → L} (hf : f ∈ coordA P K) :
    ∃ p : R (Z I) K, ∀ x : P, f x = aeval (ICv.coord x.val) p := by
  induction hf using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact ⟨X i, fun x => by rw [aeval_X];rfl⟩
  | algebraMap c => exact ⟨C c,fun x => by rw [aeval_C]; rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q,fun x => by rw [map_add,Pi.add_apply,hp,hq]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p*q,fun x => by rw [map_mul,Pi.mul_apply,hp,hq]⟩

lemma valCoord (H : Subgroup (U I K)) : ValC (coordA P K) (constY P H) := by
  intro f hf y hy
  obtain ⟨k,_,he⟩ := hy
  obtain ⟨p,hp⟩ := coordPoly P hf
  refine ⟨aeval (ICv.coord k) p,?_⟩
  rw [hp,←he]
  exact pointEv (IsScalarTower.toAlgHom K K L) k p

lemma denseCoord [IsAlgClosed K] (hH : ∀ x, x ∈ H ↔ ICv.good S x)
    (hg : ∀ x, x ∈ P ↔ ICv.good S x) :
    DenseC (coordA P K) (constY P H) := by
  intro f hf hn
  obtain ⟨p,hp⟩ := coordPoly P hf
  by_contra! he
  have e : p ∈ vanI (pts H) := by
    apply memI.mpr
    intro x hx
    apply (algebraMap K L).injective
    rw [map_zero]
    let y : P := ⟨ICv.mp (algebraMap K L) x,(hg _).mpr (ICv.go _ ((hH _).mp hx))⟩
    exact (pointEv (IsScalarTower.toAlgHom K K L) x p).trans
      ((hp y).symm.trans (he y ⟨x,hx,rfl⟩))
  exact hn (funext fun x => (hp x).trans (vanK hH x.val ((hg _).mp x.property) _ e))

lemma coordDomain [IsAlgClosed K] [(vanI (pts P)).IsPrime]
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hg : ∀ x, x ∈ P ↔ ICv.good S x) :
    IsDomain (coordA P K) := by
  have : (vanI (pts H)).IsPrime := primeK (algebraMap K L) hg hH
  have test (f : coordA P K) : ∃ p : R (Z I) K, ∀ (x : U I K) (hx : x ∈ H),
      f.val ⟨ICv.mp (algebraMap K L) x,(hg _).mpr (ICv.go _ ((hH x).mp hx))⟩ =
        algebraMap K L (aeval (ICv.coord x) p) := by
    obtain ⟨p,hp⟩ := coordPoly P f.property
    exact ⟨p, fun x hx => (hp _).trans (pointEv (IsScalarTower.toAlgHom K K L) x p).symm⟩
  have rev (f : coordA P K) (p : R (Z I) K)
      (hp : ∀ (x : U I K) (hx : x ∈ H),
        f.val ⟨ICv.mp (algebraMap K L) x,(hg _).mpr (ICv.go _ ((hH _).mp hx))⟩ =
        algebraMap K L (aeval (ICv.coord x) p)) (hz : p ∈ vanI (pts H)) : f = 0 := by
    by_contra h
    obtain ⟨y,⟨x,hx,ex⟩,hn⟩ := denseCoord P hH hg _ f.property (fun e => h (Subtype.ext e))
    have e := hp x hx
    rw [memI.mp hz x hx,map_zero] at e
    exact hn (Eq.trans (congrArg f.val (Subtype.ext ex.symm)) e)
  have : NoZeroDivisors (coordA P K) := by
    constructor
    intro f g e
    obtain ⟨p,hp⟩ := test f
    obtain ⟨q,hq⟩ := test g
    have he : p*q ∈ vanI (pts H) := by
      apply memI.mpr
      intro x hx
      apply (algebraMap K L).injective
      rw [map_mul,map_mul,←hp x hx,←hq x hx,map_zero]
      exact congrFun (congrArg Subtype.val e) _
    exact (Ideal.IsPrime.mem_or_mem inferInstance he).imp (rev f p hp) (rev g q hq)
  exact NoZeroDivisors.to_isDomain _
end Coordinates
section Action
variable {I T K L X : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Field K] [Field L] [Algebra K L] {b l : T → M I K}
    {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I K)} {P : Subgroup (U I L)}

def Both (b : T → M I K) (C : Subring (X → L)) (x : X → U I L) :=
  ∀ t i j, (fun a => cj (x a) ((algebraMap K L).mapMatrix (b t)) i j) ∈ C ∧
    (fun a => cj (x a)⁻¹ ((algebraMap K L).mapMatrix (b t)) i j) ∈ C

def adG (P : Subgroup (U I L)) (b : T → M I K) : Set (P → L) :=
  {f | ∃ t i j, f = (fun a : P => cj a.val ((algebraMap K L).mapMatrix (b t)) i j) ∨
    f = (fun a : P => cj a.val⁻¹ ((algebraMap K L).mapMatrix (b t)) i j)}
def adA (P : Subgroup (U I L)) (b : T → M I K) := Algebra.adjoin K (adG P b)

omit [Fintype T] in
lemma bothOf (P : Subgroup (U I L)) (b : T → M I K) :
    Both b (adA P b).toSubring (fun x : P => x.val) := by
  intro t i j
  exact ⟨Algebra.subset_adjoin (s:=adG P b) ⟨t,i,j,Or.inl rfl⟩,
    Algebra.subset_adjoin (s:=adG P b) ⟨t,i,j,Or.inr rfl⟩⟩

omit [Fintype T] in
lemma adInd {W : Type} [CommRing W] (C : Subring W) (e : (P → L) →+* W)
    (hk : ∀ a : K, e (fun _ => algebraMap K L a) ∈ C)
    (hb : ∀ t i j, e (fun x : P => cj x.val ((algebraMap K L).mapMatrix (b t)) i j) ∈ C ∧
      e (fun x : P => cj x.val⁻¹ ((algebraMap K L).mapMatrix (b t)) i j) ∈ C) :
    ∀ f ∈ adA P b, e f ∈ C := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨t,i,j,rfl|rfl⟩ := h
    · exact (hb t i j).1
    · exact (hb t i j).2
  | algebraMap a => exact hk a
  | add f g _ _ hf hg => rw [map_add];exact add_mem hf hg
  | mul f g _ _ hf hg => rw [map_mul];exact mul_mem hf hg

omit [Fintype T] in
lemma adLe (P : Subgroup (U I L)) (b : T → M I K) : adA P b ≤ coordA P K := by
  let C := (coordA P K).toSubring
  have hv (i j : I) : (fun a : P => a.val.val i j) ∈ C :=
    Algebra.subset_adjoin (s:=Set.range (xyz P)) ⟨(true,i,j),rfl⟩
  have hi (i j : I) : (fun a : P => a.val.inv i j) ∈ C :=
    Algebra.subset_adjoin (s:=Set.range (xyz P)) ⟨(false,i,j),rfl⟩
  refine adInd (b:=b) C (RingHom.id _) (fun c => (coordA P K).algebraMap_mem c) ?_
  intro t i j
  have hc (s u : I) : (fun _ : P => algebraMap K L (b t s u)) ∈ C :=
    (coordA P K).algebraMap_mem _
  constructor
  · have h := C.sum_mem (t:=Finset.univ) fun k _ =>
      C.mul_mem (C.sum_mem (t:=Finset.univ) fun q _ => C.mul_mem (hi i q) (hc q k)) (hv k j)
    convert h using 1
    ext a
    simp only [RingHom.id_apply,Pi.mul_apply,Finset.sum_apply,cj,Matrix.mul_apply,
      RingHom.mapMatrix_apply,Matrix.map_apply]
  · have h := C.sum_mem (t:=Finset.univ) fun k _ =>
      C.mul_mem (C.sum_mem (t:=Finset.univ) fun q _ => C.mul_mem (hv i q) (hc q k)) (hi k j)
    convert h using 1
    ext a
    simp only [RingHom.id_apply,Pi.mul_apply,Finset.sum_apply,cj,Matrix.mul_apply,
      RingHom.mapMatrix_apply,Matrix.map_apply]
    rfl

lemma bothMul [IsAlgClosed K]
    (r : Rec H b l) (hH : ∀ x, x ∈ H ↔ ICv.good S x)
    (hg : ∀ x, x ∈ P ↔ ICv.good S x) {C : Subring (X → L)}
    (hk : ∀ a : K, (fun _ : X => algebraMap K L a) ∈ C)
    {x y : X → U I L} (hx : ∀ a, x a ∈ P) (hy : ∀ a, y a ∈ P)
    (h₁ : Both b C x) (h₂ : Both b C y) :
    Both b C (fun a => x a * y a) := by
  let e := algebraMap K L
  have step (t : T) (i j : I) (u w : X → U I L) (hu : ∀ a, u a ∈ P)
      (ha : ∀ i j, (fun a => cj (u a) (e.mapMatrix (b t)) i j) ∈ C)
      (hb : ∀ s, (fun a => cj (w a) (e.mapMatrix (b s)) i j) ∈ C) :
      (fun a => cj (u a * w a) (e.mapMatrix (b t)) i j) ∈ C := by
    let z := fun a => cj (u a) (e.mapMatrix (b t))
    obtain ⟨k,hk₀,ek⟩ := r.images t
    have hm := (hg _).mpr (ICv.go e ((hH _).mp hk₀))
    have he (a : X) : lin (e.mapMatrix ∘ b) (fun s => proj (e.mapMatrix (l s)) (z a)) = z a := by
      unfold z
      rw [←ek]
      exact r.gen hH e ((u a)⁻¹ * ICv.mp e k * u a)
        ((hg _).mp (P.mul_mem (P.mul_mem (P.inv_mem (hu a)) hm) (hu a)))
    have hpr (s : T) : (fun a => proj (e.mapMatrix (l s)) (z a)) ∈ C := by
      have hh := C.sum_mem (t:=Finset.univ) fun i _ =>
        C.sum_mem (t:=Finset.univ) fun j _ => C.mul_mem (ha i j) (hk (l s i j))
      convert hh using 1
      ext a
      simp only [proj,Finset.sum_apply,Pi.mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,z,e]
    have hh := C.sum_mem (t:=Finset.univ) fun s _ => C.mul_mem (hpr s) (hb s)
    convert hh using 1
    ext a
    rw [cjMul]
    change cj (w a) (z a) i j = _
    conv_lhs => rw [←he a,cj_lin]
    simp only [lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_apply,
      Pi.mul_apply,Function.comp_apply]
  intro t i j
  refine ⟨step t i j x y hx (fun i j => (h₁ t i j).1) (fun s => (h₂ s i j).1),?_⟩
  simp only [mul_inv_rev]
  exact step t i j (fun a => (y a)⁻¹) (fun a => (x a)⁻¹) (fun a => P.inv_mem (hy a))
    (fun i j => (h₂ t i j).2) (fun s => (h₁ s i j).2)
end Action
section Shift
variable {I T K L : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Field K] [Field L] [Algebra K L] {b l : T → M I K}
    {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I K)} {P : Subgroup (U I L)}

def prefn {X : Type} (L : Type) [Field L] (g : X → X) : (X → L) →+* (X → L) where
  toFun f := f ∘ g
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma rightAd [IsAlgClosed K] (r : Rec H b l) (hH : ∀ x, x ∈ H ↔ ICv.good S x)
    (hg : ∀ x, x ∈ P ↔ ICv.good S x) (y : P) (hy : y ∈ constY P H) :
    ∀ a ∈ adA P b, (fun z : P => a (z*y)) ∈ adA P b := by
  let A := adA P b
  have hc (f : P → L) (hf : f ∈ A) : (fun _ : P => f y) ∈ A.toSubring := by
    obtain ⟨u,he⟩ := valCoord P H _ (adLe P b hf) y hy
    rw [←he]
    exact A.algebraMap_mem u
  have ha : Both b A.toSubring (fun _ : P => y.val) := by
    intro t i j
    exact ⟨hc _ (bothOf P b t i j).1, hc _ (bothOf P b t i j).2⟩
  refine adInd (P:=P) (b:=b) A.toSubring (prefn L (· * y)) (fun a => A.algebraMap_mem a) ?_
  exact bothMul r hH hg (fun c => A.algebraMap_mem c)
    (fun a => a.property) (fun _ => y.property) (bothOf P b) ha

lemma leftAd [IsAlgClosed K] (r : Rec H b l) (hH : ∀ x, x ∈ H ↔ ICv.good S x)
    (hg : ∀ x, x ∈ P ↔ ICv.good S x) (x : P) :
    ∀ a ∈ adA P b, (fun z : P => a (x*z)) ∈ extS (adA P b) := by
  let A := adA P b
  let C := Algebra.adjoin L (A : Set (P → L))
  have hc (v : L) : (fun _ : P => v) ∈ C.toSubring := C.algebraMap_mem v
  have ha : Both b C.toSubring (fun z : P => z.val) := by
    intro t i j
    exact ⟨Algebra.subset_adjoin (s:=(A : Set (P → L))) (bothOf P b t i j).1,
      Algebra.subset_adjoin (s:=(A : Set (P → L))) (bothOf P b t i j).2⟩
  have hx : Both b C.toSubring (fun _ : P => x.val) := fun _ _ _ => ⟨hc _,hc _⟩
  have step : ∀ a ∈ A, (fun z : P => a (x*z)) ∈ C := by
    refine adInd (P:=P) (b:=b) C.toSubring (prefn L (x * ·)) (fun _ => hc _) ?_
    exact bothMul r hH hg (fun _ => hc _) (fun _ => x.property) (fun z => z.property) hx ha
  have toExt (f : P → L) (hf : f ∈ C) : f ∈ extS A := by
    induction hf using Algebra.adjoin_induction with
    | mem _ h => exact Submodule.subset_span h
    | algebraMap a => exact extConst A a
    | add _ _ _ _ h g => exact (extS A).add_mem h g
    | mul _ _ _ _ h g => exact extMul A h g
  exact fun a ha => toExt _ (step a ha)

omit [Fintype T] in
lemma adAt (C : Subring L) (hc : ∀ a : K, algebraMap K L a ∈ C)
    {x : P} (h : ∀ t i j, cj x.val ((algebraMap K L).mapMatrix (b t)) i j ∈ C ∧
      cj x.val⁻¹ ((algebraMap K L).mapMatrix (b t)) i j ∈ C) :
    ∀ a ∈ adA P b, a x ∈ C := by
  exact adInd (P:=P) (b:=b) C (Pi.evalRingHom (fun _ : P => L) x) hc h
end Shift

lemma shiftLift {X F K T : Type} [Group X] [Field F] [Field K] [Algebra K (B F)]
    [Finite T] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A D : Subalgebra K (X → B F)} [IsDomain D] [Algebra.FiniteType K D]
    (hAD : A ≤ D) (d : T → D) {Y : Set X} {v : Place F} {V : ValuationSubring (B F)}
    (hd : DenseC A Y) (hc : ValC A Y) (hk : ∀ a, algebraMap K (B F) a ∈ V)
    {x : X} (hx : ∀ y ∈ Y, ∀ a ∈ A, a (x*y) ∈ unRing K v V)
    (hi : ∀ y ∈ Y, Bounded A V (x⁻¹*y)) (ht : ∀ a ∈ A, (fun z : X => a (x*z)) ∈ extS A) :
    ∃ (y : X) (_ : y ∈ Y) (ψ : D →+* B F) (m : ℕ),
      (∀ a : D, a.val ∈ A → ψ a = a.val (x*y)) ∧
      ∀ i, ψ (d i) ∈ V ∧ Unram K v V (ψ (d i) ^ p^m) := by
  let i := Subalgebra.inclusion hAD
  let : IsDomain A := Function.Injective.isDomain i (Subalgebra.inclusion_injective hAD)
  let : Algebra A D := i.toRingHom.toAlgebra
  let : IsScalarTower K A D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FaithfulSMul A D :=
    (faithfulSMul_iff_algebraMap_injective A D).mpr (Subalgebra.inclusion_injective hAD)
  let : Algebra.FiniteType A D := Algebra.FiniteType.of_restrictScalars_finiteType K A D
  let : CharP A p := CharP.of_ringHom_of_ne_zero (algebraMap K A) p (Fact.out : p.Prime).ne_zero
  obtain ⟨h,hn,hh⟩ := unramLift (A:=A) p d K v V
  obtain ⟨y,hy,hn',hi'⟩ := shiftPoint hd hc hk
    (fun y hy a ha => (hx y hy a ha).1) hi h.property
      (fun e => hn (Subtype.ext e)) (ht _ h.property)
  let φ := (Pi.evalRingHom (fun _ : X => B F) (x*y)).comp A.val.toRingHom
  obtain ⟨ψ,hψ,m,hm⟩ := hh φ (fun a => hx y hy _ a.property) hn' hi'
  exact ⟨y,hy,ψ,m,fun a ha => hψ ⟨a.val,ha⟩,hm⟩

section Point
variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
    {S : Set (MvPolynomial (Z I) ℤ)} {P : Subgroup (U I L)}

lemma coordPoint (hg : ∀ x, x ∈ P ↔ ICv.good S x) (ψ : coordA P K →+* L)
    (hc : ∀ a, ψ (algebraMap K (coordA P K) a) = algebraMap K L a) :
    ∃ z : P, ∀ a : coordA P K, ψ a = a.val z := by
  let D := coordA P K
  let ev (x : P) : D →ₐ[K] L := (Pi.evalAlgHom K (fun _ : P => L) x).comp D.val
  have extM {a b : M I D}
      (h : ∀ x : P, (ev x).toRingHom.mapMatrix a = (ev x).toRingHom.mapMatrix b) :
      a = b :=
    Matrix.ext fun i j => Subtype.ext (funext fun x => congrArg (fun w => w i j) (h x))
  have hm (i : Z I) : xyz P i ∈ D := Algebra.subset_adjoin (Set.mem_range_self i)
  let a : M I D := Matrix.of fun i j => ⟨_,hm (true,i,j)⟩
  let b : M I D := Matrix.of fun i j => ⟨_,hm (false,i,j)⟩
  have ha (x : P) : (ev x).toRingHom.mapMatrix a = x.val.val := rfl
  have hb (x : P) : (ev x).toRingHom.mapMatrix b = x.val.inv := rfl
  have ab : a*b = 1 := extM fun x => by rw [map_mul,map_one,ha,hb,x.val.val_inv]
  have ba : b*a = 1 := extM fun x => by rw [map_mul,map_one,ha,hb,x.val.inv_val]
  let u : U I D := ⟨a,b,ab,ba⟩
  have ue (x : P) : ICv.mp (ev x).toRingHom u = x.val := Units.ext (ha x)
  have hu : ICv.good S u := by
    intro f hf
    refine Subtype.ext (funext fun x => ?_)
    change (ev x).toRingHom (ICv.ev u f) = 0
    rw [ICv.evmap,ue]
    exact (hg _).mp x.property _ hf
  let z : P := ⟨ICv.mp ψ u,(hg _).mpr (ICv.go ψ hu)⟩
  let Ψ : D →ₐ[K] L := ⟨ψ,hc⟩
  refine ⟨z,?_⟩
  intro q
  obtain ⟨f,hf⟩ := coordPoly P q.property
  have he : q = MvPolynomial.aeval (ICv.coord u) f := by
    refine Subtype.ext (funext fun x => ?_)
    change q.val x = ev x (MvPolynomial.aeval (ICv.coord u) f)
    rw [pointEv,ue,hf]
  rw [hf,he]
  exact pointEv Ψ u f
end Point

section Back
variable {I T K F : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Field K] [Field F] {b l : T → M I K}
    {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I K)}
    {P : Subgroup (U I (B F))}

lemma backSame [IsAlgClosed K] [Algebra K (B F)]
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hg : ∀ x, x ∈ P ↔ ICv.good S x)
    (r : Rec H b l) (x z y : P) (he : ∀ f ∈ adA P b, f z = f (x*y)) :
    (∀ a ∈ alg P, cj (z.val * y.val⁻¹) a = cj x.val a) ∧
    ∀ t, cj (z.val * y.val⁻¹)⁻¹ ((algebraMap K (B F)).mapMatrix (b t)) =
      cj x.val⁻¹ ((algebraMap K (B F)).mapMatrix (b t)) := by
  let e := algebraMap K (B F)
  have ht : cj (z.val * y.val⁻¹) ∘ (e.mapMatrix ∘ b) =
      cj x.val ∘ (e.mapMatrix ∘ b) := by
    funext t
    have eq : cj z.val (e.mapMatrix (b t)) = cj (x.val*y.val) (e.mapMatrix (b t)) :=
      Matrix.ext fun i j => he _ (bothOf P b t i j).1
    simp only [Function.comp_apply]
    rw [cjMul,eq,←cjMul,mul_inv_cancel_right]
  have main (a : M I (B F)) (ha : a ∈ alg P) :
      cj (z.val * y.val⁻¹) a = cj x.val a := by
    obtain ⟨q,rfl⟩ : ∃ q, lin (e.mapMatrix ∘ b) q = a := ⟨_, r.span hH hg e a ha⟩
    rw [cj_lin,cj_lin,ht]
  refine ⟨main,?_⟩
  intro t
  obtain ⟨k,hk,ek⟩ := r.images t
  have hm := (hg _).mpr (ICv.go e ((hH _).mp hk))
  have ha : cj x.val⁻¹ (e.mapMatrix (b t)) ∈ alg P := by
    rw [←ek]
    exact gmem ⟨x.val * ICv.mp e k * x.val⁻¹,
      P.mul_mem (P.mul_mem x.property hm) (P.inv_mem x.property)⟩
  apply cjInj (z.val * y.val⁻¹)
  rw [main _ ha,←cjMul,←cjMul,inv_mul_cancel,inv_mul_cancel]
end Back

section Restoring
variable {K F I : Type} [Field K] [Field F] [Fintype I] [DecidableEq I]
    {v : Place F} {V : ValuationSubring (B F)}

lemma restorePow {p m : ℕ} [Fact p.Prime] [CharP F p] [IsAlgClosed K] [Algebra K (B F)]
    (hk : finiteOver K p) {P : Subgroup (U I (B F))} {H : Subgroup (U I K)}
    (z y : P) (hy : y ∈ constY P H) (hz : ∀ i, Unram K v V (xyz P i z ^ p^m)) :
    ∀ i j, Unram K v V ((z.val*y.val⁻¹).val i j ^ p^m) ∧
      Unram K v V ((z.val*y.val⁻¹).inv i j ^ p^m) := by
  let φ := (coeV V).comp (iterateFrobenius (B F) p m)
  have prod (x a : M I (B F)) (hx : ∀ i j, Unram K v V (x i j ^ p^m))
      (ha : ∀ i j, Unram K v V (a i j ^ p^m)) (i j : I) :
      Unram K v V ((x * a) i j ^ p^m) := by
    intro u hu
    have rx : rm u.range (φ.mapMatrix x) := fun s t => hx s t u hu
    have ra : rm u.range (φ.mapMatrix a) := fun s t => ha s t u hu
    have r := rx.mul ra
    rw [←map_mul] at r
    exact r i j
  obtain ⟨k,_,ek⟩ := hy
  have cy (b : Bool) (i j : I) : Unram K v V (ICv.coord y.val (b,i,j) ^ p^m) := by
    rw [←ek]
    rw [show ICv.coord (ICv.mp (algebraMap K (B F)) k) (b,i,j) =
      algebraMap K (B F) (ICv.coord k (b,i,j)) by cases b <;> rfl]
    rw [←map_pow]
    exact cUn hk _ _
  intro i j
  exact ⟨prod z.val.val y.val.inv (fun s t => hz (true,s,t)) (cy false) i j,
    prod y.val.val z.val.inv (cy true) (fun s t => hz (false,s,t)) i j⟩
end Restoring

lemma replaceAd {F K I T : Type} [Field F] [Field K] [Fintype I] [DecidableEq I] [Fintype T]
      {v : Place F} {V : ValuationSubring (B F)}
      {H : Subgroup (U I K)} {H' : Subgroup (U I (B F))}
      {S : Set (MvPolynomial (ICv.Z I) ℤ)} {b₀ l₀ : T → M I K}
      {p : ℕ} [Fact p.Prime] [CharP F p] [CharP K p] [IsAlgClosed K] [(vanI (pts H')).IsPrime]
      (hk : finiteOver K p) (ι : K →+* B F) (hH : ∀ x, x ∈ H ↔ ICv.good S x)
      (hg : ∀ x, x ∈ H' ↔ ICv.good S x) (r : Rec H b₀ l₀) (w : U I (B F)) (hw : w ∈ H')
      (ht : ∀ t, (UnM K v V (cj w (ι.mapMatrix (b₀ t))) ∧ UnM K v V (cj w⁻¹ (ι.mapMatrix (b₀ t)))) ∧ ∀ i j, cj w (ι.mapMatrix (b₀ t)) i j ∈ V ∧ cj w⁻¹ (ι.mapMatrix (b₀ t)) i j ∈ V) :
      ∃ (m : ℕ) (z : U I (B F)), (∀ x ∈ alg H', cj z x = cj w x) ∧ z ∈ H' ∧
      (∀ i j, Unram K v V (z.val i j ^ p^m) ∧ Unram K v V (z.inv i j ^ p^m)) ∧
      (∀ t, UnM K v V (cj z (ι.mapMatrix (b₀ t))) ∧ UnM K v V (cj z⁻¹ (ι.mapMatrix (b₀ t)))) := by
  let := ι.toAlgebra
  let x : H' := ⟨w,hw⟩
  let A := adA H' b₀
  let D := coordA H' K
  let C := unRing K v V
  have hk' (a : K) : algebraMap K (B F) a ∈ C := ⟨cMem hk ι V a,cUn hk ι a⟩
  have hx : ∀ a ∈ A, a x ∈ C := by
    apply adAt C hk'
    exact fun t i j => ⟨⟨((ht t).2 i j).1,(ht t).1.1 i j⟩,⟨((ht t).2 i j).2,(ht t).1.2 i j⟩⟩
  have hi : ∀ a ∈ A, a x⁻¹ ∈ C := by
    apply adAt C hk'
    intro t i j
    change cj w⁻¹ (ι.mapMatrix (b₀ t)) i j ∈ C ∧ cj w⁻¹⁻¹ (ι.mapMatrix (b₀ t)) i j ∈ C
    rw [inv_inv]
    exact ⟨⟨((ht t).2 i j).2,(ht t).1.2 i j⟩,⟨((ht t).2 i j).1,(ht t).1.1 i j⟩⟩
  have dx : ∀ y ∈ constY H' H, ∀ a ∈ A, a (x*y) ∈ C :=
    fun y hy a ha => hx _ (rightAd r hH hg y hy _ ha)
  have di : ∀ y ∈ constY H' H, Bounded A V (x⁻¹*y) :=
    fun y hy a ha => (hi _ (rightAd r hH hg y hy _ ha)).1
  have dom : IsDomain D := coordDomain H' hH hg
  have ft : Algebra.FiniteType K D :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range (xyz H'))
  let d : Z I → D := fun i => ⟨xyz H' i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have dens : DenseC A (constY H' H) :=
    fun f hf => denseCoord H' hH hg _ (adLe H' b₀ hf)
  have vals : ValC A (constY H' H) :=
    fun f hf => valCoord H' H _ (adLe H' b₀ hf)
  obtain ⟨y,hy,ψ,m,hψ,he⟩ := shiftLift p (adLe H' b₀) d dens vals
    (fun c => (hk' c).1) dx di (leftAd r hH hg x)
  have hc (a : K) : ψ (algebraMap K D a) = algebraMap K (B F) a :=
    hψ _ (A.algebraMap_mem a)
  obtain ⟨z,hz⟩ := coordPoint hg ψ hc
  have eq (f : H' → B F) (hf : f ∈ A) : f z = f (x*y) :=
    (hz ⟨f,adLe H' b₀ hf⟩).symm.trans (hψ _ hf)
  obtain ⟨same,rev⟩ := backSame hH hg r x z y eq
  refine ⟨m,z.val*y.val⁻¹,same,H'.mul_mem z.property (H'.inv_mem y.property),
    restorePow hk z y hy ?_,?_⟩
  · intro i
    have h := (he i).2
    rw [hz] at h
    exact h
  intro t
  have mem : ι.mapMatrix (b₀ t) ∈ alg H' := by
    obtain ⟨a,ha,ea⟩ := r.images t
    rw [←ea]
    exact gmem ⟨ICv.mp ι a,(hg _).mpr (ICv.go ι ((hH _).mp ha))⟩
  have erev : cj (z.val*y.val⁻¹)⁻¹ (ι.mapMatrix (b₀ t)) = cj w⁻¹ (ι.mapMatrix (b₀ t)) := rev t
  rw [same _ mem,erev]
  exact (ht t).1

section BasisPrep
variable {F K I J : Type} [Field F] [Field K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {v : Place F} {V : ValuationSubring (B F)}
    {L : IntermediateField F (B F)} {c : J → M I (B F)}

lemma column_mem (hm : ∀ u : J → E V,
    (∀ i j, lin ((coeV V).mapMatrix ∘ c) u i j ∈ O V) ↔ ∀ i, u i ∈ O V) :
    ∀ t i j, c t i j ∈ V := by
  classical
  intro t i j
  apply (memO V _).mp
  have h := (hm (Pi.single t 1)).mpr (by
    intro x
    rw [Pi.single_apply]
    split <;> simp) i j
  have e : lin ((coeV V).mapMatrix ∘ c) (Pi.single t 1) = (coeV V).mapMatrix (c t) := by
    simp [lin,Pi.single_apply,ite_smul]
  rw [e] at h
  exact h

/- This is the chart construction of ITw.makeChart in
Conjectures.LanglandsBridges.V4IntegralInnerTwistTrivialization with the Frobenius
lift chosen before the power of p. That order allows a representative depending on g. -/
lemma chartFamily [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p]
    (hk : finiteOver K p) (ι : K →+* B F)
    [Finite (IsLocalRing.ResidueField v.val)] (h : V.comap (algebraMap F (B F)) = v.val) :
    ∃ (n : ℕ) (g : G F), 1 < p ^ n ∧ ∀ (m : ℕ) (he : p^m ≠ 0),
      ∃ u : PS K →+* E V, Chart v V ι he (fr K p n) g u := by
  obtain ⟨n,g,hq,q,hg,hc⟩ := localFrob p hk ι h
  refine ⟨n,g,q,?_⟩
  intro m he
  have hp := (Fact.out : p.Prime).ne_zero
  have : CharP (E V) p := CharP.of_ringHom_of_ne_zero (emb V) p hp
  have : ExpChar (O V) p := (O V).subtype.expChar (fun x y e => Subtype.ext e) p

  have : IsDiscreteValuationRing v.val := v.property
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
  refine ⟨u,psInj u (hx ▸ h0),hu,hi,hs,
    commutePower hu (by rw [hx];exact htb) hi hx _ _ hc ga hg,?_⟩
  rintro _ ⟨z,rfl⟩ hz
  change PowerSeries.map (fr K p n) (PowerSeries.expand _ he z) = PowerSeries.expand _ he z at hz
  rw [PowerSeries.map_expand] at hz
  exact hs' z (hs.inj (congrArg u hz))
end BasisPrep

end
end AdjL
open AdjL ITw EnvB TMA ResearchSupport.Defs.Ramanujan
set_option maxHeartbeats 5000000 in
theorem Conjectures.LanglandsBridges.V4IntegralAdjointBasisComparison : (by
  classical
  exact
    ∀ (p n m : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := Bool × I × I
    let coord := fun {R : Type} (a b : M R) (i : Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    ∀ (S : Set (MvPolynomial Z ℤ)) (G : Subgroup (M B)ˣ)
      (σ : Γ →* Equiv.Perm I) (d : Γ → G) (L : IntermediateField F B)
      (b c : Fin m → M B) (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let base := closure (Set.range fun x : F => inc (algebraMap F B x))
    let eqs := fun {R : Type} [Field R] (g : (M R)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f = 0
    let van := fun f : MvPolynomial Z B =>
      ∀ g ∈ G, MvPolynomial.eval (coord g.val g.inv) f = 0
    let A := Submodule.span B (Set.range fun x : G => x.val.val)
    let tw := fun (a : G) (g : Γ) (x : M B) =>
      a.val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let atV := fun (z : Fin m → M B) (i : Fin m) =>
      Matrix.of fun j k => inc (z i j k)
    let comb := fun (z : Fin m → M B) (u : Fin m → E) =>
      ∑ i, u i • atV z i
    let side := fun (e : Γ → G) (z : Fin m → M B) =>
      LinearIndependent B z ∧ Submodule.span B (Set.range z) = A ∧
      (∀ i, (∀ g, tw (e g) g (z i) = z i) ∧ ∀ j k, z i j k ∈ L) ∧
      (∀ u : (Fin m → E), (∀ j k, comb z u j k ∈ O) ↔ ∀ i, u i ∈ O)
    let cols := fun (a : (M E)ˣ) (Q : (Matrix (Fin m) (Fin m) E)ˣ) =>
      ∀ i, a.inv * atV b i * a.val = comb c (fun j => Q.val j i)
    0 < n → 0 < m → (∀ g, g ∈ G ↔ eqs g) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    FiniteDimensional F L → IsGalois F L →
    (∀ g : Γ, (∀ y ∈ L, g y = y) → σ g = 1) →
    V.comap (algebraMap F B) = v.val →
    (∀ g ∈ V.inertiaSubgroup F, ∀ y ∈ L, g.val y = y) →
    side (fun _ => 1) b → side d c →
    ∃ a : (M E)ˣ, eqs a ∧ (∀ i j, a.val i j ∈ O ∧ a.inv i j ∈ O) ∧
      (∃! Q, cols a Q) ∧
      ∀ Q, cols a Q → ∀ i j,
        Q.val i j ∈ base ∧ Q.inv i j ∈ base ∧ Q.val i j ∈ O ∧ Q.inv i j ∈ O) := by
  classical
  intro p n m hp F _ _ _ I M Z coord B Γ S G σ d L b c v V E O inc base eqs van A tw atV comb
    side cols hn _ hg hvan hs hL hgL _ hv hi hb hc
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  change Place F at v
  have : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  have : (vanI (pts G)).IsPrime := primeI hvan
  let ρ : (Γ → G) → Γ → U I B := fun e g => (e g).val
  have getFrameOf (e : Γ → G) (x : Fin m → M B) (h : side e x) : Frame G (ρ e) σ x := by
    refine ⟨h.1,h.2.1,fun i => ⟨?_,?_⟩⟩
    · intro j k
      exact mem_separableClosure_iff.mp (le_separableClosure F B L ((h.2.2.1 i).2 j k))
    intro g
    rw [TMA.twist_eq,←map_inv]
    exact (h.2.2.1 i).1 g
  have fb : Frame G (splitD F I) σ b := getFrameOf _ b hb
  have fc := getFrameOf d c hc
  have jb : ∀ x : Fin m → E,
      (∀ i j, lin ((coeV V).mapMatrix ∘ b) x i j ∈ O) ↔ ∀ i, x i ∈ O := hb.2.2.2
  have jc : ∀ x : Fin m → E,
      (∀ i j, lin ((coeV V).mapMatrix ∘ c) x i j ∈ O) ↔ ∀ i, x i ∈ O := hc.2.2.2
  have cm (t i j) : c t i j ∈ V ∧ c t i j ∈ L :=
    ⟨column_mem jc t i j,(hc.2.2.1 t).2 i j⟩
  obtain ⟨l,hl,lm⟩ := dual_int fc.ind (L:=L) (fun t i j => (cm t i j).2) jc
  let K := TMA.B (ZMod p)
  let : Algebra (ZMod p) B := ZMod.algebra _ _
  let ι' : K →ₐ[ZMod p] B := IsAlgClosed.lift
  let ι := ι'.toRingHom
  let H := G.comap (ICv.mp ι)
  have hg' : ∀ x, x ∈ G ↔ ICv.good S x := hg
  have hH : ∀ x, x ∈ H ↔ ICv.good S x := pull ι G hg' ι.injective
  have hk : finiteOver K p := finiteOverB p
  obtain ⟨T,ft,b₀,l₀,r⟩ := makeRec H
  have un (x) (hx : x ∈ L) (hxv : x ∈ V) : Unram K v V x :=
    TwistJ.inertUnram p (v:=v) hv hi hx hxv
  have hB (t) : UnM K v V (b t) :=
    fun i j => un _ ((hb.2.2.1 t).2 i j) (column_mem jb t i j)
  have hC (t) : UnM K v V (c t) :=
    fun i j => un _ (cm t i j).2 (cm t i j).1
  have hD (t) : UnM K v V (l t) :=
    fun i j => un _ (lm t i j).2 (lm t i j).1
  obtain ⟨a,g,ha,charts⟩ := chartFamily p hk ι (v:=v) hv
  obtain ⟨_,chart₀⟩ := charts 0 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hdg : ρ d g ∈ G := (d g).property
  have ht := chart₀.adUn hk hH hg' r fc hdg cm hl lm un
  obtain ⟨a',z,hz,hz',hd,ht'⟩ := replaceAd hk ι hH hg' r (ρ d g) hdg ht
  obtain ⟨u,chart⟩ := charts a' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact finish chart ha hH hg' hs r fb fc hl jb jc hB hC hD z hz hz' hd ht'

