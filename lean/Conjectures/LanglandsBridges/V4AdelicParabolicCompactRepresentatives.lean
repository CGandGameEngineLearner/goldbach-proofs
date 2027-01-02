import Mathlib
import Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness
import Conjectures.LanglandsBridges.V4UnramifiedCartanIwasawa.Geometry
import Conjectures.LanglandsBridges.V4IntegralInnerTwistTrivialization
import Conjectures.LanglandsBridges.V4UnramifiedIntegralModelDescent
import Conjectures.LanglandsBridges.V4UnramifiedCartanIwasawa
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.SolePole
import Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages

/-!
Compact representatives for local and adelic parabolic quotients.

The proof uses the registered V4UnramifiedCartanIwasawa construction up to its
fixed Iwasawa step, for any invariant weight. At the exceptional places we
use a finite family of tests for principal minors, a finite extension with
compact unit ball, and the Zariski density theorem from
V4UnramifiedIntegralModelDescent. The downward Gauss multiplier is unique.
Right translates of its domain give compact sets in the descended group.
Only finitely many strict weight orders occur. Finally take a compact product
and extract a finite cover by right level cosets.

The imported Cartan, descent, integral and adelic modules supply the indicated
lemmas. The local setup and reduction to the frozen data follow those modules.
-/

section
namespace UPar
open Filter

theorem closedBoxCompact {P : Type} (Y : P → Type) [∀ v, TopologicalSpace (Y v)]
    (K C : ∀ v, Set (Y v)) (good : Set P) (hg : goodᶜ.Finite)
    (hc : ∀ v, IsCompact (C v)) (he : ∀ v ∈ good, C v = K v) :
    IsCompact {x : RestrictedProduct Y K cofinite | ∀ v, x v ∈ C v} := by
  let _ : ∀ v, CompactSpace ↥(C v) := fun v => isCompact_iff_compactSpace.mp (hc v)
  have h : cofinite ≤ principal good := le_principal_iff.mpr (mem_cofinite.mpr hg)
  let f : (∀ v, ↥(C v)) → RestrictedProduct Y K (principal good) :=
    fun x => ⟨fun v => (x v).val, eventually_principal.mpr fun v hv => by
      rw [← he v hv]
      exact (x v).property⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    intro v
    exact continuous_subtype_val.comp (continuous_apply v)
  have e : {x : RestrictedProduct Y K cofinite | ∀ v, x v ∈ C v} =
      Set.range (RestrictedProduct.inclusion Y K h ∘ f) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun v => ⟨x v, hx v⟩, rfl⟩
    · rintro ⟨y,rfl⟩ v
      exact (y v).property
  rw [e]
  exact isCompact_range ((RestrictedProduct.continuous_inclusion h).comp hf)

theorem finiteRightReps {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    (S : Set Y) (hc : IsCompact S) (L : Subgroup Y) (ho : IsOpen (L : Set Y)) :
    ∃ R : Finset Y, (∀ y ∈ R, y ∈ S) ∧ ∀ x ∈ S, ∃ y ∈ R, ∃ a ∈ L, x = y*a := by
  classical
  let U := fun y : ↥S => {x : Y | y.val⁻¹ * x ∈ L}
  have hu : ∀ y, IsOpen (U y) := fun y =>
    ho.preimage (continuous_const.mul continuous_id)
  have hs : S ⊆ ⋃ y, U y := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change x⁻¹ * x ∈ L
    rw [inv_mul_cancel]
    exact L.one_mem
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U hu hs
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.property
  · intro x hx
    obtain ⟨z,hz,h⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ⟨z.val, Finset.mem_image.mpr ⟨z,hz,rfl⟩, z.val⁻¹ * x, h,
      (mul_inv_cancel_left z.val x).symm⟩

theorem boxToReps {P X : Type} (Y : P → Type) [∀ v, Group (Y v)]
    [∀ v, TopologicalSpace (Y v)] [∀ v, IsTopologicalGroup (Y v)]
    (K : ∀ v, Subgroup (Y v)) (C : ∀ v, Set (Y v)) (good : Set P)
    (fix : X → Prop) (par : X → ∀ v, Y v → Prop)
    (ho : ∀ v, IsOpen (K v : Set (Y v))) (hg : goodᶜ.Finite)
    (hc : ∀ v, IsCompact (C v)) (he : ∀ v ∈ good, C v = (K v : Set (Y v)))
    (hl : ∀ c, fix c → ∀ v, ∀ x : Y v, ∃ b : Y v, par c v b ∧ ∃ y ∈ C v, x = b*y) :
    let A := RestrictedProduct Y (fun v => (K v : Set (Y v))) cofinite
    IsCompact {x : A | ∀ v, x v ∈ C v} ∧
    ∀ L : Subgroup A, IsOpen (L : Set A) →
      ∃ R : Finset A, (∀ y ∈ R, ∀ v, y v ∈ C v) ∧
        ∀ c, fix c → ∀ x : A, ∃ b : A, (∀ v, par c v (b v)) ∧
          ∃ y ∈ R, ∃ a ∈ L, x = b*y*a := by
  classical
  intro A
  have cp := closedBoxCompact Y (fun v => (K v : Set (Y v))) C good hg hc he
  refine ⟨cp, ?_⟩
  intro L hL
  let _ : Fact (∀ v, IsOpen (K v : Set (Y v))) := ⟨ho⟩
  let _ : IsTopologicalGroup A := RestrictedProduct.isTopologicalGroup Y (B := K)
  obtain ⟨R,hR,hcover⟩ := finiteRightReps _ cp L hL
  refine ⟨R,hR,?_⟩
  intro c hfix x
  have hp (v : P) : ∃ z ∈ C v, par c v (x v * z⁻¹) := by
    obtain ⟨b,hb,z,hz,ex⟩ := hl c hfix v (x v)
    exact ⟨z,hz, (mul_inv_eq_iff_eq_mul.mpr ex).symm ▸ hb⟩
  choose z hz hzpar using hp
  have hz' : ∀ᶠ v in cofinite, z v ∈ (K v : Set (Y v)) := by
    exact (show ∀ᶠ v in cofinite, v ∈ good from mem_cofinite.mpr hg).mono
      (fun v hv => by rw [← he v hv]; exact hz v)
  let w : A := ⟨z,hz'⟩
  obtain ⟨y,hy,a,ha,hw⟩ := hcover w hz
  refine ⟨x*w⁻¹, hzpar, y,hy,a,ha,?_⟩
  rw [mul_assoc (x*w⁻¹), ← hw, inv_mul_cancel_right]

end UPar
end

section
namespace UPar
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan
noncomputable section
variable {F E L : Type} [Field F] [Field E] [Field L] {n : ℕ} {w : Fin n → ℤ}

/-- The row multiplier for a point in the open cell is uniquely determined. -/
theorem reduce_unique {x q : M E n} (hc : OpenCell w x) (hx : IsUnit x)
    (hq : High w 0 q) (hu : Lower w (q*x)) : q = reduce w x := by
  have hl := reduce_lower hc
  have hq' : IsUnit (reduce w x) := by
    rw [factor_eq hx (show reduce w x * x = _ from rfl)]
    exact hl.unit.mul (Matrix.isUnit_nonsing_inv_iff.mpr hx)
  apply hx.mul_right_cancel
  apply hu.unique hl
  rw [Matrix.mul_inv_rev, ←Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hx)]
  exact hq.mul ((reduce_high w x).inv hq')

theorem cell_map (e : L →+* E) (x : M L n) :
    OpenCell w (e.mapMatrix x) ↔ OpenCell w x := by
  rw [←minor_ne,←minor_ne,RingHom.mapMatrix_apply,←map_minor,map_ne_zero_iff _ e.injective]

theorem reduce_map (e : L →+* E) (x : M L n) (hc : OpenCell w (e.mapMatrix x)) :
    reduce w (e.mapMatrix x) = e.mapMatrix (reduce w x) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, reduce, Matrix.of_apply, Matrix.map_apply]
  by_cases h : w j ≤ w i
  · simp only [dite_eq_left h]
    have he := (TMA.minv e (principal w i x) (hc i).ne_zero).2
    exact congrArg (fun z : Matrix (Cut w i) (Cut w i) E => z ⟨i,le_rfl⟩ ⟨j,h⟩) he
  · simp [h]

variable {σ : TMA.G F → Equiv.Perm (Fin n)}

theorem reduce_fix (hw : ∀ g i, w (σ g i) = w i)
    {x : M (TMA.B F) n} (hx : TMA.fixM (fun _ => 1) σ x)
    (hc : OpenCell w x) (hu : IsUnit x) :
    TMA.fixM (fun _ => 1) σ (reduce w x) := by
  constructor
  · let K := separableClosure F (TMA.B F)
    let y : M K n := Matrix.of fun i j => ⟨x i j,mem_separableClosure_iff.mpr (hx.1 i j)⟩
    let e := algebraMap K (TMA.B F)
    have he : reduce w x = e.mapMatrix (reduce w y) := reduce_map e y hc
    rw [he]
    exact fun i j => mem_separableClosure_iff.mp (reduce w y i j).property
  intro g
  have ht (y : M (TMA.B F) n) (i j : Fin n) :
      TMA.twist g (σ g) 1 y (σ g i) (σ g j) = g (y i j) := by
    simp [TMA.twist_eq]
  apply reduce_unique hc hu
  · intro i j h
    obtain ⟨i,rfl⟩ := (σ g).surjective i
    obtain ⟨j,rfl⟩ := (σ g).surjective j
    rw [hw,hw] at h
    rw [ht, reduce_high w x i j h, map_zero]
  · have he : TMA.twist g (σ g) 1 (reduce w x) * x = TMA.twist g (σ g) 1 (reduce w x * x) := by
      rw [map_mul,hx.2 g]
    rw [he]
    intro i j h
    obtain ⟨i,rfl⟩ := (σ g).surjective i
    obtain ⟨j,rfl⟩ := (σ g).surjective j
    rw [hw,hw] at h
    rw [ht, reduce_lower hc i j h]
    simp [Matrix.one_apply]

variable [TopologicalSpace E]

omit [Field E] in
theorem principal_cont (w : Fin n → ℤ) (i : Fin n) :
    Continuous (principal (R := E) w i) :=
  continuous_id.matrix_submatrix _ _

variable [IsTopologicalDivisionRing E]

theorem minor_cont (w : Fin n → ℤ) : Continuous (minor (R := E) w) :=
  continuous_finsetProd _ (fun i _ => (principal_cont w i).matrix_det)

theorem reduce_cont {x : M E n} (hc : OpenCell w x) : ContinuousAt (reduce w) x := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  by_cases h : w j ≤ w i
  · simp only [reduce, Matrix.of_apply, dite_eq_left h]
    have hi : ContinuousAt Inv.inv (principal w i x) := continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse : E → E) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (hc i).ne_zero)
    have he : Continuous (fun z : Matrix (Cut w i) (Cut w i) E => z ⟨i,le_rfl⟩ ⟨j,h⟩) :=
      continuous_id.matrix_elem _ _
    exact he.continuousAt.comp (hi.comp (principal_cont w i).continuousAt)
  · simp only [reduce, Matrix.of_apply, dite_eq_right h]
    exact continuousAt_const

variable [T2Space E]

theorem reduce_loc (e : TMA.B F →+* E) (hw : ∀ g i, w (σ g i) = w i)
    {x : M E n} (hx : x ∈ closure (TMA.source (fun _ => 1) σ e))
    (hc : OpenCell w x) (hu : IsUnit x) :
    reduce w x ∈ closure (TMA.source (fun _ => 1) σ e) := by
  have ho : IsOpen {z : M E n | minor w z ≠ 0 ∧ z.det ≠ 0} :=
    (isOpen_ne_fun (minor_cont w) continuous_const).inter
      (isOpen_ne_fun continuous_id.matrix_det continuous_const)
  have hz : x ∈ {z : M E n | minor w z ≠ 0 ∧ z.det ≠ 0} :=
    ⟨minor_ne.mpr hc, ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero⟩
  refine (reduce_cont hc).continuousWithinAt.mem_closure (ho.inter_closure ⟨hz,hx⟩) ?_
  rintro _ ⟨⟨h1,h2⟩,y,hy,rfl⟩
  have hc' := minor_ne.mp h1
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (TMA.minv e y h2).1)
  exact ⟨_,reduce_fix hw hy ((cell_map e y).mp hc') hu',reduce_map e y hc'⟩

theorem gauss [Algebra (TMA.B F) E]
    {S : Set (MvPolynomial (Bi n) ℤ)}
    {G : Subgroup (M (TMA.B F) n)ˣ} {H : Subgroup (M E n)ˣ}
    (e : TMA.B F →+* E)
    (hG : ∀ x, x ∈ G ↔ ICv.good S x)
    (hw : co (mats G) w) (hσ : ∀ g i, w (σ g i) = w i)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ closure (TMA.source (fun _ => 1) σ e))
    (x : H) (hc : OpenCell w x.val.val) :
    ∃ q : H, High w 0 q.val.val ∧ q.val.val = reduce w x.val.val ∧ Lower w (q*x).val.val := by
  obtain ⟨hx,hxl⟩ := (hH x.val).mp x.property
  obtain ⟨q,u,hq,hu,he,hq',_,hqG,_⟩ :=
    big_cell (group G) hw x.val.val (point_of_good hG _ hx) x.val.isUnit hc
  rw [←he] at hu
  have eq := reduce_unique hc x.val.isUnit hq hu
  have hqH : hq'.unit ∈ H := (hH _).mpr
    ⟨good_of_point hG _ hqG,show q ∈ _ from eq.symm ▸ reduce_loc e hσ hxl hc x.val.isUnit⟩
  exact ⟨⟨_,hqH⟩,hq,eq,hu⟩

end
end UPar
end

section
namespace UPar
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan
noncomputable section
variable {K E : Type} [Field K] [Field E] {n : ℕ} {w : Fin n → ℤ}

/- The range of a polynomial at points of the ground field spans a finite
dimensional space, even when the coefficients belong to a general algebra.
This is the commutative-ring variant of SatakeData.Cartan.finite_range_span. -/
open MvPolynomial in
private lemma poly_span {R ι J : Type} [CommRing R] [Algebra K R]
    (p : MvPolynomial ι R) (f : J → ι → K) (S : Set J) :
    (Submodule.span K ((fun t => eval ((algebraMap K R) ∘ f t) p) '' S)).FG := by
  let b := Module.Free.chooseBasis K R
  obtain ⟨s,g,hg⟩ := WN.expansion b p
  have : FiniteDimensional K (Submodule.span K (b '' (s : Set _))) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (s.finite_toSet.image _))
  refine Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span K (b '' (s : Set _))) (Submodule.span_le.mpr ?_))
  rintro _ ⟨t,_,rfl⟩
  dsimp only
  rw [hg s le_rfl]
  refine Submodule.sum_mem _ fun i hi => ?_
  have he : b i * aeval ((algebraMap K R) ∘ f t) (g i) = eval (f t) (g i) • b i := by
    rw [Algebra.smul_def,mul_comm,eval₂_comp,aeval_def]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

variable [Algebra K E]

def testMinor (w : Fin n → ℤ) (z : M K n) (x : M E n) : E :=
  minor w (x * z.map (algebraMap K E))

/- We expand with coefficients in the algebra of functions of x.  The resulting
finite list of test translations works for every x simultaneously. -/
open MvPolynomial in
theorem test_fg (w : Fin n → ℤ) (Y : Set (M K n)) :
    (Submodule.span K (testMinor (E := E) w '' Y)).FG := by
  let R := M E n → E
  let Z : M R n := Matrix.of fun i j x => x i j
  let T : M (MvPolynomial (WG.IX n) R) n := Matrix.of fun i j => X (i,j)
  let p := minor w (Z.map C * T)
  have he : testMinor (K := K) (E := E) w =
      fun t => eval ((algebraMap K R) ∘ WG.coords t) p := by
    funext t x
    let u : MvPolynomial (WG.IX n) R →+* R := eval ((algebraMap K R) ∘ WG.coords t)
    let v : R →+* E := Pi.evalRingHom (fun _ => E) x
    have hZ : (Z.map (C : R →+* MvPolynomial (WG.IX n) R)).map u = Z := by
      ext i j; simp [u]
    have hT : T.map u = t.map (algebraMap K R) := by
      ext i j; simp [u,T,WG.coords]
    change minor w (x * t.map (algebraMap K E)) = v (u (minor w (Z.map C * T)))
    rw [map_minor, Matrix.map_mul, hZ, hT, map_minor, Matrix.map_mul]
    rfl
  rw [he]
  exact poly_span p WG.coords Y

theorem peakSet {Y : Set (M K n)} (hY : GroupData Y) (O : ValuationSubring E)
    (hk : ∀ c : K, algebraMap K E c ∈ O) (w : Fin n → ℤ) :
    ∃ s : Set (M K n), s.Finite ∧ ∀ x : M E n, WG.point Y x → IsUnit x →
      ∃ z ∈ s, z ∈ Y ∧ OpenCell w (x*z.map (algebraMap K E)) ∧
        ∀ t ∈ Y, ∃ c : O, c.val * testMinor w z x = testMinor w t x := by
  classical
  let f := testMinor (E := E) (K := K) w
  obtain ⟨s,hs,hsp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (test_fg (E := E) w Y)
  obtain ⟨Z,hZY,hZ,hZe⟩ := s.finite_toSet.exists_subset_finite_image_eq hs
  refine ⟨Z,hZ,?_⟩
  intro x hx hu
  obtain ⟨t,ht,hc⟩ := move_open hY w x hx hu
  have hn : f t x ≠ 0 := minor_ne.mpr hc
  have hm (t : M K n) (ht : t ∈ Y) : f t ∈ Submodule.span K (s : Set _) :=
    hsp ▸ Submodule.subset_span (show f t ∈ f '' Y from ⟨t,ht,rfl⟩)
  have hne : s.Nonempty := by
    by_contra h
    have he := hm t ht
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.coe_empty,Submodule.span_empty,
      Submodule.mem_bot] at he
    exact hn (congrFun he x)
  obtain ⟨g,hg,hmax⟩ := Finset.exists_max_image s (fun u => O.valuation (u x)) hne
  have hd (l : M K n) (hl : l ∈ Y) : ∃ c : O, c.val * g x = f l x := by
    have h : f l ∈ Submodule.span K (s : Set _) := hm l hl
    generalize f l = b at *
    induction h using Submodule.span_induction with
    | mem u hu => exact (O.valuation_le_iff (u x) (g x)).mp (hmax u hu)
    | zero => exact ⟨0,zero_mul _⟩
    | add u v _ _ hu hv =>
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      exact ⟨a+b,by rw [Pi.add_apply,←ha,←hb]; exact add_mul _ _ _⟩
    | smul c u _ hu =>
      obtain ⟨a,ha⟩ := hu
      refine ⟨(⟨algebraMap K E c,hk c⟩ : O)*a,?_⟩
      rw [Pi.smul_apply,Algebra.smul_def,←ha]
      exact mul_assoc _ _ _
  have gn : g x ≠ 0 := by
    obtain ⟨c,hc⟩ := hd t ht
    intro he
    exact hn (hc.symm.trans (by rw [he,mul_zero]))
  have hg' : g ∈ f '' Z := hZe.symm ▸ (show g ∈ (s : Set _) from hg)
  obtain ⟨z,hz,rfl⟩ := hg'
  exact ⟨z,hz,hZY hz,minor_ne.mp gn,hd⟩

variable {S : Set (MvPolynomial (Bi n) ℤ)} {Y : Subgroup (M K n)ˣ}
    {Q : Subgroup (M E n)ˣ}

omit [Algebra K E] in
lemma over_lower {A : Subfield E} {p u x : (M E n)ˣ}
    (hx : Over A x) (hc : OpenCell w x.val)
    (hp : High w 0 p.val) (hu : Lower w u.val) (he : x = p*u) :
    Over A u := by
  have eq : p⁻¹*x = u := by rw [he,inv_mul_cancel_left]
  have hq : High w 0 (p⁻¹).val := by
    rw [Matrix.coe_units_inv]
    exact hp.inv p.isUnit
  have hq' := reduce_unique hc x.isUnit hq (by
    rw [←Units.val_mul,eq]; exact hu)
  have hqA : Over A p⁻¹ := by
    obtain ⟨y,hy⟩ := hx.lift
    have ey : x.val = A.subtype.mapMatrix y.val := congrArg Units.val hy.symm
    rw [ey] at hq' hc
    rw [reduce_map A.subtype y.val hc] at hq'
    intro i j
    rw [hq']
    exact (reduce w y.val i j).property
  rw [←eq]
  exact hqA.mul hx

theorem finite_upper [IsAlgClosed K] (hy : ∀ x, x ∈ Y ↔ ICv.good S x)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hco : co (mats Y) w) (hbr : Bruhat (mats Y) w)
    (O : ValuationSubring E) (hk : ∀ c : K, algebraMap K E c ∈ O) :
    ∃ s : Set K, s.Finite ∧ ∀ A : Subfield E, (∀ z ∈ s, algebraMap K E z ∈ A) →
      ∀ x : (M E n)ˣ, x ∈ Q → Over A x →
        ∃ p ∈ Q, ∃ k ∈ geoK Q A O, High w 0 p.val ∧ x = p*k := by
  obtain ⟨s,hs,hp⟩ := peakSet (group Y) O hk w
  let t := ⋃ z ∈ s, Set.range (fun i : Fin n × Fin n => z i.1 i.2)
  refine ⟨t,hs.biUnion (fun _ _ => Set.finite_range _),?_⟩
  intro A hA x hx hxa
  obtain ⟨_,ha',⟨a,ha,rfl⟩,hc,hm⟩ := hp x.val
    (point_of_good hy x ((hq _).mp hx)) x.isUnit
  let j := algebraMap K E
  have ia := constant_mem hy hq hk ha
  have aa : Over A (ICv.mp j a) :=
    fun i l => hA _ (Set.mem_biUnion ha' (Set.mem_range.mpr ⟨(i,l),rfl⟩))
  have hr : RightPeak Y w O (x * ICv.mp j a).val := by
    intro u hu
    obtain ⟨c,he⟩ := hm (a.val*u) (((group Y).group _ (mats_mem ha)).2.2 _ hu)
    unfold testMinor at he
    rw [Matrix.map_mul,←Matrix.mul_assoc] at he
    exact ⟨c,he⟩
  obtain ⟨p,u,hp,hu,hp',hl,he,hi⟩ := peak_gauss hy hco hbr O hk (x * ICv.mp j a)
    ((hq _).mp (Q.mul_mem hx ia.1)) hc hr
  have ua := over_lower (hxa.mul aa) hc hp' hl he
  have aK : ICv.mp j a ∈ geoK Q A O := ⟨ia.1,aa,ia.2⟩
  have uK : u ∈ geoK Q A O := ⟨(hq _).mpr hu,ua,lower_mem hl hi⟩
  refine ⟨p,(hq _).mpr hp,_,(geoK Q A O).mul_mem uK ((geoK Q A O).inv_mem aK),hp',?_⟩
  rw [←mul_assoc,←he,mul_inv_cancel_right]

end
end UPar
end

section
namespace UPar
open LiuWeyl LiuWeyl.WY SatakeData SatakeData.Cartan ResearchSupport.Defs.Ramanujan
open Topology Filter UniformSpace
noncomputable section

/- In a finite extension of a local field inside a valued ambient field,
a compact neighbourhood of zero contains a scalar multiple of the unit ball. -/
lemma finite_ball {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {L E : Type} [NontriviallyNormedField L] [CompleteSpace L] [LocallyCompactSpace L]
    [Field E] [Valued E Γ₀] [Algebra L E] (hc : Continuous (algebraMap L E))
    (A : IntermediateField L E) [FiniteDimensional L A] :
    IsClosed (A : Set E) ∧
    IsCompact ((A : Set E) ∩ ((Valued.v (R := E)).valuationSubring : Set E)) := by
  have := continuousSMul_of_algebraMap L E hc
  let W := A.toSubalgebra.toSubmodule
  have : FiniteDimensional L W := Subalgebra.finiteDimensional_toSubmodule.mpr
    (show FiniteDimensional L A from inferInstance)
  have hA : IsClosed (A : Set E) := W.isClosed_of_finiteDimensional
  refine ⟨hA,?_⟩
  have := LocallyCompactSpace.of_finiteDimensional_of_complete L W
  obtain ⟨C,hC,hC0⟩ := exists_compact_mem_nhds (0 : W)
  obtain ⟨U,hU,hUC⟩ := (mem_nhds_subtype (W : Set E) _ _).mp hC0
  change U ∈ 𝓝 (0 : E) at hU
  obtain ⟨γ,_,hγ⟩ := (Valued.hasBasis_nhds_zero _ _).mem_iff.mp hU
  let D := {x : E | Valued.v.restrict x < γ.val}
  have hD : D ∈ 𝓝 (0 : E) := (Valued.hasBasis_nhds_zero _ _).mem_iff.mpr ⟨γ,trivial,Set.Subset.rfl⟩
  have ht : Tendsto (algebraMap L E) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [map_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨a,ha,hne⟩ := ((ht.eventually (show ∀ᶠ x in 𝓝 (0 : E), x ∈ D from hD)).and
    (eventually_mem_nhdsWithin (s := ({0}ᶜ : Set L)) (a := 0))).exists
  let b := algebraMap L E a
  have hn : b ≠ 0 := (map_ne_zero_iff _ (algebraMap L E).injective).mpr hne
  have hb : Valued.v.restrict b < γ.val := ha
  have hcp := hC.image (show Continuous fun y : W => b⁻¹ * y.val from
    continuous_const.mul continuous_subtype_val)
  refine hcp.of_isClosed_subset (hA.inter (Valued.isClosed_valuationSubring _)) ?_
  intro x hx
  let y : W := ⟨b*x, A.mul_mem (A.algebraMap_mem a) hx.1⟩
  refine ⟨y,hUC (hγ ?_),?_⟩
  · change Valued.v.restrict (b*x) < γ.val
    have hx' : Valued.v.restrict x ≤ 1 := (Valuation.restrict_le_one_iff _).mpr hx.2
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hx') hb
  · exact inv_mul_cancel_left₀ hn x

variable {F : Type} [Field F] {n : ℕ}

open scoped Valued in
theorem finite_box (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (v : Place F) (V : ValuationSubring (TMA.B F))
    (hv : V.comap (algebraMap F (TMA.B F)) = v.val)
    (s : Set (TMA.B F)) (hs : s.Finite) :
    ∃ A : Subfield (TMA.E V), IsClosed (A : Set (TMA.E V)) ∧
      IsCompact ((A : Set (TMA.E V)) ∩ (TMA.O V : Set (TMA.E V))) ∧
      (∀ a : F, TMA.emb V a ∈ A) ∧ ∀ a ∈ s, TMA.coeV V a ∈ A := by
  have : IsDiscreteValuationRing v.val := v.property
  have : v.val.valuation.IsRankOneDiscrete :=
    ValuationSubring.isRankOneDiscrete_valuation _
  have eq : (Valued.v (R := LocalField v)).valueGroup = v.val.valuation.valueGroup := by
    apply le_antisymm
    · intro γ _
      exact v.val.valuation.mem_valueGroup (v.val.valuation_surjective γ.val)
    · intro γ _
      obtain ⟨a,ha⟩ := v.val.valuation_surjective γ.val
      apply (Valued.v (R := LocalField v)).mem_valueGroup
      refine ⟨embedLocal v a,?_⟩
      change Valued.v (↑(WithVal.toVal v.val.valuation a) : LocalField v) = _
      rw [Valued.valuedCompletion_apply]
      exact ha
  have : (Valued.v (R := LocalField v)).IsRankOneDiscrete := by
    constructor
    rw [eq]
    exact Valuation.IsRankOneDiscrete.exists_generator_lt_one _
  let _ : (Valued.v (R := LocalField v)).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) (by norm_num)
  have : LocallyCompactSpace (LocalField v) :=
    (C3.GroupModel.compact_localIntegers (ZMod p) v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.isOpen_valuationSubring _).mem_nhds (zero_mem _))
  let i := Completion.extensionHom (TMA.inc₀ v V) (TMA.uc v V hv).continuous
  have hci : Continuous i := Completion.continuous_extension
  have hi (x : F) : i (embedLocal v x) = TMA.emb V x :=
    Completion.extensionHom_coe (TMA.inc₀ v V) (TMA.uc v V hv).continuous
      (WithVal.toVal v.val.valuation x)
  let _ := i.toAlgebra
  let t := TMA.coeV V '' s
  have : Finite t := (hs.image _).to_subtype
  let A := IntermediateField.adjoin (LocalField v) t
  have : FiniteDimensional (LocalField v) A := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨a,_,rfl⟩
    exact IsIntegral.map_of_comp_eq (embedLocal v) (TMA.coeV V)
      (RingHom.ext hi) (Algebra.IsIntegral.isIntegral (R := F) a)
  obtain ⟨ca,co⟩ := finite_ball hci A
  refine ⟨A.toSubfield,ca,co,?_,?_⟩
  · intro a
    rw [←hi]
    exact A.algebraMap_mem _
  · intro a ha
    exact IntermediateField.subset_adjoin _ t ⟨a,ha,rfl⟩

end
end UPar
end

section
namespace UPar
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] {n r : ℕ}

theorem frame_box (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (v : Place F) (V : ValuationSubring (TMA.B F))
    (hv : V.comap (algebraMap F (TMA.B F)) = v.val)
    (σ : TMA.G F → Equiv.Perm (Fin n)) (s : Set (TMA.B F)) (hs : s.Finite) :
    ∃ A : Subfield (TMA.E V),
      IsCompact ((A : Set (TMA.E V)) ∩ (TMA.O V : Set (TMA.E V))) ∧
      (∀ a ∈ s, TMA.coeV V a ∈ A) ∧
      ∀ x : (M (TMA.E V) n)ˣ, x.val ∈ closure (TMA.source (fun _ => 1) σ (TMA.coeV V)) →
        Over A x := by
  obtain ⟨T,_,b,l,hb⟩ := TMA.frame (fun _ => 1) σ
  let f := fun t : T × Fin n × Fin n => b t.1 t.2.1 t.2.2
  obtain ⟨A,hA,hco,hF,ha⟩ := finite_box p v V hv _ (hs.union (Set.finite_range f))
  refine ⟨A,hco,fun a h => ha a (Or.inl h),?_⟩
  intro x hx i j
  have he : Continuous (fun y : M (TMA.E V) n => y i j) := continuous_id.matrix_elem _ _
  refine closure_minimal ?_ (hA.preimage he) hx
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨ey,hl⟩ := hb y hy
  change TMA.coeV V (y i j) ∈ A
  rw [←ey]
  simp only [TMA.lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul]
  apply A.toSubring.sum_mem
  intro t _
  obtain ⟨a,ea⟩ := hl t
  rw [←ea]
  exact A.mul_mem (hF a) (ha _ (Or.inr ⟨(t,i,j),rfl⟩))

variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalDivisionRing E] [T2Space E]
    {S : Set (MvPolynomial (Bi n) ℤ)} {Q : Subgroup (M E n)ˣ}

theorem compact_geo (A : Subfield E) (O : ValuationSubring E)
    (hQ : ∀ x, x ∈ Q ↔ ICv.good S x)
    (hco : IsCompact ((A : Set E) ∩ (O : Set E))) :
    IsCompact (geoK Q A O : Set (M E n)ˣ) := by
  let T : Set (M E n) := ((A : Set E) ∩ (O : Set E)).matrix
  have ct : IsCompact T := hco.matrix
  have cp : IsCompact (T ×ˢ (MulOpposite.unop ⁻¹' T)) :=
    ct.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr ct)
  have ch := Units.isClosedEmbedding_embedProduct.isCompact_preimage cp
  have he : (geoK Q A O : Set (M E n)ˣ) =
      (Units.embedProduct (M E n) ⁻¹' (T ×ˢ (MulOpposite.unop ⁻¹' T))) ∩
        {x | ICv.good S x} := by
    ext x
    constructor
    · rintro ⟨hx,ax,hix⟩
      refine ⟨⟨?_,?_⟩,(hQ _).mp hx⟩
      · exact fun i j => ⟨ax i j,(hix i j).1⟩
      · exact fun i j => ⟨Over.inv ax i j,(hix i j).2⟩
    · rintro ⟨⟨hx,hi⟩,hg⟩
      exact ⟨(hQ _).mpr hg,fun i j => (hx i j).1,fun i j => ⟨(hx i j).2,(hi i j).2⟩⟩
  rw [he]
  exact ch.inter_right (ICv.cl S)

theorem split_compact (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : Place F) (V : ValuationSubring (TMA.B F))
    (hv : V.comap (algebraMap F (TMA.B F)) = v.val)
    {n r : ℕ} {S : Set (MvPolynomial (Bi n) ℤ)} {G : Subgroup (M (TMA.B F) n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (σ : TMA.G F → Equiv.Perm (Fin n)) (c : Lattice r) :
    ∃ Z : Set (M (TMA.E V) n)ˣ, IsCompact Z ∧ (∀ z ∈ Z, ICv.good S z) ∧
      ∀ x : (M (TMA.E V) n)ˣ, ICv.good S x →
        x.val ∈ closure (TMA.source (fun _ => 1) σ (TMA.coeV V)) →
        ∃ a : (M (TMA.E V) n)ˣ, ∃ z ∈ Z, High (grade w c) 0 a.val ∧ x = a*z := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  let K := TMA.B (ZMod p)
  let : Algebra (ZMod p) (TMA.B F) := ZMod.algebra _ _
  let α' : K →ₐ[ZMod p] TMA.B F := IsAlgClosed.lift
  let α := α'.toRingHom
  let Y := G.comap (ICv.mp α)
  have hY : ∀ x, x ∈ Y ↔ ICv.good S x := fun x =>
    (hG _).trans (reflect_good α α.injective x)
  let : Algebra (TMA.B F) (TMA.E V) := (TMA.coeV V).toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE (TMA.coeV V) S G hG
  let : Algebra K (TMA.E V) := ((TMA.coeV V).comp α).toAlgebra
  have hk (z : K) : algebraMap K (TMA.E V) z ∈ TMA.O V :=
    (TMA.memO V _).mpr (ITw.cMem (ITw.finiteOverB p) α V z)
  obtain ⟨s,hs,hup⟩ := finite_upper hY hQ (co_pull α hG hY hm c)
    (bruhat_pull α hG hY hm c) (TMA.O V) hk
  obtain ⟨A,hco,ha,hx⟩ := frame_box p v V hv σ _ (hs.image α)
  refine ⟨_,compact_geo A (TMA.O V) hQ hco,fun z hz => (hQ _).mp hz.1,?_⟩
  intro x hxg hxl
  obtain ⟨a,_,z,hz,hh,he⟩ := hup A (fun t ht => ha _ ⟨t,ht,rfl⟩) x
    ((hQ _).mpr hxg) (hx x hxl)
  exact ⟨a,z,hz,hh,he⟩

end
end UPar
end

section
namespace UPar
open ResearchSupport.Defs.Ramanujan EnvB ITw
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan

theorem denseTranslateCell {L : Type} [Field L] {n : ℕ}
    (H P : Subgroup (M L n)ˣ) (hd : DescJ.Dense H P)
    (a : Fin n → ℤ) (z : (M L n)ˣ) (hz : z ∈ P) :
    ∃ t : H, OpenCell a (z*t.val).val := by
  classical
  let Z : M (MvPolynomial (Bi n) L) n := z.val.map MvPolynomial.C
  let T : M (MvPolynomial (Bi n) L) n :=
    Matrix.of fun i j => MvPolynomial.X (true,i,j)
  let f := minor a (Z*T)
  have he (x : (M L n)ˣ) :
      MvPolynomial.eval (ICv.coord x) f = minor a (z*x).val := by
    unfold f
    rw [map_minor, Matrix.map_mul]
    have eZ : Z.map (MvPolynomial.eval (ICv.coord x)) = z.val := by
      ext i j
      simp [Z]
    have eT : T.map (MvPolynomial.eval (ICv.coord x)) = x.val := by
      ext i j
      simp [T, ICv.coord]
    rw [eZ,eT]
    rfl
  by_contra hn
  have hv (x) (hx : x ∈ H) : MvPolynomial.eval (ICv.coord x) f = 0 := by
    rw [he]
    by_contra h
    exact hn ⟨⟨x,hx⟩,minor_ne.mp h⟩
  have hu := hd f hv z⁻¹ (P.inv_mem hz)
  rw [he,mul_inv_cancel,Units.val_one,minor_one] at hu
  exact one_ne_zero hu

set_option maxHeartbeats 1000000 in
theorem translateCell (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : Place F) (V : ValuationSubring (TMA.B F))
    (hv : V.comap (algebraMap F (TMA.B F)) = v.val)
    {n r : ℕ} {S : Set (MvPolynomial (Bi n) ℤ)}
    {G : Subgroup (M (TMA.B F) n)ˣ} {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (σ : TMA.G F →* Equiv.Perm (Fin n)) (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hs : ∀ g : TMA.G F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (H : Subgroup (M (TMA.E V) n)ˣ)
    (hh : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ closure (TMA.source (fun _ => 1) σ (TMA.coeV V)))
    (a : Fin n → ℤ) (z : (M (TMA.E V) n)ˣ) (hz : ICv.good S z) :
    ∃ t : H, OpenCell a (z*t.val).val := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : Infinite (RatFunc (ZMod p)) :=
    Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have : (vanI (EnvB.pts G)).IsPrime := primeI hm.1
  let : Algebra (TMA.B F) (TMA.E V) := (TMA.coeV V).toAlgebra
  obtain ⟨P,hP⟩ := ICv.groupE (TMA.coeV V) S G hG
  have hd := DescJ.rational_dense p ho hG hs (v := v) hv (H := H) hh hP
  exact denseTranslateCell H P hd a z ((hP _).mpr hz)

end UPar
end

section
namespace UPar
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan
open Filter Topology
noncomputable section
variable {E : Type} [Field E] {n : ℕ} {w : Fin n → ℤ} {H : Subgroup (M E n)ˣ}

def chart (w : Fin n → ℤ) (t : H) (z : (M E n)ˣ) : M E n :=
  reduce w (z * t.val).val * (z * t.val).val * t.val.inv

theorem chart_unit (t : H) (z : (M E n)ˣ) (hc : OpenCell w (z * t.val).val) :
    IsUnit (chart w t z) :=
  (reduce_lower hc).unit.mul (t.val⁻¹).isUnit

theorem chart_action
    (hg : ∀ x : H, OpenCell w x.val.val →
      ∃ q : H, High w 0 q.val.val ∧ Lower w (q*x).val.val)
    (t x : H) (p z : (M E n)ˣ) (hp : High w 0 p.val)
    (hx : x.val = p*z) (hc : OpenCell w (z * t.val).val) :
    ∃ q : H, High w 0 q.val.val ∧ (q*x).val.val = chart w t z := by
  have ex : (x*t).val.val = p.val * (z * t.val).val := by
    change (x.val * t.val).val = _
    rw [hx,mul_assoc]
    rfl
  have he : OpenCell w (x*t).val.val := by
    rw [ex,←minor_ne,hp.minor_mul]
    exact mul_ne_zero (hp.minor_unit p.isUnit) (minor_ne.mpr hc)
  obtain ⟨q,hq,hlo⟩ := hg (x*t) he
  have hlo' : Lower w ((q.val.val*p.val) * (z*t.val).val) := by
    rw [mul_assoc,← ex]
    exact hlo
  have eq := reduce_unique hc (z*t.val).isUnit (by simpa only [add_zero] using hq.mul hp) hlo'
  refine ⟨q,hq,?_⟩
  rw [chart,←eq,mul_assoc q.val.val p.val,←ex]
  change q.val.val * x.val.val = q.val.val * (x.val.val * t.val.val) * t.val.inv
  rw [mul_assoc,mul_assoc,t.val.val_inv,mul_one]

variable [TopologicalSpace E] [IsTopologicalDivisionRing E] [T2Space E]

omit [T2Space E] in
theorem chart_cont (t : H) (z : (M E n)ˣ) (hc : OpenCell w (z * t.val).val) :
    ContinuousAt (chart w t) z := by
  have f : Continuous (fun x : (M E n)ˣ => (x * t.val).val) :=
    Units.continuous_val.comp (continuous_id.mul continuous_const)
  have hh : ContinuousAt (fun x : (M E n)ˣ => reduce w (x * t.val).val) z :=
    (reduce_cont hc).comp (f := fun x : (M E n)ˣ => (x * t.val).val) (x := z) f.continuousAt
  exact (hh.mul f.continuousAt).mul continuousAt_const

theorem chart_compact (hH : IsClosed (H : Set (M E n)ˣ))
    (t : H) (Z : Set (M E n)ˣ) (hZ : IsCompact Z)
    (hc : ∀ z ∈ Z, OpenCell w (z * t.val).val) :
    ∃ C : Set H, IsCompact C ∧ ∀ y : H, ∀ z ∈ Z, y.val.val = chart w t z → y ∈ C := by
  have c : ContinuousOn (chart w t) Z :=
    fun z h => (chart_cont t z (hc z h)).continuousWithinAt
  let g := fun z => (chart w t z)⁻¹
  have ci : ContinuousOn g Z := by
    intro z hz
    have he : ContinuousAt Inv.inv (chart w t z) := continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse : E → E) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp
        (chart_unit t z (hc z hz))).ne_zero)
    exact (he.comp (chart_cont t z (hc z hz))).continuousWithinAt
  have hb := (hZ.image_of_continuousOn c).prod
    (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr (hZ.image_of_continuousOn ci))
  have he := hH.isClosedEmbedding_subtypeVal.isCompact_preimage
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage hb)
  refine ⟨_,he,fun y z hz eq => ⟨⟨z,hz,eq.symm⟩,⟨z,hz,?_⟩⟩⟩
  exact (congrArg Inv.inv eq.symm).trans (Matrix.inv_eq_right_inv y.val.val_inv)

def chartCoverage (w : Fin n → ℤ) (H : Subgroup (M E n)ˣ) (Z : Set (M E n)ˣ) : Prop :=
  ∃ C : Set H, IsCompact C ∧
    ∀ (x : H) (p z : (M E n)ˣ), z ∈ Z → High w 0 p.val → x.val = p*z →
      ∃ b : H, (∀ i j, w i < w j → b.val.val i j = 0) ∧ ∃ y ∈ C, x = b*y

set_option maxHeartbeats 1200000 in
theorem cover_charts (hH : IsClosed (H : Set (M E n)ˣ))
    (hg : ∀ x : H, OpenCell w x.val.val →
      ∃ q : H, High w 0 q.val.val ∧ Lower w (q*x).val.val)
    (Z : Set (M E n)ˣ) (hZ : IsCompact Z)
    (hd : ∀ z ∈ Z, ∃ t : H, OpenCell w (z * t.val).val) :
    chartCoverage w H Z := by
  classical
  refine hZ.induction_on (p := chartCoverage w H) ?_ ?_ ?_ ?_
  · exact ⟨∅, isCompact_empty, fun _ _ _ he => he.elim⟩
  · rintro _ _ h ⟨C,hc,hC⟩
    exact ⟨C,hc,fun x p z hz => hC x p z (h hz)⟩
  · rintro _ _ ⟨C,hc,hC⟩ ⟨D,hd,hD⟩
    refine ⟨C ∪ D,hc.union hd,fun x p z hz hp hx => ?_⟩
    rcases hz with hz|hz
    · obtain ⟨b,hb,y,hy,e⟩ := hC x p z hz hp hx
      exact ⟨b,hb,y,Or.inl hy,e⟩
    · obtain ⟨b,hb,y,hy,e⟩ := hD x p z hz hp hx
      exact ⟨b,hb,y,Or.inr hy,e⟩
  · intro z hz
    obtain ⟨t,ht⟩ := hd z hz
    have co : Continuous (fun a : (M E n)ˣ => minor w (a*t.val).val) :=
      (minor_cont w).comp (Units.continuous_val.comp (continuous_id.mul continuous_const))
    have ne : {a : (M E n)ˣ | minor w (a*t.val).val ≠ 0} ∈ 𝓝 z :=
      (isOpen_ne_fun co continuous_const).mem_nhds (minor_ne.mpr ht)
    obtain ⟨D,hd',hcd,hdc⟩ := exists_mem_nhds_isClosed_subset ne
    have op (u) (hu : u ∈ Z ∩ D) : OpenCell w (u*t.val).val := minor_ne.mp (hdc hu.2)
    obtain ⟨C,hc,hC⟩ := chart_compact hH t _ (hZ.inter_right hcd) op
    refine ⟨Z ∩ D,inter_mem_nhdsWithin _ hd',C,hc,fun x p u hu hp hx => ?_⟩
    obtain ⟨q,hq,eq⟩ := chart_action hg t x p u hp hx (op u hu)
    refine ⟨q⁻¹,fun i j hij => ?_, q*x,hC _ u hu eq,(inv_mul_cancel_left q x).symm⟩
    have h := hq.inv q.val.isUnit i j (sub_neg.mpr hij)
    rw [Matrix.inv_eq_right_inv q.val.val_inv] at h
    exact h
end
end UPar
end

section
namespace UPar
noncomputable section
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN LiuWeyl.WC
open SatakeData SatakeData.Cartan SatakeData.Frozen
open ResearchSupport.Defs.Ramanujan

variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
  {S : Set (MvPolynomial (Bi n) ℤ)} {w : Fin n → Lattice r}
  {G : Subgroup (M B n)ˣ} {D : Finset (Lattice r × Lattice r)}

/- Use the geometric and fixed Iwasawa steps from the verified Cartan proof
before its regular-weight diagonal refinement. In particular the weight defining
the parabolic is allowed to have ties. -/
set_option maxHeartbeats 1200000 in
theorem unramifiedSeries [IsAlgClosed K] [IsAlgClosed B]
    (α : K →+* B) (j : B →+* E)
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) (hG : model G w D)
    (h : Lattice r) (σ : Equiv.Perm (Fin n)) (θ : E →+* E)
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (hv : StableDegree w σ h) (p m : ℕ) [ExpChar K p] (hq : 1 < p^m)
    (W : PowerSeries K →+* E)
    (hw : ∀ z, θ (W z) = W (PowerSeries.map (iterateFrobenius K p m) z))
    (hi : Function.Injective W) (O : ValuationSubring E)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O.toSubring = W.range)
    (H : Subgroup (M E n)ˣ) (C : Subgroup H)
    (hh : LocalCriterion S H σ θ W) (hc : SatakeData.IsCompactGroup C O.toSubring)
    (x : H) :
    ∃ b : H, (∀ i k, grade w h i < grade w h k → b.val.val i k = 0) ∧
      ∃ y ∈ C, x = b * y := by
  let Y := G.comap (ICv.mp α)
  have hy : ∀ z, z ∈ Y ↔ ICv.good S z :=
    fun z => (hg _).trans (reflect_good α α.injective z)
  let := j.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE j S G hg
  let c := W.comp PowerSeries.C
  let A := Subfield.closure (Set.range W)
  have ca : ∀ z, c z ∈ A := fun _ => series_subfield W _
  have co' : ∀ z, c z ∈ O := fun _ => series_integral O W hO _
  have hco := co_pull α hg hy hG h
  have hbr := bruhat_pull α hg hy hG h
  obtain ⟨h0,hx,hfx⟩ := (hh _).mp x.property
  obtain ⟨a,ma,b,mb,ua,e⟩ := field_upper c ca co' hy hQ hco hbr ((hQ _).mpr h0) hx
  obtain ⟨u,_,k,hk,ek,uk,fk⟩ := fixed_iwasawa O W hi hO (grade w h) σ θ
    (iterateFrobenius K p m) (constant_solver σ p m hq) hw hv hy hQ
    (descend_stable α hg hy σ hs) (descend_parabolic_prime α hG hg hy h)
    hco hbr e ua ma mb hfx
  have mk : k ∈ H := (hh _).mpr ⟨(hQ _).mp hk.1,hk.2.1,fk⟩
  let y : H := ⟨k,mk⟩
  have cy : y ∈ C := (hc _).mpr hk.2.2
  refine ⟨x * y⁻¹,?_,y,cy,(inv_mul_cancel_right x y).symm⟩
  intro i l hil
  change (x.val * k⁻¹).val i l = 0
  rw [ek,mul_inv_cancel_right]
  exact uk i l (sub_neg.mpr hil)

set_option maxHeartbeats 1600000 in
theorem unramifiedAt (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (V : ValuationSubring (AC F))
    (G₀ : Subgroup (M (AC F) n)ˣ) (σ : AutF F →* Equiv.Perm (Fin n))
    (H : Subgroup (Mat n (Space V))ˣ) (C : Subgroup H)
    (hv : V.comap (algebraMap F (AC F)) = v) (ho : IsOpen (σ.ker : Set (AutF F)))
    (hg : ∀ x, x ∈ G₀ ↔ ICv.good S x) (hG : model G₀ w D)
    (hs : ∀ g : AutF F, ∀ x ∈ G₀, ∃ y ∈ G₀, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hi : ∀ g ∈ V.inertiaSubgroup F, σ g.val = 1)
    (hh : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ locus V σ)
    (hc : SatakeData.IsCompactGroup C (integers V).toSubring)
    (h : Lattice r) (hf : ∀ g i, grade w h (σ g i) = grade w h i)
    (x : H) :
    ∃ b : H, (∀ i k, grade w h i < grade w h k → b.val.val i k = 0) ∧
      ∃ y ∈ C, x = b * y := by
  let k := ZMod p
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Finite (IsLocalRing.ResidueField v) := by
    let z := asCurvePlace k v
    obtain ⟨a, ha, hfd, hsep⟩ := coordinateFromLocalParameter z
    have := AlgebraicCurve.isCurveOver_of_transcendental ha hfd hsep
    have : Module.Finite k z.ResidueField := AlgebraicCurve.IsCurveOver.finite_residueField z
    exact (Module.finite_of_finite k : Finite z.ResidueField)
  obtain ⟨δ,hδ⟩ := frobenius_lift p v V hv
  have data : Inputs p v V S H (σ δ.val) :=
    descentProof p F v V n S G₀ σ δ H hv ho hg hs hi hδ hh
  obtain ⟨m,α,W,θ,_,hcard,_,hact,hinj,_,hint,hlocal⟩ := data
  exact unramifiedSeries α (incl V) hg hG h (σ δ.val) θ (hs _) (hf _) p m hcard
    W hact hinj (integers V) hint H C hlocal hc x

end
end UPar
end

open ResearchSupport.Defs.Ramanujan
namespace UPar
open LiuWeyl LiuWeyl.WY LiuWeyl.WN SatakeData SatakeData.Cartan

set_option maxHeartbeats 1200000 in
theorem ramifiedAt (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v : Place F) (V : ValuationSubring (TMA.B F))
    (hv : V.comap (algebraMap F (TMA.B F)) = v.val)
    {n r : ℕ} {S : Set (MvPolynomial (Bi n) ℤ)}
    {G : Subgroup (M (TMA.B F) n)ˣ} {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    (hG : ∀ x, x ∈ G ↔ ICv.good S x) (hm : model G w D)
    (σ : TMA.G F →* Equiv.Perm (Fin n)) (ho : IsOpen (σ.ker : Set (TMA.G F)))
    (hs : ∀ g : TMA.G F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (H : Subgroup (M (TMA.E V) n)ˣ)
    (hh : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ closure (TMA.source (fun _ => 1) σ (TMA.coeV V)))
    (c : Lattice r) (hf : ∀ g i, grade w c (σ g i) = grade w c i) :
    ∃ C : Set H, IsCompact C ∧ ∀ x : H,
      ∃ b : H, (∀ i j, grade w c i < grade w c j → b.val.val i j = 0) ∧
        ∃ y ∈ C, x = b*y := by
  let : Algebra (TMA.B F) (TMA.E V) := (TMA.coeV V).toAlgebra
  have ch : IsClosed (H : Set (M (TMA.E V) n)ˣ) := by
    rw [show (H : Set (M (TMA.E V) n)ˣ) = {x | ICv.good S x} ∩
      {x | x.val ∈ closure (TMA.source (fun _ => 1) σ (TMA.coeV V))} from Set.ext hh]
    exact (ICv.cl S).inter (isClosed_closure.preimage Units.continuous_val)
  obtain ⟨Z,hZ,hgood,hcover⟩ := split_compact p v V hv hG hm σ c
  have hg (x : H) (h : OpenCell (grade w c) x.val.val) :
      ∃ q : H, High (grade w c) 0 q.val.val ∧ Lower (grade w c) (q*x).val.val := by
    obtain ⟨q,hq,_,h'⟩ := gauss (σ := σ) (TMA.coeV V) hG (hm.grade_co c) hf hh x h
    exact ⟨q,hq,h'⟩
  have hd := fun z hz => translateCell p v V hv hG hm σ ho hs H hh (grade w c) z (hgood z hz)
  obtain ⟨C,hC,f⟩ := cover_charts ch hg Z hZ hd
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨hx,hy⟩ := (hh _).mp x.property
  obtain ⟨a,z,hz,ha,eq⟩ := hcover _ hx hy
  exact f x a z hz ha eq

end UPar

set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.V4AdelicParabolicCompactRepresentatives : (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let J := Fin r
    let X := J→ ℤ
    let M := fun R:Type => Matrix I I R
    let pair := fun a b:X => ∑ i,a i * b i
    let ev := fun {R:Type} [Field R] (t:J→ Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R) => t≠0∧
      (∀ i j,t i j≠0→ m i - m j=a)∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
        (MvPolynomial.eval₂ (Polynomial.C:R →+*  Polynomial R)
          (fun i => Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van := fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a:X => a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f ∨ van h)∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j)∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv=
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S : Set (MvPolynomial Z ℤ)) (w : I → X) (D : Finset (X × X))
      (G : Subgroup (M B)ˣ) (V : P → ValuationSubring B) (σ : Γ →* Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a : X) i => pair (w i) a
    let fix := fun a => ∀ g i, deg a (σ g i) = deg a i
    0 < n → (∀ g, g ∈ G ↔ eqs g) → model B G w D →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    (∃ h : X, fix h ∧ ∀ d∈D, pair d.1 h ≠ 0) →
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) →
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let par := fun (c : X) (v : P) (x : H v) =>
      ∀ i j, deg c i < deg c j → x.val.val i j = 0
    let good := {v : P | ∀ g ∈ (V v).inertiaSubgroup F, σ g.val = 1}
    goodᶜ.Finite →
    ∃ C : ∀ v, Set (H v),
      (∀ v, IsCompact (C v)) ∧ (∀ v ∈ good, C v = (K v : Set (H v))) ∧
      (∀ c, fix c → ∀ v, ∀ x : H v, ∃ b : H v, par c v b ∧ ∃ y ∈ C v, x = b*y) ∧
      IsCompact {x : A | ∀ v, x v ∈ C v} ∧
      ∀ L : Subgroup A, IsOpen (L : Set A) →
        ∃ R : Finset A, (∀ y ∈ R, ∀ v, y v ∈ C v) ∧
          ∀ c, fix c → ∀ x : A, ∃ b : A, (∀ v, par c v (b v)) ∧
            ∃ y ∈ R, ∃ a ∈ L, x = b*y*a) := by
  classical
  intro p n r _ F _ _ _ I J X M pair ev T Z coord pin model B Γ P S w D G V σ E O inc desc loc
    eqs deg fix _hn hg hm ho hp hv H K hl hk _reg hK A par good hgood
  change Place F → ValuationSubring (TMA.B F) at V
  change ∀ v : Place F, Subgroup (TMA.U (Fin n) (TMA.E (V v))) at H
  have cg : ∀ x, x ∈ G ↔ ICv.good S x := hg
  have mg : SatakeData.model G w D := hm
  let : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have local_reps : ∀ c, fix c → ∀ v, ∃ C : Set (H v), IsCompact C ∧
      (v ∈ good → C = (K v : Set (H v))) ∧
      ∀ x : H v, ∃ b : H v, par c v b ∧ ∃ y ∈ C, x = b*y := by
    intro c hc v
    by_cases h : v ∈ good
    · let : IsDiscreteValuationRing v.val := v.property
      refine ⟨(K v : Set (H v)),(hK v).2,fun _ => rfl,?_⟩
      exact UPar.unramifiedAt p F v.val (V v) G σ (H v) (K v) (hv v) ho cg mg hp
        h (hl v) (hk v) c hc
    have ch : ∀ x, x ∈ H v ↔ ICv.good S x ∧
        x.val ∈ closure (TMA.source (fun _ => 1) σ (TMA.coeV (V v))) := by
      intro x
      refine (hl v x).trans ?_
      apply and_congr_right
      intro _
      unfold loc
      apply Iff.of_eq
      apply congrArg (fun s => x.val ∈ closure s)
      ext y
      apply exists_congr
      intro u
      exact and_congr (RadA.fix_eq _).symm Matrix.ext_iff
    obtain ⟨C,hC,hh⟩ := UPar.ramifiedAt p v (V v) (hv v) cg mg σ ho hp (H v) ch c hc
    exact ⟨C,hC,fun hv' => (h hv').elim,hh⟩
  let code := fun c : {x // fix x} => {ij : I × I | deg c.val ij.1 < deg c.val ij.2}
  let W := Set.range code
  have ex (w : W) : ∃ c, code c = w.val := w.property
  choose rep hrep using ex
  choose D hD using (fun (w : W) (v : P) => local_reps (rep w).val (rep w).property v)
  let C := fun v => (K v : Set (H v)) ∪ ⋃ w : W, D w v
  have hc (v) : IsCompact (C v) := (hK v).2.union
    (isCompact_iUnion fun w : W => (hD w v).1)
  have he (v) (hv : v ∈ good) : C v = (K v : Set (H v)) := by
    refine Set.Subset.antisymm ?_ Set.subset_union_left
    refine Set.union_subset (Set.Subset.refl _) (Set.iUnion_subset fun w => ?_)
    exact ((hD w v).2.1 hv).subset
  have hl' (c : X) (hf : fix c) (v) (x : H v) :
      ∃ b : H v, par c v b ∧ ∃ y ∈ C v, x = b*y := by
    let w : W := ⟨code ⟨c,hf⟩, ⟨⟨c,hf⟩,rfl⟩⟩
    obtain ⟨b,hb,y,hy,eq⟩ := (hD w v).2.2 x
    refine ⟨b,?_,y,Or.inr (Set.mem_iUnion.mpr ⟨w,hy⟩),eq⟩
    intro i j hij
    apply hb
    change (i,j) ∈ code (rep w)
    rw [hrep]
    exact hij
  exact ⟨C,hc,he,hl',UPar.boxToReps (fun v => ↥(H v)) K C good fix par
    (fun v => (hK v).1) hgood hc he hl'⟩
