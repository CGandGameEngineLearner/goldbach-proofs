-- Adapted from Conjectures.LanglandsBridges.V4NonellipticWeilStandardLevi at ce441514ae0e2ada8d5fbc0e7e4c3d9f7c7faae5 (Apache-2.0).
-- Match the LB4Liuxiv namespace used by the pinned local torus dependencies.
import Mathlib
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Weyl
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.BridgeExcursionCharacterOrbit.Ascent
import Conjectures.LanglandsBridges.V4TwistedWeilCompleteSemisimplification
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY
variable {k : Type} [Field k] {n r : ℕ}

def Fixed (E : Subgroup (M k n)ˣ) (X : M k n) :=
  ∀ g ∈ E, X * g.val = g.val * X
def Split (E : Subgroup (M k n)ˣ) :=
  ∀ Y : Submodule k (Fin n → k), (∀ g ∈ E, ∀ x ∈ Y, g.val.mulVec x ∈ Y) →
    ∃ Y' : Submodule k (Fin n → k), (∀ g ∈ E, ∀ x ∈ Y', g.val.mulVec x ∈ Y') ∧ IsCompl Y Y'
def leviGroup (L : Subgroup (M k n)ˣ) (v : Fin n → ℤ) : Subgroup (M k n)ˣ where
  carrier := {g | g∈L ∧ block v g.val}
  one_mem' := ⟨L.one_mem,fun i j h => Matrix.one_apply_ne (fun e => h (congrArg v e))⟩
  mul_mem' := fun hx hy => ⟨L.mul_mem hx.1 hy.1,RPar.blk_mul hx.2 hy.2⟩
  inv_mem' := by
    intro g hg
    refine ⟨L.inv_mem hg.1,?_⟩
    change block v g.inv
    rw [←Matrix.inv_eq_right_inv g.val_inv]
    exact RPar.blk_inv hg.2 g.isUnit
end NEl
end

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData
variable {k B Γ : Type} [Field k] [Field B] [Group Γ] {n r : ℕ}
  {E L : Subgroup (M k n)ˣ} {G : Subgroup (M B n)ˣ}
  {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {σ τ : Γ →* Equiv.Perm (Fin n)} {a : (M k n)ˣ}
def perm (k : Type) [Field k] (s : Equiv.Perm (Fin n)) : (M k n)ˣ :=
  (Matrix.permMatrixHom (n:=Fin n) (R:=k)).toHomUnits s

set_option maxHeartbeats 3200000 in
lemma perm_act (s : Equiv.Perm (Fin n)) (x : M k n) :
    (perm k s).val * x * (perm k s).inv = Matrix.of fun i j => x (s⁻¹ i) (s⁻¹ j) :=
  TJ.permAct (MonoidHom.id _) s x

def moved (a : (M k n)ˣ) (E : Subgroup (M k n)ˣ) := E.map (MulAut.conj a).toMonoidHom
def Over (τ : Γ →* Equiv.Perm (Fin n)) (L E : Subgroup (M k n)ˣ) :=
  (∀ g : Γ, ∃ l ∈ L, l * perm k (τ g) ∈ E) ∧
  (∀ x ∈ E, ∃ g : Γ, ∃ l ∈ L, x = l * perm k (τ g))
end NEl
end

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData
variable {k B Γ : Type} [Field k] [Field B] [Group Γ] {n r : ℕ}
  {E L : Subgroup (M k n)ˣ} {G : Subgroup (M B n)ˣ}
  {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {σ τ : Γ →* Equiv.Perm (Fin n)} {a : (M k n)ˣ}

set_option maxHeartbeats 3200000 in
lemma perm_conj (hs : ∀ g, ∀ x∈L, ∃ y∈L, y.val = Matrix.of fun i j => x.val (τ g⁻¹ i) (τ g⁻¹ j))
    (g : Γ) {l} (hl : l ∈ L) :
    perm k (τ g) * l * (perm k (τ g))⁻¹ ∈ L := by
  obtain ⟨y,hy,he⟩ := hs g l hl
  have e : perm k (τ g) * l * (perm k (τ g))⁻¹ = y := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,he,map_inv,←perm_act]
    rfl
  exact e.symm ▸ hy

set_option maxHeartbeats 3200000 in
lemma Over.normal (he : Over τ L E) (hs : ∀ g, ∀ x∈L, ∃ y∈L, y.val = Matrix.of fun i j => x.val (τ g⁻¹ i) (τ g⁻¹ j)) :
    E ≤ Subgroup.normalizer L := by
  intro x hx
  obtain ⟨g,l,hl,rfl⟩ := he.2 x hx
  apply (Subgroup.normalizer (L : Set (M k n)ˣ)).mul_mem (Subgroup.le_normalizer hl)
  apply Subgroup.mem_normalizer_iff.mpr
  intro z
  constructor
  · exact fun hz => perm_conj hs g hz
  · intro hz
    have h := perm_conj hs (g⁻¹) hz
    have eq : perm k (τ g⁻¹) = (perm k (τ g))⁻¹ := (TJ.perm k τ).map_inv g
    rw [eq] at h
    simpa only [inv_inv,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using h

set_option maxHeartbeats 3200000 in
lemma moved_iff (x : (M k n)ˣ) : x ∈ moved a E ↔ a⁻¹ * x * a ∈ E := by
  constructor
  · rintro ⟨e,he,rfl⟩
    change a⁻¹ * (a * e * a⁻¹) * a ∈ E
    rw [mul_assoc a,inv_mul_cancel_left,inv_mul_cancel_right]
    exact he
  · intro hx
    refine ⟨_,hx,?_⟩
    change a * (a⁻¹ * x * a) * a⁻¹ = x
    group
set_option maxHeartbeats 3200000 in
lemma moved_one (E : Subgroup (M k n)ˣ) : moved 1 E = E := by
  ext x
  simp [moved_iff]
set_option maxHeartbeats 3200000 in
lemma moved_mul (a b : (M k n)ˣ) (E : Subgroup (M k n)ˣ) :
    moved (b*a) E = moved b (moved a E) := by
  ext x
  simp only [moved_iff,mul_inv_rev,mul_assoc]

set_option maxHeartbeats 3200000 in
lemma Over.transport (he : Over τ L E) (hs : ∀ g, ∀ x∈L, ∃ y∈L, y.val = Matrix.of fun i j => x.val (τ g⁻¹ i) (τ g⁻¹ j))
    (ha : a ∈ L) : Over τ L (NEl.moved a E) := by
  have haux (g : Γ) {l} (hl : l ∈ L) : ∃ l' ∈ L,
      a * (l * perm k (τ g)) * a⁻¹ = l' * perm k (τ g) := by
    refine ⟨_,L.mul_mem (L.mul_mem ha hl) (perm_conj hs g (L.inv_mem ha)),?_⟩
    group
  constructor
  · intro g
    obtain ⟨l,hl,h⟩ := he.1 g
    obtain ⟨y,hy,e⟩ := haux g hl
    exact ⟨y,hy,_,h,e⟩
  · rintro x ⟨e,he',rfl⟩
    obtain ⟨g,l,hl,rfl⟩ := he.2 e he'
    exact ⟨g,haux g hl⟩
end NEl
end

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData
variable {k B Γ : Type} [Field k] [Field B] [Group Γ] {n r : ℕ}
  {E L : Subgroup (M k n)ˣ} {G : Subgroup (M B n)ˣ}
  {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {σ τ : Γ →* Equiv.Perm (Fin n)} {a : (M k n)ˣ}

set_option maxHeartbeats 3200000 in
lemma Split.transport (hs : Split E) (a : (M k n)ˣ) : Split (moved a E) := by
  let f : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
    { a.val.toLin' with
      invFun := a.inv.toLin'
      left_inv := fun x => by
        change a.inv.mulVec (a.val.mulVec x) = x
        rw [Matrix.mulVec_mulVec,a.inv_val,Matrix.one_mulVec]
      right_inv := fun x => by
        change a.val.mulVec (a.inv.mulVec x) = x
        rw [Matrix.mulVec_mulVec,a.val_inv,Matrix.one_mulVec] }
  intro V hv
  let U := V.comap f.toLinearMap
  have eq (g : (M k n)ˣ) (x) :
      (a*g*a⁻¹).val.mulVec (f x) = f (g.val.mulVec x) := by
    change (a*g*a⁻¹).val.mulVec (a.val.mulVec x) = a.val.mulVec (g.val.mulVec x)
    rw [Matrix.mulVec_mulVec,←Units.val_mul,inv_mul_cancel_right,Units.val_mul,Matrix.mulVec_mulVec]
  have hu (g) (hg : g ∈ E) (x) (hx : x ∈ U) : g.val.mulVec x ∈ U := by
    change f _ ∈ V
    rw [←eq]
    exact hv (a*g*a⁻¹) ⟨_,hg,rfl⟩ _ hx
  obtain ⟨Z,hZ,hC⟩ := hs U hu
  refine ⟨Z.map f.toLinearMap,?_,?_⟩
  · rintro _ ⟨g,hg,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨_,hZ g hg x hx,(eq g x).symm⟩
  · have hc := Submodule.isCompl_map f hC
    rw [show U.map f.toLinearMap = V from Submodule.map_comap_eq_of_surjective f.surjective _] at hc
    exact hc

def Respect (τ : Γ →* Equiv.Perm (Fin n)) (L : Subgroup (M k n)ˣ) :=
  ∀ g, ∀ x∈L, ∃ y∈L, y.val = Matrix.of fun i j => x.val (τ g⁻¹ i) (τ g⁻¹ j)

set_option maxHeartbeats 3200000 in
lemma Respect.levi (hs : Respect τ L) (hb : ∀ g i, grade u b (τ g i) = grade u b i) :
    Respect τ (leviGroup L (grade u b)) := by
  intro g x hx
  obtain ⟨y,hy,he⟩ := hs g x hx.1
  refine ⟨y,⟨hy,?_⟩,he⟩
  intro i j h
  rw [he,Matrix.of_apply]
  exact hx.2 _ _ (by rwa [hb,hb])

def Fits (τ : Γ →* Equiv.Perm (Fin n)) (L U E : Subgroup (M k n)ˣ) :=
  ∀ g l, l ∈ L → l * perm k (τ g) ∈ E → l ∈ U

set_option maxHeartbeats 3200000 in
lemma Fits.over_sub {U} (h : Fits τ L U E) (he : Over τ L E) : Over τ U E := by
  constructor
  · intro g
    obtain ⟨l,hl,hm⟩ := he.1 g
    exact ⟨l,h g l hl hm,hm⟩
  · intro x hx
    obtain ⟨g,l,hl,rfl⟩ := he.2 x hx
    exact ⟨g,l,h g l hl hx,rfl⟩

set_option maxHeartbeats 3200000 in
lemma Fits.nest {U V : Subgroup (M k n)ˣ} (hs : Respect τ L) (hu : Respect τ U)
    (h : Fits τ L U E) (ha : a ∈ U) (hal : a ∈ L)
    (h' : Fits τ U V (moved a E)) : Fits τ L V (moved a E) := by
  intro g l hl hx
  apply h' g l _ hx
  have hm : a⁻¹ * l * (perm k (τ g) * a * (perm k (τ g))⁻¹) ∈ U := by
    refine h g _ (L.mul_mem (L.mul_mem (L.inv_mem hal) hl) (perm_conj hs g hal)) ?_
    rw [show a⁻¹ * l * (perm k (τ g) * a * (perm k (τ g))⁻¹) * perm k (τ g) =
        a⁻¹ * (l * perm k (τ g)) * a by group]
    exact (moved_iff _).mp hx
  have h1 := U.mul_mem_cancel_right (perm_conj hu g ha) |>.mp hm
  exact (U.mul_mem_cancel_left (U.inv_mem ha)).mp h1

end NEl
end

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData Module Module.End
variable {k : Type} [Field k] {n r : ℕ}
  {E L : Subgroup (M k n)ˣ} {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {X : M k n}

set_option maxHeartbeats 3200000 in
lemma lie_fixed [IsAlgClosed k] (_hx : X ∈ TupleDer.lie L) (hfix : Fixed E X)
    (Y : M k n) (hy : ∀ t, ∀ z ∈ maxGenEigenspace X.toLin' t, Y.toLin' z = t • z) :
    Fixed E Y ∧ IsNilpotent (X-Y) := by
  constructor
  · intro g hg
    have comm : Commute X.toLin' g.val.toLin' := by
      change X.toLin' ∘ₗ g.val.toLin' = g.val.toLin' ∘ₗ X.toLin'
      rw [←Matrix.toLin'_mul,←Matrix.toLin'_mul,hfix g hg]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,← sub_eq_zero,← LinearMap.ker_eq_top]
    apply top_unique
    rw [← iSup_maxGenEigenspace_eq_top X.toLin']
    refine iSup_le (fun t v hv => LinearMap.mem_ker.mpr ?_)
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      hy t _ (mapsTo_maxGenEigenspace_of_comm comm t hv),hy t v hv,map_smul,sub_self]
  · refine ⟨finrank k (Fin n → k),Matrix.toLin'.injective ?_⟩
    rw [Matrix.toLin'_pow,map_zero,map_sub,←LinearMap.ker_eq_top]
    apply top_unique
    rw [← iSup_maxGenEigenspace_eq_top X.toLin']
    refine iSup_le fun t => ?_
    have aux (m : ℕ) (v) (hv : v ∈ maxGenEigenspace X.toLin' t) :
        ((X.toLin' - Y.toLin') ^ m) v = ((X.toLin' - t • 1) ^ m) v := by
      induction m generalizing v with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,
          LinearMap.sub_apply,hy _ _ hv,LinearMap.sub_apply,
          LinearMap.smul_apply]
        apply ih
        exact Submodule.sub_mem _ (mapsTo_maxGenEigenspace_of_comm (Commute.refl X.toLin') t hv)
          (Submodule.smul_mem _ _ hv)
    intro v hv
    rw [LinearMap.mem_ker,aux _ v hv]
    rw [maxGenEigenspace_eq_genEigenspace_finrank,mem_genEigenspace_nat] at hv
    exact hv

set_option maxHeartbeats 3200000 in
lemma trace_nd_model [IsAlgClosed k] [CharZero k] (hL : model L u D) :
    ∀ X ∈ TupleDer.lie L, (∀ Y ∈ TupleDer.lie L, Matrix.trace (X * Y) = 0) → X = 0 := by
  apply TupleDer.trace_nd L
  · intro g hg
    have hp : point (mats L) g.val := by
      intro f hf
      rw [ev_self]
      exact hg f (fun a => hf _ (mats_mem a.property))
    obtain ⟨a,ha,he⟩ := hL.isClosed g.val g.isUnit hp
    exact (show a = g from Units.ext he) ▸ ha
  · intro N hn hnil
    refine hL.2.2.1 N hn ?_
    intro a ha
    let x : M k n := a.val.val - 1
    have hp : IsNilpotent x.toLin' := by
      obtain ⟨i,hi⟩ := hnil ⟨a,ha⟩
      exact ⟨i,by rw [←Matrix.toLin'_pow,show x ^ i = 0 from hi,map_zero]⟩
    have he := LinearMap.aeval_self_charpoly x.toLin'
    rw [hp.charpoly_eq_X_pow_finrank,map_pow,Polynomial.aeval_X] at he
    change x ^ n = 0
    apply Matrix.toLin'.injective
    simpa only [Matrix.toLin'_pow,map_zero,Module.finrank_pi,Fintype.card_fin] using he

end NEl
end

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData Module Module.End
variable {k : Type} [Field k] {n r : ℕ}
  {E L : Subgroup (M k n)ˣ} {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {X : M k n}

set_option maxHeartbeats 3200000 in
lemma traceInv [CharZero k] (hs : Split E) (hf : Fixed E X) (hne : X ≠ 0) :
    ∃ Y : M k n, Fixed E Y ∧ Matrix.trace (X*Y) ≠ 0 := by
  classical
  let f : End k (Fin n → k) := X.toLin'
  have comm (g) (hg : g ∈ E) (x) : f (g.val.mulVec x) = g.val.mulVec (f x) := by
    change X.mulVec (g.val.mulVec x) = g.val.mulVec (X.mulVec x)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hf g hg]
  obtain ⟨U,hU,hku⟩ := hs (LinearMap.ker f) (by
    intro g hg x hx
    rw [LinearMap.mem_ker,comm g hg,LinearMap.mem_ker.mp hx,Matrix.mulVec_zero])
  have sr (g) (hg : g ∈ E) (x) (hx : x ∈ LinearMap.range f) :
      g.val.mulVec x ∈ LinearMap.range f := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨_,comm g hg y⟩
  obtain ⟨V,hV,hrv⟩ := hs (LinearMap.range f) sr
  let p := (LinearMap.range f).projection V hrv
  let s := U.projection (LinearMap.ker f) hku.symm
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let y := s.comp (u.comp ((LinearMap.range f).projectionOnto V hrv))
  have fy (x) : f (y x) = p x := by
    change f (s (u _)) = p x
    unfold s
    rw [Submodule.projection_eq_self_sub_projection hku,map_sub,LinearMap.mem_ker.mp
      (Submodule.projection_apply_mem hku _),sub_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hu ((LinearMap.range f).projectionOnto V hrv x))
  have hpy (g) (hg : g ∈ E) (x) : p (g.val.mulVec x) = g.val.mulVec (p x) := by
    have hw : x - p x ∈ V := by
      unfold p
      rw [← Submodule.projection_eq_self_sub_projection]
      exact Submodule.projection_apply_mem _ _
    have e := Submodule.projection_apply_of_mem_right hrv (hV g hg _ hw)
    rw [Matrix.mulVec_sub,map_sub,Submodule.projection_apply_of_mem_left hrv
      (sr g hg _ (Submodule.projection_apply_mem hrv x)),sub_eq_zero] at e
    exact e
  have sy (g) (hg : g ∈ E) (x) : y (g.val.mulVec x) = g.val.mulVec (y x) := by
    rw [←sub_eq_zero]
    apply Submodule.disjoint_def.mp hku.disjoint
    · rw [LinearMap.mem_ker,map_sub,comm g hg,fy,fy,hpy g hg,sub_self]
    · exact U.sub_mem (Submodule.projection_apply_mem _ _) (hU g hg _ (Submodule.projection_apply_mem _ _))
  let Y := Matrix.toLin'.symm y
  have he : Y.toLin' = y := Matrix.toLin'.apply_symm_apply y
  refine ⟨Y,?_,?_⟩
  · intro g hg
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_mul,he]
    exact LinearMap.ext (sy g hg)
  · have hp : (X * Y).toLin' = p := by
      rw [Matrix.toLin'_mul,he]
      exact LinearMap.ext fy
    intro hz
    rw [←Matrix.trace_toLin'_eq,hp] at hz
    have h0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff (Submodule.isIdempotentElem_projection hrv)).mp hz
    apply hne
    apply Matrix.toLin'.injective
    rw [map_zero]
    apply LinearMap.ext
    intro x
    have hh : p (f x) = f x := Submodule.projection_apply_of_mem_left hrv ⟨x,rfl⟩
    exact hh.symm.trans (LinearMap.congr_fun h0 (f x))

end NEl
end

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData Module Module.End
variable {k : Type} [Field k] {n r : ℕ}
  {E L : Subgroup (M k n)ˣ} {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

section
open MvPolynomial TupleDer
private def multLeft (g : TupleDer.M k n) : R k n →ₐ[k] R k n :=
  aeval (fun t => ∑ i, g t.1 i • (X (i,t.2) : R k n))
set_option maxHeartbeats 3200000 in
private lemma ml_x (g : TupleDer.M k n) (t : Fin n × Fin n) :
    multLeft g (X t) = ∑ i, g t.1 i • (X (i,t.2) : R k n) := aeval_X _ _
set_option maxHeartbeats 3200000 in
private lemma ml_diff (g A : TupleDer.M k n) (p : R k n) :
    d A (multLeft g p) = multLeft g (d A p) := by
  have hx (t) : d A (multLeft g (X t)) = multLeft g (d A (X t)) := by
    simp only [ml_x,TupleDer.act,map_sum,Derivation.map_smul,map_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  induction p using MvPolynomial.induction_on with
  | C c =>
    change d A (multLeft g (algebraMap k (R k n) c)) = _
    rw [AlgHom.commutes,Derivation.map_algebraMap]
    change _ = multLeft g (d A (algebraMap k (R k n) c))
    rw [Derivation.map_algebraMap,map_zero]
  | add f h hf hh => simp only [map_add,hf,hh]
  | mul_X f i ih => simp only [map_mul,Derivation.leibniz,smul_eq_mul,hx,ih,map_add]
set_option maxHeartbeats 3200000 in
private lemma ml_eval (g x : TupleDer.M k n) (p : R k n) :
    eval (fun t => x t.1 t.2) (multLeft g p) = eval (fun t => (g*x) t.1 t.2) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [multLeft]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p t hp =>
    simp only [map_mul,hp,ml_x]
    simp [Algebra.smul_def,Matrix.mul_apply]

set_option maxHeartbeats 3200000 in
theorem conjugateMemLie {L : Subgroup (TupleDer.M k n)ˣ} {g : (TupleDer.M k n)ˣ} (hg : g ∈ Subgroup.normalizer L)
    {A : TupleDer.M k n} (ha : A ∈ TupleDer.lie L) :
    g.inv * A * g.val ∈ TupleDer.lie L := by
  intro p hp y
  have he : TupleDer.van L (multLeft g.inv (TupleDer.right g.val p)) := by
    intro u
    rw [ml_eval,TupleDer.right_eval]
    exact hp ⟨g⁻¹*u.val*g, (Subgroup.mem_normalizer_iff.mp
      (show g⁻¹ ∈ Subgroup.normalizer L from (Subgroup.normalizer (L : Set (TupleDer.M k n)ˣ)).inv_mem hg) u.val).mp u.property⟩
  let v : L := ⟨g*y.val*g⁻¹,(Subgroup.mem_normalizer_iff.mp hg _).mp y.property⟩
  have eq := ha _ he v
  rw [ml_diff,right_diff,ml_eval,TupleDer.right_eval] at eq
  rw [show g.inv = (g⁻¹).val from rfl]
  simpa only [v,Units.val_mul,Units.val_inv,mul_assoc,Units.inv_mul,one_mul,mul_one,←mul_assoc g.inv g.val,←mul_assoc (g⁻¹).val g.val,Units.inv_val] using eq
end
end NEl
end

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData Module Module.End
variable {k : Type} [Field k] {n r : ℕ}
  {E L : Subgroup (M k n)ˣ} {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {X : M k n}
/- We use the orthogonal projection construction in
   BridgeExcursionCharacterOrbit.Descent, for a general normalizing subgroup. -/
private def tracePair (S : Submodule k (M k n)) :
    M k n →ₗ[k] Module.Dual k S where
  toFun X :=
    { toFun := fun Z => Matrix.trace (X * Z.val)
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp }
  map_add' := by
    intro X Y
    ext Z
    simp [add_mul]
  map_smul' := by
    intro c X
    ext Z
    simp

set_option maxHeartbeats 3200000 in
private theorem tpApply (S : Submodule k (M k n)) (X : M k n) (Y : S) :
    tracePair S X Y = Matrix.trace (X * Y.val) := rfl

set_option maxHeartbeats 3200000 in
private theorem dualSurj {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (L : V →ₗ[k] Module.Dual k V) (h : ∀ v, (∀ w, L v w = 0) → v = 0) :
    Function.Surjective L := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L) (Subspace.dual_finrank_eq (K := k) (V := V)).symm).mp
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  exact h v fun w => LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w

set_option maxHeartbeats 3200000 in
private theorem traceSplit (S : Submodule k (M k n))
    (ht : ∀ X ∈ S, (∀ Y ∈ S, Matrix.trace (X * Y) = 0) → X = 0) (X : M k n) :
    ∃ Y ∈ S, ∀ Z ∈ S, Matrix.trace ((X - Y) * Z) = 0 := by
  let L := (tracePair S).comp S.subtype
  have hs : Function.Surjective L := by
    apply dualSurj
    intro W h
    apply Subtype.ext
    apply ht W.val W.property
    intro Z hZ
    simpa only [L, LinearMap.comp_apply, Submodule.coe_subtype, tpApply] using h ⟨Z,hZ⟩
  obtain ⟨Y, hY⟩ := hs (tracePair S X)
  refine ⟨Y.val, Y.property, fun Z hZ => ?_⟩
  rw [sub_mul, Matrix.trace_sub, sub_eq_zero]
  simpa only [L, LinearMap.comp_apply, Submodule.coe_subtype, tpApply] using
    (LinearMap.congr_fun hY ⟨Z,hZ⟩).symm


set_option maxHeartbeats 3200000 in
lemma trace_pair [IsAlgClosed k] [CharZero k] (hL : model L u D)
    (hn : E ≤ Subgroup.normalizer L) (hs : Split E)
    (hx : X ∈ TupleDer.lie L) (hfix : Fixed E X) (hne : X ≠ 0) :
    ∃ Y ∈ TupleDer.lie L, Fixed E Y ∧ Matrix.trace (X * Y) ≠ 0 := by
  obtain ⟨T,hT,ht⟩ := traceInv hs hfix hne
  let : LieRing (M k n) := LieRing.ofAssociativeRing
  let V := (TupleDer.lie L).toSubmodule
  have nd : ∀ x ∈ V, (∀ y ∈ V, Matrix.trace (x*y) = 0) → x = 0 := trace_nd_model hL
  obtain ⟨Y,hY,ho⟩ := traceSplit V nd T
  have ee (Z) (hZ : Z ∈ V) : Matrix.trace (Y*Z) = Matrix.trace (T*Z) := by
    have he := ho Z hZ
    rw [sub_mul,Matrix.trace_sub,sub_eq_zero] at he
    exact he.symm
  refine ⟨Y,hY,?_,?_⟩
  · intro g hg
    have hy' : g.inv * Y * g.val ∈ V := conjugateMemLie (hn hg) hY
    have h1 : g.inv * Y * g.val - Y = 0 := by
      refine nd _ (V.sub_mem hy' hY) (fun Z hZ => ?_)
      have hz' : g.val * Z * g.inv ∈ V := conjugateMemLie (hn (E.inv_mem hg)) hZ
      rw [sub_mul,Matrix.trace_sub,sub_eq_zero,ee Z hZ,mul_assoc _ g.val,
        mul_assoc g.inv,Matrix.trace_mul_comm g.inv,mul_assoc Y,ee _ hz',
        mul_assoc g.val Z,← mul_assoc T,hT g hg,mul_assoc g.val T,
        Matrix.trace_mul_comm g.val, mul_assoc T, mul_assoc Z,Units.inv_val,mul_one]
    have h2 := congrArg (fun x => g.val*x) (sub_eq_zero.mp h1)
    simpa only [← mul_assoc,Units.val_inv,one_mul] using h2
  · rw [Matrix.trace_mul_comm,ee X hx,Matrix.trace_mul_comm]
    exact ht
end NEl
end

noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WY
set_option maxHeartbeats 3200000 in
lemma model.gram_zero {k:Type} [Field k] [Infinite k] {n r:ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    (hG : model G w D) (h : Lattice r)
    {d : Lattice r × Lattice r} (hd : d ∈ D) :
    pairing d.2 (dualHeight w h) = 0 ↔ pairing d.1 h = 0 := by
  have he := hG.gram_identity h hd
  have hp := hG.gram_square_pos hd
  constructor
  · intro hz
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hp.ne'
  · intro hz
    rw [hz,mul_zero] at he
    omega
end SatakeData
namespace NEl
open SatakeData LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN SatakeLeading
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {v u : Fin n → ℤ} {x y : M k n}
set_option maxHeartbeats 3200000 in
lemma lmats : mats (leviGroup G v) = RPar.blocks (mats G) v := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨mats_mem hg.1,hg.2⟩
  · rintro ⟨⟨g,hg,rfl⟩,hb⟩
    exact ⟨g,⟨hg,hb⟩,rfl⟩


set_option maxHeartbeats 3200000 in
lemma lray (_h : High v 0 x) {i j : Fin n} (he : v i = v j) : WC.ray v x 0 i j = x i j := by
  simp only [WC.ray,Matrix.of_apply,he,sub_self,Int.toNat_zero,pow_zero,mul_one]

set_option maxHeartbeats 3200000 in
lemma lrayHigh (h : High v 0 x) (h' : High u 0 x) : High u 0 (WC.ray v x 0) := by
  intro i j hij
  by_cases he : v i = v j
  · rw [lray h he,h' i j hij]
  exact RPar.blk_ray h _ _ he

set_option maxHeartbeats 3200000 in
lemma lmul (hx : High v 0 x) (hy : High v 0 y) : High v 0 (x*y) := by
  simpa only [zero_add] using hx.mul hy

set_option maxHeartbeats 3200000 in
lemma lrayMul (hx : High v 0 x) (hy : High v 0 y) :
    WC.ray v (x*y) 0 = WC.ray v x 0 * WC.ray v y 0 := by
  ext i j
  by_cases he : v i = v j
  · rw [lray (lmul hx hy) he, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy (v i) (v t) with h|h|h
    · rw [hx _ _ (sub_neg.mpr h),RPar.blk_ray hx i t h.ne,zero_mul,zero_mul]
    · rw [lray hx h,lray hy (h.symm.trans he)]
    rw [hy t j (by omega),RPar.blk_ray hy t j (by omega),mul_zero,mul_zero]
  exact (RPar.blk_ray (lmul hx hy) i j he).trans
    (RPar.blk_mul (RPar.blk_ray hx) (RPar.blk_ray hy) i j he).symm

set_option maxHeartbeats 3200000 in
lemma diagBlk (h : diag x) : block v x := fun i j e => h i j (fun a => e (congrArg v a))

set_option maxHeartbeats 3200000 in
lemma lpinLie {a : Lattice r} (hx : pin G w a x) : lie (mats G) x :=
  RPar.Roots.pinLie hx

set_option maxHeartbeats 3200000 in
lemma lirred (hi : irred (mats G)) (f g : MvPolynomial (Bi n) k) (hf : vanish G (f*g)) :
    vanish G f ∨ vanish G g := by
  have hh := irred_rational hi (fun _ h => (group G).det h) (rat_eval f) (rat_eval g)
  have hem (p : MvPolynomial (Bi n) k) :
      vanish G p ↔ ∀ x ∈ mats G, MvPolynomial.eval (coord x x⁻¹) p = 0 := by
    constructor
    · rintro h _ ⟨x,hx,rfl⟩
      rw [Matrix.inv_eq_right_inv x.val_inv]
      exact h _ hx
    intro h x hx
    rw [←Matrix.inv_eq_right_inv x.val_inv]
    exact h _ (mats_mem hx)
  rw [hem,hem]
  apply hh
  intro x hx
  rw [←map_mul]
  exact (hem _).mp hf _ hx


set_option maxHeartbeats 3200000 in
lemma lroot [IsAlgClosed k] (hG : model G w D) (c a : Lattice r) :
    root (leviGroup G (grade w c)) w a ↔ root G w a ∧ pairing a c = 0 := by
  constructor
  · rintro ⟨ha,x,hx⟩
    have hl := lpinLie hx
    rw [lmats] at hl
    obtain ⟨i,j,hne,he⟩ := RPar.Roots.pinEntry hx
    have hb : grade w c i = grade w c j := by
      by_contra hn
      exact hne (lie_zero_coord hl (fun g hg => hg.2 i j hn))
    refine ⟨⟨ha,x,hx.1,hx.2.1,fun f hf => hx.2.2 _ (fun g hg => hf _ hg.1)⟩,?_⟩
    rw [←he,pairing_sub]
    exact sub_eq_zero.mpr hb
  rintro ⟨⟨ha,x,hx⟩,he⟩
  refine ⟨ha,x,pin_of_lie ?_ hx.1 hx.2.1⟩
  rw [lmats]
  apply lie_levi (group G) hG.irreducible hG.isClosed (hG.grade_co c) (lpinLie hx)
  intro i j hn
  by_contra ht
  rw [←hx.2.1 i j ht,pairing_sub] at he
  exact hn (sub_eq_zero.mp he)

set_option maxHeartbeats 3200000 in
lemma lclosed (hG : model G w D) (v : Fin n → ℤ) (g : (M k n)ˣ)
    (h : ∀ f, vanish (leviGroup G v) f → MvPolynomial.eval (coord g.val g.inv) f = 0) :
    g ∈ leviGroup G v := by
  refine ⟨hG.2.1 _ (fun f hf => h _ (fun y hy => hf y hy.1)),?_⟩
  intro i j he
  have hh := h (MvPolynomial.X (true,i,j)) (fun y hy => by
    rw [MvPolynomial.eval_X]
    exact hy.2 i j he)
  rw [MvPolynomial.eval_X] at hh
  exact hh

set_option maxHeartbeats 3200000 in
lemma lrefl [IsAlgClosed k] (hG : model G w D) (c a b : Lattice r) :
    (a,b) ∈ D.filter (fun d => pairing d.1 c = 0) ↔
      root (leviGroup G (grade w c)) w a ∧ pairing a b = 2 ∧
      ∃ g ∈ leviGroup G (grade w c), ∀ t : Fin r → kˣ, g.val * tor w t * g.inv =
        tor w (fun i => t i / chi t a ^ b i) := by
  rw [Finset.mem_filter, hG.2.2.2.2.2.2, lroot hG]
  constructor
  · rintro ⟨⟨hr,hp,g,hg,he⟩,hz⟩
    refine ⟨⟨hr,hz⟩,hp,g,⟨hg,?_⟩,he⟩
    apply WY.Cycle.block_pt.mpr
    intro z
    have e := he (fun j => z ^ c j)
    change pairing a c = 0 at hz
    simp only [chi_pow,hz,zpow_zero,one_zpow,div_one,tor_pow] at e
    change g.val * pt (grade w c) z = pt (grade w c) z * g.val
    calc
      _ = g.val * pt (grade w c) z * (g.inv * g.val) := by rw [g.inv_val,mul_one]
      _ = _ := by rw [←mul_assoc,e]
  rintro ⟨⟨hr,hz⟩,hp,g,hg,he⟩
  exact ⟨⟨hr,hp,g,hg.1,he⟩,hz⟩


set_option maxHeartbeats 3200000 in
lemma lbruhat [IsAlgClosed k] (hG : model G w D) (hu : co (mats G) u)
    (hv : co (mats G) v) (hlt : ∀ i j, u i < u j → v i < v j) (a : leviGroup G u) :
    ∃ p q z : leviGroup G u, High v 0 p.val.val ∧ High v 0 q.val.val ∧
      normal (mats G) z.val.val ∧ a = p*z*q := by
  have h := group G
  obtain ⟨p,q,z,hp,hq,hpv,hqv,hz,he⟩ :=
    bruhat h hG.irreducible hG.isClosed hG.param hG.maximal hG.rank v hv _ (mats_mem a.property.1)
  have hpu : High u 0 p := fun i j hij => hpv i j (sub_neg.mpr (hlt i j (sub_neg.mp hij)))
  have hqu : High u 0 q := fun i j hij => hqv i j (sub_neg.mpr (hlt i j (sub_neg.mp hij)))
  have hzu : High u 0 z := by
    have hzu' := lmul (lmul (hpu.inv (h.group _ hp).1) (RPar.blk_high a.property.2))
      (hqu.inv (h.group _ hq).1)
    rw [he,←mul_assoc p⁻¹,Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hp),
      Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hq)] at hzu'
    exact hzu'
  have hzb := normal_hi_block h hu hz (hzu.minor_unit (h.group _ hz.1).1)
  have hep : WC.ray u p 0 ∈ mats (leviGroup G u) := by
    rw [lmats]
    exact ⟨ray_limit h hG.isClosed hu hp hpu,RPar.blk_ray hpu⟩
  have heq : WC.ray u q 0 ∈ mats (leviGroup G u) := by
    rw [lmats]
    exact ⟨ray_limit h hG.isClosed hu hq hqu,RPar.blk_ray hqu⟩
  have hez : z ∈ mats (leviGroup G u) := by rw [lmats]; exact ⟨hz.1,hzb⟩
  obtain ⟨p',hp',ep⟩ := hep
  obtain ⟨q',hq',eq⟩ := heq
  obtain ⟨z',hz',ez⟩ := hez
  refine ⟨⟨p',hp'⟩,⟨q',hq'⟩,⟨z',hz'⟩,?_,?_,?_,?_⟩
  · exact ep.symm ▸ lrayHigh hpu hpv
  · exact eq.symm ▸ lrayHigh hqu hqv
  · exact ez.symm ▸ hz
  apply Subtype.ext
  apply Units.ext
  change a.val.val = p'.val * z'.val * q'.val
  rw [ep,ez,eq,←RPar.ray_blk a.property.2,he,lrayMul (lmul hpu hzu) hqu,
    lrayMul hpu hzu,RPar.ray_blk hzb]

set_option maxHeartbeats 3200000 in
lemma lupper [Infinite k] (hG : model G w D) (hv : General (mats G) v)
    (hx : x ∈ mats G) (ht : High v 0 x) : upper v x := by
  intro i j hij he
  rcases he.eq_or_lt with h|h
  · rw [←lray ht h]
    exact (ray_diag (group G) hG.isClosed hG.param hG.maximal hv.1 hv.2 hx ht).2 _ _ hij
  exact ht _ _ (sub_neg.mpr h)

set_option maxHeartbeats 3200000 in
lemma lunip (hx : upper v x) (hn : (x-1)^n = 0) (i : Fin n) : x i i = 1 := by
  have hu : upper v (x-1) := fun a b hab h => by
    rw [Matrix.sub_apply,hx a b hab h, Matrix.one_apply_ne hab,sub_zero]
  have hp (m : ℕ) : upper v ((x-1)^m) ∧ ((x-1)^m) i i = (x i i - 1)^m := by
    induction m with
    | zero =>
      rw [pow_zero,pow_zero]
      exact ⟨fun a b hab _ => Matrix.one_apply_ne hab, Matrix.one_apply_eq _⟩
    | succ m ih =>
      rw [pow_succ,pow_succ]
      exact ⟨multiply_upper ih.1 hu,by rw [diag_mul_entry ih.1 hu,ih.2,Matrix.sub_apply,Matrix.one_apply_eq]⟩
  have e := (hp n).2
  rw [hn,Matrix.zero_apply] at e
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero e.symm)


set_option maxHeartbeats 3200000 in
lemma linv {a : leviGroup G u} (hx : High v 0 a.val.val) : High v 0 (a⁻¹).val.val := by
  change High v 0 a.val.inv
  rw [← Matrix.inv_eq_right_inv a.val.val_inv]
  exact hx.inv a.val.isUnit

set_option maxHeartbeats 3200000 in
lemma lnz [Infinite k] (hG : model G w D) (hv : General (mats G) v)
    {a : leviGroup G u} (hx : High v 0 a.val.val) (i : Fin n) : a.val.val i i ≠ 0 :=
  (diag_nz a.val (lupper hG hv (mats_mem a.property.1) hx)
    (lupper hG hv (mats_mem (a⁻¹).property.1) (linv (a:=a) hx)) i).1

set_option maxHeartbeats 3200000 in
lemma ldiag [Infinite k] (hG : model G w D) (hv : General (mats G) v)
    {p q s t t' m : leviGroup G u} (hp : High v 0 p.val.val) (hq : High v 0 q.val.val)
    (ht : diag t.val.val) (ht' : diag t'.val.val)
    (hs : s = q⁻¹*t*q) (he : m*s*p = p*t') (hn : (m.val.val-1)^n = 0) :
    t'.val.val = t.val.val := by
  have ht0 : High v 0 t.val.val := RPar.blk_high (diagBlk ht)
  have ht1 : High v 0 t'.val.val := RPar.blk_high (diagBlk ht')
  have hs0 : High v 0 s.val.val := by
    rw [hs]
    exact lmul (lmul (linv (a:=q) hq) ht0) hq
  have hm : High v 0 m.val.val := by
    have he' : m = p*t'*(s*p)⁻¹ := by rw [← he]; group
    rw [he']
    exact lmul (lmul hp ht1) (linv (a:=s*p) (lmul hs0 hp))
  have hu (a : leviGroup G u) (ha : High v 0 a.val.val) :=
    lupper hG hv (mats_mem a.property.1) ha
  have e1 : m.val.val * s.val.val * p.val.val = p.val.val * t'.val.val :=
    congrArg (fun a : leviGroup G u => a.val.val) he
  have e2 : q.val.val * s.val.val = t.val.val * q.val.val :=
    congrArg (fun a : leviGroup G u => a.val.val) (show q*s=t*q by rw [hs]; group)
  ext i j
  by_cases hij : i = j
  · subst j
    have e := congrArg (fun x : M k n => x i i) e1
    have f := congrArg (fun x : M k n => x i i) e2
    rw [diag_mul_entry (multiply_upper (hu m hm) (hu s hs0)) (hu p hp),
      diag_mul_entry (hu m hm) (hu s hs0),diag_mul_entry (hu p hp) (hu t' ht1),
      lunip (hu m hm) hn,one_mul,mul_comm] at e
    rw [diag_mul_entry (hu q hq) (hu s hs0),diag_mul_entry (hu t ht0) (hu q hq),mul_comm] at f
    exact (mul_left_cancel₀ (lnz hG hv (a:=p) hp i) e.symm).trans
      (mul_right_cancel₀ (lnz hG hv (a:=q) hq i) f)
  rw [ht' i j hij,ht i j hij]

set_option maxHeartbeats 3200000 in
lemma lupper_comm [IsAlgClosed k] (hG : model G w D) (hu : co (mats G) u)
    (hv : General (mats G) v) (hlt : ∀ i j, u i < u j → v i < v j)
    (a : leviGroup G u)
    (hn : ∀ s : leviGroup G u, ((a*s*a⁻¹*s⁻¹).val.val-1)^n = 0) :
    upper v a.val.val := by
  obtain ⟨p,q,z,hp,hq,hz,he⟩ := lbruhat hG hu hv.1 hlt a
  have hzd : diag z.val.val := by
    apply (show (∀ t, T (mats G) t → Commute z.val.val t) → diag z.val.val from
      fun h => (hG.maximal _ hz.1 h).2)
    rintro _ ⟨⟨t,ht,rfl⟩,hd⟩
    let t₀ : leviGroup G u := ⟨t,ht,diagBlk hd⟩
    let t' := z*t₀*z⁻¹
    let s := q⁻¹*t₀*q
    let m := a*s*a⁻¹*s⁻¹
    have ht' : diag t'.val.val := by
      change diag (z.val.val*t.val*z.val.inv)
      rw [←Matrix.inv_eq_right_inv z.val.val_inv]
      exact (hz.2.1 _ ⟨mats_mem ht,hd⟩).2
    have hem : m*s*p = p*t' := by
      dsimp only [m,s,t']
      rw [he]
      group
    have e := ldiag hG hv (p:=p) (q:=q) (s:=s) (t:=t₀) (t':=t') (m:=m)
      hp hq hd ht' rfl hem (hn s)
    change z.val.val*t.val*z.val.inv = t.val at e
    change z.val.val*t.val = t.val*z.val.val
    calc
      _ = z.val.val*t.val*(z.val.inv*z.val.val) := by rw [z.val.inv_val,mul_one]
      _ = _ := by rw [←mul_assoc,e]
  apply lupper hG hv (mats_mem a.property.1)
  rw [he]
  exact lmul (lmul hp (RPar.blk_high (diagBlk hzd))) hq


set_option maxHeartbeats 3200000 in
lemma levi_neg : leviGroup G (-u) = leviGroup G u := by
  ext a
  change (a∈G ∧ block (-u) a.val) ↔ (a∈G ∧ block u a.val)
  simp only [block,Pi.neg_apply,ne_eq,neg_inj]

set_option maxHeartbeats 3200000 in
lemma lred [IsAlgClosed k] (hG : model G w D) (hu : co (mats G) u)
    (N : Subgroup (leviGroup G u)) (hn : N.Normal)
    (hp : ∀ a ∈ N, (a.val.val-1)^n = 0) : N = ⊥ := by
  obtain ⟨v,hv,hlt⟩ := refine_order (group G) hu
  apply (Subgroup.eq_bot_iff_forall N).mpr
  intro a ha
  have hn' (s : leviGroup G u) : ((a*s*a⁻¹*s⁻¹).val.val-1)^n = 0 := by
    apply hp
    rw [mul_assoc a s, mul_assoc a]
    exact N.mul_mem ha (hn.conj_mem _ (N.inv_mem ha) s)
  have ht := lupper_comm hG hu hv hlt a hn'
  have hlt' : ∀ i j, (-u) i < (-u) j → (-v) i < (-v) j := by
    intro i j hij
    exact neg_lt_neg (hlt j i (neg_lt_neg_iff.mp hij))
  have h' := lupper_comm hG ((group G).co_neg hu) (general_neg (group G) hv) hlt'
  rw [levi_neg] at h'
  have ht' := h' a hn'
  apply Subtype.ext
  apply Units.ext
  change a.val.val = 1
  ext i j
  by_cases hij : i = j
  · subst j
    rw [lunip ht (hp a ha),Matrix.one_apply_eq]
  rw [Matrix.one_apply_ne hij]
  rcases le_total (v i) (v j) with h|h
  · exact ht i j hij h
  exact ht' i j hij (neg_le_neg h)

set_option maxHeartbeats 3200000 in
lemma levi_model [IsAlgClosed k] (hG : model G w D) (c : Lattice r) :
    model (leviGroup G (grade w c)) w (D.filter fun d => pairing d.1 c = 0) := by
  refine ⟨lirred ?_,lclosed hG _,lred hG (hG.grade_co c),hG.2.2.2.1,?_,?_,lrefl hG c⟩
  · rw [lmats]
    exact RPar.irr_block (group G) hG.irreducible hG.isClosed (hG.grade_co c)
  · intro t
    obtain ⟨g,hg,e⟩ := hG.2.2.2.2.1 t
    exact ⟨g,⟨hg,e.symm ▸ diagBlk (tor_diag w t)⟩,e⟩
  exact fun g hg h => hG.2.2.2.2.2.1 g hg.1 h

end NEl
end


noncomputable section
namespace NEl
open SatakeData LiuWeyl LiuWeyl.WG LiuWeyl.WY
variable {k l Γ : Type} [Field k] [Field l] [Group Γ] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {h b b' : Lattice r}

set_option maxHeartbeats 3200000 in
lemma levi_dual [IsAlgClosed k] [IsAlgClosed l] (hG : model G w D)
    (hL : model L u (D.image Prod.swap)) (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g i j, pairing (w (σ g i)) (u (τ g j)) = pairing (w i) (u j))
    (hb : ∀ g i, grade u b (τ g i) = grade u b i)
    (hd : ∀ d ∈ D, 0 < pairing d.1 h → 0 ≤ pairing d.2 b) :
    let c := dualHeight u b
    let D₀ := D.filter fun d => pairing b d.2 = 0
    (∀ g i, grade w c (σ g i) = grade w c i) ∧
    (∀ d ∈ D.filter (fun d => 0 < pairing d.1 h), 0 ≤ pairing d.1 c ∧ 0 ≤ pairing b d.2) ∧
    (∀ d ∈ D, pairing d.1 c = 0 ↔ pairing b d.2 = 0) ∧
    model (leviGroup G (grade w c)) w D₀ ∧
    model (leviGroup L (grade u b)) u (D₀.image Prod.swap) := by
  intro c D₀
  have hs (d) (hd : d ∈ D) : Prod.swap d ∈ D.image Prod.swap := Finset.mem_image_of_mem _ hd
  have he (d) (hh : d ∈ D) : pairing d.1 c = 0 ↔ pairing b d.2 = 0 := by
    rw [pair_flip b]
    exact hL.gram_zero b (hs _ hh)
  refine ⟨fun g => grade_dualHeight u w b (τ g) (σ g)
    (fun i j => (pair_flip _ _).trans ((hp g j i).trans (pair_flip _ _))) (hb g),?_,he,?_,?_⟩
  · intro d hh
    obtain ⟨hD,hpos⟩ := Finset.mem_filter.mp hh
    have hx := hd _ hD hpos
    rw [pair_flip b]
    refine ⟨?_,hx⟩
    rcases hx.eq_or_lt with hx|hx
    · exact le_of_eq ((hL.gram_zero b (hs _ hD)).mpr hx.symm).symm
    exact ((hL.gram_pos b (hs _ hD)).mpr hx).le
  · have e : D₀ = D.filter (fun d => pairing d.1 c = 0) :=
      Finset.filter_congr (fun d hh => (he d hh).symm)
    rw [e]
    exact levi_model hG c
  · have e : D₀.image Prod.swap =
        (D.image Prod.swap).filter (fun d => pairing d.1 b = 0) := by
      ext d
      constructor
      · intro hh
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hh
        obtain ⟨hD,hz⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨hs _ hD,(pair_flip e.2 b).trans hz⟩
      intro hh
      obtain ⟨hd,hz⟩ := Finset.mem_filter.mp hh
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,(pair_flip b e.2).trans hz⟩,rfl⟩
    rw [e]
    exact levi_model hL b

set_option maxHeartbeats 3200000 in
lemma pair_comb (x b b' : Lattice r) (M : ℤ) :
    pairing x (M • b + b') = M * pairing x b + pairing x b' := by
  simp only [pairing,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  exact congrArg (· + ∑ i, x i * b' i) (Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _))

set_option maxHeartbeats 3200000 in
lemma big_pair {x y M : ℤ} (hy : |y| < M) :
    (M*x+y=0 ↔ x=0 ∧ y=0) ∧ (0 < x → 0 < M*x+y) := by
  have hm : 0 ≤ M := le_trans (abs_nonneg _) hy.le
  obtain ⟨h1,h2⟩ := abs_lt.mp hy
  have hp (hx : 0 < x) : 0 < M*x+y := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) hm
    rw [mul_one] at this
    omega
  refine ⟨⟨?_,?_⟩,hp⟩
  · intro he
    have hx : x = 0 := by
      rcases lt_trichotomy x 0 with h|h|h
      · have := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) hm
        rw [mul_neg_one] at this
        omega
      · exact h
      exact (hp h).ne' he |>.elim
    rw [hx,mul_zero,zero_add] at he
    exact ⟨hx,he⟩
  rintro ⟨rfl,rfl⟩
  simp


set_option maxHeartbeats 3200000 in
lemma doubleLevi (τ : Γ →* Equiv.Perm (Fin n)) (L : Subgroup (M k n)ˣ)
    (hb : ∀ g i, grade u b (τ g i) = grade u b i)
    (hb' : ∀ g i, grade u b' (τ g i) = grade u b' i)
    (hd : ∀ d ∈ D, 0 < pairing d.1 h → 0 ≤ pairing d.2 b)
    (hd' : ∀ d ∈ D, pairing d.2 b = 0 → 0 < pairing d.1 h → 0 ≤ pairing d.2 b') :
    ∃ B : Lattice r, (∀ g i, grade u B (τ g i) = grade u B i) ∧
      (∀ d ∈ D, 0 < pairing d.1 h → 0 ≤ pairing d.2 B) ∧
      (∀ d ∈ D, pairing d.2 B = 0 ↔ pairing d.2 b = 0 ∧ pairing d.2 b' = 0) ∧
      leviGroup L (grade u B) = leviGroup (leviGroup L (grade u b)) (grade u b') := by
  let S := D.image Prod.snd ∪ Finset.univ.image (fun p : Fin n × Fin n => u p.1 - u p.2)
  let M : ℤ := (∑ x ∈ S, |pairing x b'|) + 1
  let B := M • b + b'
  have hM (x) (hx : x ∈ S) : |pairing x b'| < M :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun y => |pairing y b'|)
      (fun _ _ => abs_nonneg _) hx) (lt_add_one _)
  have hs (d) (hD : d ∈ D) : d.2 ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.snd hD)
  have he (x) (hx : x ∈ S) :
      pairing x B = 0 ↔ pairing x b = 0 ∧ pairing x b' = 0 := by
    rw [pair_comb]
    exact (big_pair (hM x hx)).1
  have heq (i j) : grade u B i = grade u B j ↔
      grade u b i = grade u b j ∧ grade u b' i = grade u b' j := by
    have e := he (u i - u j) (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_univ _,rfl⟩))
    simp only [pairing_sub,sub_eq_zero] at e
    exact e
  refine ⟨B,fun g i => (heq _ _).mpr ⟨hb _ _,hb' _ _⟩,?_,fun d hD => he _ (hs d hD),?_⟩
  · intro d hD hp
    rw [pair_comb]
    rcases (hd _ hD hp).eq_or_lt with hz|hz
    · rw [←hz,mul_zero,zero_add]
      exact hd' _ hD hz.symm hp
    exact ((big_pair (hM _ (hs _ hD))).2 hz).le
  ext a
  change (a ∈ L ∧ block (grade u B) a.val) ↔
    (a ∈ L ∧ block (grade u b) a.val) ∧ block (grade u b') a.val
  constructor
  · rintro ⟨ha,hx⟩
    exact ⟨⟨ha,fun i j h => hx i j (fun e => h ((heq i j).mp e).1)⟩,
      fun i j h => hx i j (fun e => h ((heq i j).mp e).2)⟩
  rintro ⟨⟨ha,hx⟩,hy⟩
  refine ⟨ha,fun i j h => ?_⟩
  by_cases hi : grade u b i = grade u b j
  · exact hy i j (fun e => h ((heq i j).mpr ⟨hi,e⟩))
  exact hx _ _ hi
end NEl
end

noncomputable section
namespace NEl
open TupleDer SatakeData
variable {k : Type} [Field k] {n r : ℕ} {L E : Subgroup (M k n)ˣ}

set_option maxHeartbeats 3200000 in
lemma finite_extension [CharZero k] [IsAlgClosed k] {W : Type} [Group W]
    (T : W →* (M k n)ˣ) (d : W →* Equiv.Perm (Fin n))
    (spl : ∀ Y : Submodule k (Fin n → k),
      (∀ g, d g=1 → ∀ x ∈ Y, (T g).val.mulVec x ∈ Y) →
      ∃ Y', (∀ g, d g=1 → ∀ x ∈ Y', (T g).val.mulVec x ∈ Y') ∧ IsCompl Y Y') :
    Split T.range := by
  classical
  intro Y hY
  have h (g : W) := hY (T g) (Set.mem_range_self g)
  obtain ⟨Z,hZ,hc⟩ := spl Y (fun g _ => h g)
  let P := LinearMap.toMatrix' (Y.projection Z hc)
  have pm (x : Fin n → k) : P.mulVec x ∈ Y := by
    unfold P
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_mem hc _
  have px (x : Fin n → k) (hx : x ∈ Y) : P.mulVec x = x := by
    unfold P
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_left hc ⟨x,hx⟩
  have pz (x : Fin n → k) (hx : x ∈ Z) : P.mulVec x = 0 := by
    unfold P
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_right hc ⟨x,hx⟩
  have stable (g : W) (hg : d g = 1) : TwW.cj (T g) P = P := by
    have e : (T g).val * P = P * (T g).val := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      rw [Matrix.toLin'_apply,Matrix.toLin'_apply,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      have hz : x - P.mulVec x ∈ Z := by
        unfold P
        rw [LinearMap.toMatrix'_mulVec]
        exact Submodule.sub_projection_mem hc x
      have hh := pz _ (hZ g hg _ hz)
      rw [Matrix.mulVec_sub,Matrix.mulVec_sub,px _ (h g _ (pm x))] at hh
      exact (sub_eq_zero.mp hh).symm
    rw [TwW.cj,e,mul_assoc,(T g).val_inv,mul_one]
  let v (y : d.range) := TwW.cj (T (Classical.choose y.property)) P
  have orbit : (Set.range fun g : T.range => g.val.val * P * (↑(g.val⁻¹) : M k n)).Finite := by
    apply (Set.finite_range v).subset
    rintro _ ⟨⟨_,g,rfl⟩,rfl⟩
    let y : d.range := ⟨d g,Set.mem_range_self g⟩
    let z := Classical.choose y.property
    have he : d z = d g := Classical.choose_spec y.property
    have hx := stable (z⁻¹*g) (by rw [map_mul,map_inv,he,inv_mul_cancel])
    refine ⟨y,?_⟩
    change TwW.cj (T z) P = TwW.cj (T g) P
    calc
      _ = TwW.cj (T z) (TwW.cj (T (z⁻¹*g)) P) := congrArg _ hx.symm
      _ = _ := by rw [←TwW.cjc,←map_mul,mul_inv_cancel_left]
  obtain ⟨Q,qm,qx,hq⟩ := AscOrbit.average T.range Y
    (fun g => hY _ g.property) P pm px orbit
  let f := (Matrix.toLin' Q).codRestrict Y qm
  have hf (x : Y) : f x = x := Subtype.ext (qx x x.property)
  refine ⟨LinearMap.ker f,?_,LinearMap.isCompl_of_proj hf⟩
  intro g hg x hx
  have hz : Q.mulVec x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change Q.mulVec (g.val.mulVec x) = 0
  rw [Matrix.mulVec_mulVec,show Q * g.val = _ from hq ⟨g,hg⟩,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
end NEl
end
noncomputable section
namespace NEl
open LB4 Field IntermediateField LB4Liuxiv Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]


set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 2400000 in
lemma place (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] :
    Nonempty (LB4.Place F) := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  let : Algebra (ZMod p) F := ZMod.algebra _ _
  let K := algebraicClosure (ZMod p) F
  let y := algebraMap (RatFunc (ZMod p)) F RatFunc.X
  have hy : Transcendental (ZMod p) y :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) F).injective).mpr
      RatFunc.transcendental_X
  have hff : FunctionField (ZMod p) F := inferInstance
  have hk : Finite K := by
    let : Algebra (Polynomial (ZMod p)) (Polynomial K) := Polynomial.algebra _ _
    let : Algebra (Polynomial (ZMod p)) F := (Polynomial.aeval (R:=ZMod p) y).toRingHom.toAlgebra
    let : Algebra (Polynomial K) F := (Polynomial.aeval (R:=K) y).toRingHom.toAlgebra
    have : FaithfulSMul (Polynomial (ZMod p)) F :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hy)
    have : FaithfulSMul (Polynomial K) F :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hy.algebraicClosure)
    have : IsScalarTower (Polynomial (ZMod p)) (Polynomial K) F := by
      apply IsScalarTower.of_algebraMap_eq
      intro a
      exact Polynomial.aeval_eq_aeval_map (φ:=algebraMap (ZMod p) K) rfl a y
    have ext : RatFunc.liftAlgebra (ZMod p) F = (inferInstance : Algebra (RatFunc (ZMod p)) F) := by
      apply Algebra.algebra_ext
      intro t
      have hh : IsFractionRing.lift (FaithfulSMul.algebraMap_injective (Polynomial (ZMod p)) F) =
          algebraMap (RatFunc (ZMod p)) F := by
        apply IsFractionRing.lift_unique
        intro a
        change algebraMap (RatFunc (ZMod p)) F _ = Polynomial.aeval y a
        rw [←RatFunc.aeval_X_left_eq_algebraMap]
        exact Polynomial.map_aeval_eq_aeval_map (φ:=RingHom.id (ZMod p))
          (ψ:=algebraMap (RatFunc (ZMod p)) F) (Subsingleton.elim _ _) a RatFunc.X |>.trans
            (by rw [Polynomial.map_id])
      exact DFunLike.congr_fun hh t
    have hff' : @FunctionField (ZMod p) F _ _ (RatFunc.liftAlgebra (ZMod p) F) := by
      rw [ext]
      exact hff
    have : FiniteDimensional (ZMod p) K :=
      @FunctionField.finiteDimensional_of_constantExtension (ZMod p) F _ _ _ _ hff' K _ _ _ _ _ _
    exact Module.finite_of_finite (ZMod p)
  let E := IntermediateField.adjoin K ({y} : Set F)
  let D := IntermediateField.adjoin (ZMod p) ({y} : Set F)
  have : FiniteDimensional D F := FunctionField.finiteDimensional_of_adjoin_transcendental hy
  have he : FiniteDimensional E F := by
    have ht' : D ≤ E.restrictScalars (ZMod p) :=
      adjoin_le_iff.mpr (fun _ h => subset_adjoin _ _ h)
    let : Algebra D E := ((inclusion ht').toRingHom : D →+* E).toAlgebra
    have : IsScalarTower D E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Module.Finite.of_restrictScalars_finite D _ _
  let e : RatFunc K ≃ₐ[K] E := RatFunc.algEquivOfTranscendental y hy.algebraicClosure
  let : Algebra (RatFunc K) F := (E.val.comp e.toAlgHom).toRingHom.toAlgebra
  have htower : IsScalarTower K (RatFunc K) F := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact (congrArg Subtype.val (e.commutes a)).symm
  have hf : FunctionField K F := by
    have hs (a : E) (y : F) : e.symm a • y = a • y := by
      rw [Algebra.smul_def,Algebra.smul_def]
      change (e (e.symm a)).val * y = a.val * y
      rw [e.apply_symm_apply]
    exact ((Module.finBasis E F).mapCoeffs e.symm.toRingEquiv hs).finiteDimensional_of_finite
  have hglobal : IsGlobalFunctionField K F := by
    refine ⟨hk,htower,hf,fun z hz => ?_⟩
    apply IntermediateField.mem_bot.mp
    rw [← algebraicClosure.algebraicClosure_eq_bot (ZMod p) F]
    exact mem_algebraicClosure_iff.mpr hz
  exact (LB4Liuxiv.nonempty_place hglobal).map (placeMap hglobal)
set_option maxHeartbeats 850000 in
lemma denseW {n : ℕ} (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (τ : Aut F →* Equiv.Perm (Fin n)) (ho : IsOpen (τ.ker : Set (Aut F)))
    {V : Place F → ValuationSubring (AlgebraicClosure F)} (hv : ∀ v, Above v (V v)) (g : Aut F) :
    ∃ z ∈ Weil p F, τ z = τ g := by
  classical
  let := compact_aut F
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  obtain ⟨v⟩ := place p F
  obtain ⟨u,hu,_⟩ := (frob_at (p:=p) v (V v) (hv v)).1
  obtain ⟨hdeg,fw⟩ := local_forward (p:=p) v (hv v) u hu
  let s := u.val ^ orderOf (τ u.val)
  have hs : τ s = 1 := by rw [show s = u.val ^ orderOf (τ u.val) from rfl,map_pow,pow_orderOf_eq_one]
  let d := fdeg p v * orderOf (τ u.val)
  have hd : 0 < d := mul_pos hdeg (orderOf_pos _)
  have fwd : Forward p s⁻¹ d := by
    unfold s
    rw [←inv_pow]
    exact forward_power _ fw _
  let X := {x : AlgebraicClosure F // IsConst p x}
  let S (x : X) : Set (Fin d × Aut F) :=
    {a | τ a.2 = τ g ∧ a.2 x.val = x.val ^ (p ^ a.1.val)}
  have hc (x : X) : IsClosed (S x) := by
    apply isClosed_of_closure_subset
    intro a ha
    have e1 : ∀ᶠ b : Fin d × Aut F in 𝓝 a, b.1 = a.1 :=
      (continuous_fst.tendsto a).eventually (show ∀ᶠ i : Fin d in 𝓝 a.1, i = a.1 by simp)
    have e2 := (continuous_snd.tendsto a).eventually (ev_agree a.2 x.val)
    have e3 : ∀ᶠ b : Fin d × Aut F in 𝓝 a, τ b.2 = τ a.2 := by
      have ht := ho.preimage (continuous_snd.mul continuous_const :
        Continuous fun t : Fin d × Aut F => t.2 * a.2⁻¹)
      filter_upwards [ht.mem_nhds (x:=a) (by simp)] with b hb
      change τ (b.2 * a.2⁻¹) = 1 at hb
      rwa [map_mul,map_inv,mul_inv_eq_one] at hb
    obtain ⟨b,⟨bn,be⟩,eb,ex,ey⟩ :=
      ((mem_closure_iff_frequently.mp ha).and_eventually (e1.and (e2.and e3))).exists
    rw [ey] at bn
    rw [eb,ex] at be
    exact ⟨bn,be⟩
  have hf (T : Finset X) : (⋂ x ∈ T, S x).Nonempty := by
    let B := T.image Subtype.val
    obtain ⟨m,hm⟩ := finite_frob (p := p) g (S := (B : Set (AlgebraicClosure F))) (by
      intro x hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact z.property)
    let j := m / d
    let i : Fin d := ⟨m % d,Nat.mod_lt _ hd⟩
    refine ⟨(i,s^j*g),Set.mem_iInter₂.mpr fun x hx => ⟨?_,?_⟩⟩
    · change τ (s^j*g) = τ g
      rw [map_mul,map_pow,hs,one_pow,one_mul]
    change (s^j) (g x.val) = x.val ^ (p ^ (m % d))
    apply ((s^j)⁻¹).injective
    have h1 := forward_power _ fwd j
    rw [inv_pow] at h1
    rw [map_pow,h1 _ x.property,← pow_mul x.val,← pow_add,Nat.add_comm,Nat.mod_add_div]
    exact ((s^j).symm_apply_apply _).trans (hm _ (Finset.mem_image_of_mem _ hx))
  obtain ⟨⟨i,t⟩,ht⟩ := CompactSpace.iInter_nonempty hc hf
  have he (x : X) := Set.mem_iInter.mp ht x
  exact ⟨t,⟨i.val,Or.inl (fun x hx => (he ⟨x,hx⟩).2)⟩,(he ⟨1,1,by decide,one_pow _⟩).1⟩
end NEl
end
noncomputable section
namespace NEl
open LB4 TupleDer
variable {k : Type} [Field k] {n : ℕ} {L E : Subgroup (M k n)ˣ}

def W (p : ℕ) (F : Type) [Field F] : Subgroup (Aut F) where
  carrier := Weil p F
  one_mem' := geometric_in_weil (geom_one F p)
  mul_mem' := weil_mul
  inv_mem' := weil_inv

def act {Γ : Type} [Group Γ] (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : M k n) :=
   Matrix.of fun i j => x (τ g⁻¹ i) (τ g⁻¹ j)

set_option maxHeartbeats 3200000 in
lemma act_eq {Γ : Type} [Group Γ] (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : M k n) :
   act τ g x = TwW.cj (perm k (τ g)) x := (TJ.permAct τ g x).symm

set_option maxHeartbeats 3200000 in
lemma comm_iff [CharZero k] [IsAlgClosed k] {Γ : Type} [Group Γ]
    (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : M k n) (y : (M k n)ˣ) :
    x * (y * perm k (τ g)).val = (y * perm k (τ g)).val * x ↔
    x * y.val = y.val * act τ g x := by
  rw [act_eq,TwW.rmP,Units.val_mul,←mul_assoc x]

set_option maxHeartbeats 3200000 in
lemma ellipticOf [CharZero k] [IsAlgClosed k] (p : ℕ) {F : Type} [Field F]
    (τ : Aut F →* Equiv.Perm (Fin n)) (ρ : Aut F → L)
    (ht : ∀ g, ∃ z ∈ Weil p F, τ z = τ g)
    (here : ∀ x, x ∈ E ↔ ∃ g ∈ Weil p F, x = (ρ g).val * perm k (τ g))
    (hr : ∃ R:Finset L, ∀ x:L, Fixed E x.val.val → ∃ y∈R,x*y⁻¹∈Subgroup.center L) :
    ∃ R : Finset L, ∀ x : L, (∀ g ∈ Weil p F, x.val.val * (ρ g).val.val =
       (ρ g).val.val * act τ g x.val.val) →
       ∃ y ∈ R, x*y⁻¹ ∈ Subgroup.center L ∧ ∀ g, act τ g (x*y⁻¹).val.val = (x*y⁻¹).val.val := by
  classical
  obtain ⟨R,hR⟩ := hr
  let Q := fun x y : L => Fixed E x.val.val ∧ x*y⁻¹ ∈ Subgroup.center L
  let pick := fun y : L => if h : ∃ x, Q x y then Classical.choose h else 1
  refine ⟨R.image pick,?_⟩
  intro x hx
  have xf : Fixed E x.val.val := by
    intro z hz
    obtain ⟨g,hg,rfl⟩ := (here z).mp hz
    exact (comm_iff τ g x.val.val (ρ g).val).mpr (hx _ hg)
  obtain ⟨y,hy,xy⟩ := hR x xf
  have ex : ∃ x, Q x y := ⟨x,xf,xy⟩
  have ey : Q (pick y) y := by
    rw [show pick y = _ from dite_eq_left ex]
    exact Classical.choose_spec ex
  let a := x*(pick y)⁻¹
  have ac : a ∈ Subgroup.center L := by
    have hc := (Subgroup.center L).mul_mem xy ((Subgroup.center L).inv_mem ey.2)
    simpa only [mul_inv_rev,inv_inv,←mul_assoc,inv_mul_cancel_right] using hc
  have af : Fixed E a.val.val := by
    have ab := (Subgroup.centralizer (E : Set (M k n)ˣ)).mul_mem
      (show x.val ∈ Subgroup.centralizer (E : Set (M k n)ˣ) from
        fun u hu => Units.ext (xf _ hu).symm)
      ((Subgroup.centralizer _).inv_mem (show (pick y).val ∈ Subgroup.centralizer (E : Set (M k n)ˣ) from
        fun u hu => Units.ext (ey.1 _ hu).symm))
    exact fun u hu => congrArg Units.val (ab u hu).symm
  refine ⟨pick y,Finset.mem_image_of_mem _ hy,ac,?_⟩
  intro g
  obtain ⟨s,hs,eq⟩ := ht g
  have he := (comm_iff τ s a.val.val (ρ s).val).mp
    (af _ ((here _).mpr ⟨s,hs,rfl⟩))
  have eq' := congrArg (fun b : L => b.val.val) (Subgroup.mem_center_iff.mp ac (ρ s))
  change (ρ s).val.val * a.val.val = a.val.val * (ρ s).val.val at eq'
  change act τ g a.val.val = a.val.val
  rw [act_eq,←eq,←act_eq]
  have h := congrArg (fun X : M k n => (ρ s).val.inv * X) (eq'.trans he).symm
  simpa only [←mul_assoc,(ρ s).val.inv_val,one_mul] using h

set_option maxHeartbeats 1200000 in
lemma mkE [CharZero k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {V : Place F → ValuationSubring (AlgebraicClosure F)} (hv : ∀ v, Above v (V v))
    (σ τ : Aut F →* Equiv.Perm (Fin n)) (ρ : Aut F → L)
    (ho : IsOpen (σ.ker : Set (Aut F))) (hk : ∀ g, σ g = 1 ↔ τ g = 1)
    (co : ∀ g ∈ Weil p F, ∀ a ∈ Weil p F, (ρ (g*a)).val.val=(ρ g).val.val * act τ g (ρ a).val.val)
    (spl : ∀ Y : Submodule k (Fin n → k),
      (∀ g ∈ Weil p F, σ g=1 → ∀ x ∈ Y, (ρ g).val.val.mulVec x ∈ Y) →
      ∃ Y', (∀ g ∈ Weil p F, σ g=1 → ∀ x ∈ Y', (ρ g).val.val.mulVec x ∈ Y') ∧ IsCompl Y Y')
    (hne : ¬ ∃ R : Finset L, ∀ x : L, (∀ g ∈ Weil p F, x.val.val * (ρ g).val.val =
       (ρ g).val.val * act τ g x.val.val) →
       ∃ y ∈ R, x*y⁻¹ ∈ Subgroup.center L ∧ ∀ g, act τ g (x*y⁻¹).val.val = (x*y⁻¹).val.val) :
    ∃ E : Subgroup (M k n)ˣ, Split E ∧
      (∀ x, x ∈ E ↔ ∃ g ∈ Weil p F, x = (ρ g).val * perm k (τ g)) ∧
      (∀ g, ∃ z ∈ Weil p F, τ z = τ g) ∧
      (¬ ∃ R:Finset L, ∀ x:L, Fixed E x.val.val → ∃ y∈R,x*y⁻¹∈Subgroup.center L) := by
  classical
  let w := W p F
  let T₀ : w → (M k n)ˣ := fun g => (ρ g.val).val * perm k (τ g.val)
  have hm (g h : w) : T₀ (g*h) = T₀ g * T₀ h := by
    apply Units.ext
    exact (TwW.coc (TJ.perm k τ) g.val h.val _ _ _).mp
      ((co g.val g.property h.val h.property).trans (by rw [act_eq];rfl))
  let T := MonoidHom.mk' T₀ hm
  have tr (g : w) : T g = (ρ g.val).val * perm k (τ g.val) := rfl
  have ker (g : w) (hg : σ g.val = 1) : (T g).val = (ρ g.val).val.val := by
    have e : perm k (τ g.val) = 1 := TwW.perOne τ g.val ((hk _).mp hg)
    rw [tr,e,mul_one]
  have here (x : (M k n)ˣ) : x ∈ T.range ↔ ∃ g ∈ Weil p F, x = (ρ g).val * perm k (τ g) := by
    exact ⟨fun ⟨u,hu⟩ => ⟨u.val,u.property,hu.symm⟩,fun ⟨g,h,gx⟩ => ⟨⟨g,h⟩,gx.symm⟩⟩
  have hop : IsOpen (τ.ker : Set (Aut F)) := by
    rwa [show τ.ker = σ.ker from SetLike.ext fun g => (hk g).symm]
  refine ⟨T.range,finite_extension T (σ.comp w.subtype) ?_,here,denseW p τ hop hv,?_⟩
  · intro Y hY
    obtain ⟨Z,hZ,hc⟩ := spl Y (fun g hg he => by
      rw [←ker ⟨g,hg⟩ he]
      exact hY ⟨g,hg⟩ he)
    exact ⟨Z,fun g he => by rw [ker g he]; exact hZ _ g.property he,hc⟩
  · exact fun R => hne (ellipticOf p τ ρ (denseW p τ hop hv) here R)

set_option maxHeartbeats 850000 in
lemma back [CharZero k] [IsAlgClosed k] (p : ℕ) {F : Type} [Field F] {L₀ : Subgroup (M k n)ˣ}
    {a : (M k n)ˣ} (τ : Aut F →* Equiv.Perm (Fin n)) (ρ : Aut F → L)
    (ht : ∀ g, ∃ z ∈ Weil p F, τ z = τ g)
    (ha : a ∈ L)
    (hn : ∀ g, ∀ x∈L, ∃ y∈L, y.val=act τ g x.val)
    (he : ∀ x, x ∈ E ↔ ∃ g ∈ Weil p F, x = (ρ g).val * perm k (τ g))
    (hb : ∀ g l, l∈L → l*perm k (τ g) ∈ (E.map (MulAut.conj a).toMonoidHom) → l∈L₀)
    (hr : ∃ R:Finset L₀, ∀ x:L₀, Fixed (E.map (MulAut.conj a).toMonoidHom) x.val.val →
      ∃ y∈R,x*y⁻¹∈Subgroup.center L₀) :
    ∃ ψ : Aut F → L₀, (∀ g∈Weil p F, (ψ g).val.val=a.val * (ρ g).val.val * act τ g a.inv) ∧
    ∃ R : Finset L₀, ∀ x : L₀, (∀ g ∈ Weil p F, x.val.val * (ψ g).val.val =
       (ψ g).val.val * act τ g x.val.val) →
       ∃ y ∈ R, x*y⁻¹ ∈ Subgroup.center L₀ ∧ ∀ g, act τ g (x*y⁻¹).val.val = (x*y⁻¹).val.val := by
  classical
  let C := (MulAut.conj a).toMonoidHom
  have ex (g : Aut F) : ∃ x : L₀, g ∈ Weil p F →
      x.val * perm k (τ g) = C ((ρ g).val * perm k (τ g)) := by
    by_cases hg : g ∈ Weil p F
    · obtain ⟨y,hy,ey⟩ := hn g _ (L.inv_mem ha)
      let z := a * (ρ g).val * y
      have eq : z * perm k (τ g) = C ((ρ g).val * perm k (τ g)) := by
        apply Units.ext
        change ((a * (ρ g).val * y) * perm k (τ g)).val = (a * ((ρ g).val * perm k (τ g)) * a⁻¹).val
        simp only [Units.val_mul,ey,act_eq,TwW.cj,←mul_assoc]
        rw [mul_assoc _ (perm k (τ g)).inv _,(perm k (τ g)).inv_val,mul_one]
      exact ⟨⟨z,hb g z (L.mul_mem (L.mul_mem ha (ρ g).property) hy)
        ⟨_,(he _).mpr ⟨g,hg,rfl⟩,eq.symm⟩⟩,fun _ => eq⟩
    · exact ⟨1,fun h => False.elim (hg h)⟩
  choose ψ hψ using ex
  refine ⟨ψ,?_,ellipticOf p τ ψ ht ?_ hr⟩
  · intro g hg
    rw [act_eq,TwW.rmP]
    have e := congrArg Units.val (hψ g hg)
    change (ψ g).val.val * (perm k (τ g)).val = (a * ((ρ g).val * perm k (τ g)) * a⁻¹).val at e
    simp only [Units.val_mul,←mul_assoc] at e
    exact e
  · intro x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨g,hg,rfl⟩ := (he _).mp hz
      exact ⟨g,hg,(hψ g hg).symm⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨_,(he _).mpr ⟨g,hg,rfl⟩,(hψ g hg).symm⟩
end NEl
end

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData
variable {k B Γ : Type} [Field k] [Field B] [Group Γ] {n r : ℕ}
  {E L : Subgroup (M k n)ˣ} {G : Subgroup (M B n)ˣ}
  {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {σ τ : Γ →* Equiv.Perm (Fin n)} {a : (M k n)ˣ}
def FiniteModuloCentre (L E : Subgroup (M k n)ˣ) : Prop :=
  ∃ R : Finset L, ∀ x : L, Fixed E x.val.val → ∃ y∈R, x*y⁻¹ ∈ Subgroup.center L

def Smaller (τ : Γ →* Equiv.Perm (Fin n)) (D : Finset (Lattice r × Lattice r))
    (u : Fin n → Lattice r) (h : Lattice r) (L E : Subgroup (M k n)ˣ)
    (b : Lattice r) (a : (M k n)ˣ) : Prop :=
  a ∈ L ∧ (∀ g i, grade u b (τ g i) = grade u b i) ∧
  (∀ d∈D, 0 < pairing d.1 h → 0 ≤ pairing d.2 b) ∧
  (∃ d∈D, pairing d.2 b ≠ 0) ∧ Fits τ L (leviGroup L (grade u b)) (moved a E)

def CanReduce (σ τ : Γ →* Equiv.Perm (Fin n)) (w u : Fin n → Lattice r) (h : Lattice r)
    (B k : Type) [Field B] [Field k] : Prop :=
  ∀ {D : Finset (Lattice r × Lattice r)} {G : Subgroup (M B n)ˣ} {L E : Subgroup (M k n)ˣ},
    model G w D → model L u (D.image Prod.swap) →
    (∀ d∈D, pairing d.1 h ≠ 0) → (∀ g i, grade w h (σ g i) = grade w h i) →
    (∀ g i j, pairing (w (σ g i)) (u (τ g j)) = pairing (w i) (u j)) →
    Respect τ L → Over τ L E → Split E → ¬ FiniteModuloCentre L E →
    ∃ b a, Smaller τ D u h L E b a


set_option maxHeartbeats 3200000 in
lemma least_levi [IsAlgClosed k] [IsAlgClosed B] (step : CanReduce σ τ w u h B k)
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (hr : ∀ d∈D, pairing d.1 h ≠ 0) (hh : ∀ g i, grade w h (σ g i) = grade w h i)
    (hp : ∀ g i j, pairing (w (σ g i)) (u (τ g j)) = pairing (w i) (u j))
    (hs : Respect τ L) (he : Over τ L E) (hc : Split E) (hne : ¬ FiniteModuloCentre L E) :
    ∃ b a, Smaller τ D u h L E b a ∧
      FiniteModuloCentre (leviGroup L (grade u b)) (moved a E) := by
  classical
  let cut := fun z => D.filter fun d => pairing z d.2 = 0
  let possible (m : ℕ) := ∃ b a, Smaller τ D u h L E b a ∧ (cut b).card = m
  have hex : ∃ m, possible m := by
    obtain ⟨b,a,ha⟩ := step hG hL hr hh hp hs he hc hne
    exact ⟨_,b,a,ha,rfl⟩
  obtain ⟨b,a,hba,hm⟩ := Nat.find_spec hex
  refine ⟨b,a,hba,?_⟩
  obtain ⟨ha,hb,hd,⟨d,hD,hn⟩,fit⟩ := hba
  by_contra hbad
  obtain ⟨_,_,_,hG',hL'⟩ := levi_dual hG hL σ τ hp hb hd
  have hr' (x) (hx : x ∈ cut b) : pairing x.1 h ≠ 0 := hr x (Finset.mem_filter.mp hx).1
  have huu := hs.levi hb
  have he' := fit.over_sub (he.transport hs ha)
  obtain ⟨b',a',ha',hb',hd',⟨x,hx,nh⟩,fit'⟩ :=
    step hG' hL' hr' hh hp huu he' (hc.transport a) hbad
  obtain ⟨z,hz,hdz,heq,hlev⟩ := doubleLevi τ L hb hb' hd
    (fun y hy hy' => hd' y (Finset.mem_filter.mpr ⟨hy,(pair_flip b y.2).trans hy'⟩))
  have fk : Fits τ L (leviGroup L (grade u z)) (moved (a'*a) E) := by
    rw [moved_mul,hlev]
    exact fit.nest hs huu ha' ha'.1 fit'
  have hs' : Smaller τ D u h L E z (a'*a) :=
    ⟨L.mul_mem ha'.1 ha,hz,hdz,⟨d,hD,fun h => hn ((heq d hD).mp h).1⟩,fk⟩
  have lt : cut z ⊂ cut b := by
    constructor
    · intro y hy
      obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hy,?_⟩
      rw [pair_flip] at hy' ⊢
      exact ((heq y hy).mp hy').1
    · intro hsub
      obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp (hsub hx)
      rw [pair_flip] at hz'
      exact nh ((heq x hz).mp hz').2
  have le := Nat.find_min' hex (show possible (cut z).card from ⟨z,_,hs',rfl⟩)
  rw [←hm] at le
  exact (Finset.card_lt_card lt).not_ge le

end NEl
end

noncomputable section
namespace NEl
open TupleDer SpecLift MvPolynomial Module Module.End
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
    {L E : Subgroup (M k n)ˣ}

def latticeJoint (A B : M k n) (S : Submodule ℤ k) (φ : S →ₗ[ℤ] ℤ) (c : kˣ) :=
  {p : R k n | ∃ t : S, d A p = t.val • p ∧ right B p = (c.val ^ φ t) • p}

set_option maxHeartbeats 3200000 in
lemma lattice_spans (A B : M k n) (S : Submodule ℤ k) (φ : S →ₗ[ℤ] ℤ) (c : kˣ)
    (b : Basis (Fin n) k (Fin n → k)) (e : Fin n → S)
    (ha : ∀ i, A.toLin' (b i) = (e i).val • b i)
    (hb : ∀ i, B.toLin' (b i) = (c.val ^ φ (e i)) • b i) :
    ∀ p : R k n, p ∈ Submodule.span k (latticeJoint A B S φ c) := by
  let V := Submodule.span k (latticeJoint A B S φ c)
  have rowR (i) (x : Fin n → k) : right B (row i x) = row i (B.toLin' x) := by
    rw [←row_d]
    simp only [row,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,Derivation.map_smul,right_X]
  have hrow (i : Fin n) (x : Fin n → k) : row i x ∈ V := by
    rw [←b.sum_repr x,map_sum]
    exact V.sum_mem fun j _ => by
      rw [map_smul]
      exact V.smul_mem _ (Submodule.subset_span
        ⟨e j,by rw [row_d,ha,map_smul],by rw [rowR,hb,map_smul]⟩)
  have hm (p q : R k n) (hp : p ∈ V) (hq : q ∈ V) : p*q ∈ V := by
    induction hp, hq using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨s,hs,hs'⟩ := hx
      obtain ⟨t,ht,ht'⟩ := hy
      refine Submodule.subset_span ⟨s+t,?_,?_⟩
      · rw [Derivation.leibniz,hs,ht,Submodule.coe_add,add_smul,
          smul_eq_mul,smul_eq_mul,mul_smul_comm,mul_smul_comm,mul_comm y x,add_comm]
      · rw [map_mul,hs',ht',map_add,zpow_add₀ c.ne_zero,smul_mul_assoc,mul_smul_comm,mul_smul]
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul];exact V.add_mem h₁ h₂
    | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add];exact V.add_mem h₁ h₂
    | smul_left _ _ _ _ _ h => rw [smul_mul_assoc];exact V.smul_mem _ h
    | smul_right _ _ _ _ _ h => rw [mul_smul_comm];exact V.smul_mem _ h
  intro p
  change p ∈ V
  induction p using MvPolynomial.induction_on with
  | C z =>
    refine Submodule.subset_span ⟨0,?_,?_⟩
    · rw [Submodule.coe_zero,zero_smul]
      exact (d A).map_algebraMap z
    · rw [map_zero,zpow_zero,one_smul]
      exact (right B).commutes z
  | add p q hp hq => exact V.add_mem hp hq
  | mul_X p i hp =>
    apply hm _ _ hp
    rw [←row_std i.1 i.2]
    exact hrow _ _

local instance : LieRing (M k n) := LieRing.ofAssociativeRing

set_option maxHeartbeats 3200000 in
lemma belongs (L : Subgroup (M k n)ˣ)
    (hc : ∀ g : (M k n)ˣ, (∀ p, van L p → eval (fun t => g.val t.1 t.2) p = 0) → g ∈ L)
    {A : M k n} (ha : A ∈ TupleDer.lie L)
    (B : (M k n)ˣ) (S : Submodule ℤ k) (φ : S →ₗ[ℤ] ℤ) (c : kˣ)
    (h : ∀ p : R k n, p ∈ Submodule.span k (latticeJoint A B.val S φ c)) : B ∈ L := by
  classical
  let w : k → k := fun t => if h : t ∈ S then c.val ^ φ ⟨t,h⟩ else 0
  let P : Submodule k (R k n) := ⨅ g : L,
    LinearMap.ker (aeval (R:=k) (fun t : Fin n × Fin n => g.val.val t.1 t.2)).toLinearMap
  have iff (p) : p ∈ P ↔ van L p := by
    simp only [P,Submodule.mem_iInf,LinearMap.mem_ker,AlgHom.toLinearMap_apply,aeval_eq_eval]
    rfl
  have full (p) : p ∈ Submodule.span k
      (joint (d A).toLinearMap (right B.val).toLinearMap w) := by
    refine Submodule.span_mono ?_ (h p)
    rintro q ⟨t,hq,hq'⟩
    refine ⟨t.val,(mem_maxGenEigenspace _ _ _).mpr ⟨1,?_⟩,?_⟩
    · rw [pow_one,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero]
      exact hq
    · change right B.val q = w t.val • q
      rw [show w t.val = c.val ^ φ t by simp only [w,dite_eq_left t.property]]
      exact hq'
  apply hc
  intro p hp
  have hh := (iff _).mp (preserve (d A).toLinearMap (right B.val).toLinearMap w full P
    (fun q hq => (iff _).mpr (ha q ((iff _).mp hq))) p ((iff _).mpr hp))
  have e := hh 1
  change eval (fun t : Fin n × Fin n => (1:M k n) t.1 t.2) (right B.val p) = 0 at e
  rwa [right_eval B.val 1,one_mul] at e
end NEl
end
noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY Module Module.End
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ} {L E : Subgroup (M k n)ˣ}

set_option maxHeartbeats 3200000 in
lemma eigen_cols (X A : M k n)
    (hs : ∀ t, ∀ y ∈ maxGenEigenspace X.toLin' t, A.toLin' y = t • y) :
    ∃ (b : Basis (Fin n) k (Fin n → k)) (e : Fin n → k) (q : (M k n)ˣ),
      (∀ i, A.toLin' (b i) = e i • b i) ∧ ∀ i j, q.val i j = b j i := by
  classical
  let S := {x : Fin n → k | ∃ t : k, A.toLin' x = t • x}
  have ht : Submodule.span k S = ⊤ := by
    apply top_unique
    rw [←iSup_maxGenEigenspace_eq_top X.toLin']
    exact iSup_le fun t x hx => Submodule.subset_span ⟨t,hs t x hx⟩
  obtain ⟨s,sub,hsp,hli⟩ := exists_linearIndependent k S
  let d : Basis s k (Fin n → k) := Basis.mk hli (by rw [Subtype.range_coe];exact (hsp.trans ht).ge)
  let u := Pi.basisFun k (Fin n)
  let a := d.indexEquiv u
  let b := d.reindex a
  have hb (i : Fin n) : b i ∈ S := by
    rw [show b = d.reindex a from rfl,Basis.reindex_apply]
    have he : d (a.symm i) = (a.symm i).val := Basis.mk_apply _ _ _
    rw [he];exact sub (a.symm i).property
  choose e he using (show ∀ i, ∃ t : k, A.toLin' (b i) = t • b i from hb)
  let q : (M k n)ˣ := ⟨u.toMatrix b,b.toMatrix u,
    u.toMatrix_mul_toMatrix_flip b,b.toMatrix_mul_toMatrix_flip u⟩
  refine ⟨b,e,q,he,?_⟩
  intro i j
  change u.toMatrix b i j = _
  rw [Basis.toMatrix_apply]
  simp [u]

def columnAd (q : (M k n)ˣ) (e : Fin n → k) := q.val * Matrix.diagonal e * q.inv

set_option maxHeartbeats 3200000 in
lemma col_eq {b : Basis (Fin n) k (Fin n → k)} {q : (M k n)ˣ}
    (hq : ∀ i j, q.val i j = b j i) (A : M k n) (e : Fin n → k) :
    A = columnAd q e ↔ ∀ i, A.toLin' (b i) = e i • b i := by
  have h (i j : Fin n) : (A*q.val) i j = A.toLin' (b j) i := by
    simp only [Matrix.mul_apply,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,hq]
  have h' (i j : Fin n) : (q.val * Matrix.diagonal e) i j = (e j • b j) i := by
    rw [Matrix.mul_diagonal,hq,Pi.smul_apply,smul_eq_mul,mul_comm]
  constructor
  · intro he i
    funext j
    rw [←h,←h',he,columnAd,mul_assoc,q.inv_val,mul_one]
  · intro he
    have hu : A*q.val = q.val * Matrix.diagonal e := Matrix.ext fun i j => by
      rw [h,h',he]
    rw [columnAd,←hu,mul_assoc,q.val_inv,mul_one]

set_option maxHeartbeats 3200000 in
lemma ad_comm (q : (M k n)ˣ) (e : Fin n → k) (Y : M k n) :
    columnAd q e * Y = Y * columnAd q e ↔
    ∀ i j, (q.inv * Y * q.val) i j ≠ 0 → e i = e j := by
  let Z := q.inv * Y * q.val
  have iff : columnAd q e * Y = Y * columnAd q e ↔ Matrix.diagonal e * Z = Z * Matrix.diagonal e := by
    constructor
    · intro he
      have h := congrArg (fun A => q.inv * A * q.val) he
      simpa only [columnAd,Z,←mul_assoc,q.inv_val,one_mul,
        show ∀ X : M k n,X*q.inv*q.val=X from fun X => by rw [mul_assoc,q.inv_val,mul_one]] using h
    intro he
    have h := congrArg (fun A => q.val * A * q.inv) he
    simpa only [columnAd,Z,←mul_assoc,q.val_inv,one_mul,
      show ∀ X : M k n,X*q.val*q.inv=X from fun X => by rw [mul_assoc,q.val_inv,mul_one]] using h
  rw [iff]
  constructor
  · intro he i j hij
    have h := congrArg (fun A : M k n => A i j) he
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm] at h
    exact mul_left_cancel₀ hij h
  · intro he
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
    by_cases hz : Z i j = 0
    · rw [hz,zero_mul,zero_mul]
    rw [he i j hz]

set_option maxHeartbeats 3200000 in
lemma ad_pt (q : (M k n)ˣ) (e : Fin n → ℤ) (c : kˣ) :
    q.val * pt e c * q.inv = columnAd q (fun i => c.val ^ e i) := by
  simp only [pt,columnAd,Units.val_zpow_eq_zpow_val]

set_option maxHeartbeats 3200000 in
lemma separates (e : Fin n → k) (q : (M k n)ˣ) (Y : M k n)
    (hy : columnAd q e * Y ≠ Y * columnAd q e) :
    ∃ S : Submodule ℤ k, ∃ a : Fin n → S, ∃ φ : S →ₗ[ℤ] ℤ,
      (∀ i, (a i).val = e i) ∧
      ∃ c : kˣ, columnAd q (fun i => c.val ^ φ (a i)) * Y ≠
        Y * columnAd q (fun i => c.val ^ φ (a i)) := by
  classical
  rw [Ne,ad_comm] at hy
  push Not at hy
  obtain ⟨i,j,hn,he⟩ := hy
  let S := Submodule.span ℤ (Set.range e)
  haveI : Module.Finite ℤ S := Module.Finite.span_of_finite ℤ (Set.finite_range e)
  let a : Fin n → S := fun i => ⟨e i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hn' : a i-a j ≠ 0 := sub_ne_zero.mpr (fun h => he (congrArg Subtype.val h))
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℤ hn'
  refine ⟨S,a,φ,fun _ => rfl,?_⟩
  by_contra! h
  apply hφ
  rw [map_sub,sub_eq_zero]
  apply zpow_eq_ext (k:=k)
  intro c
  rw [Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val]
  exact (ad_comm _ _ _).mp (h c) i j hn
end NEl
end
noncomputable section
namespace NEl
open MvPolynomial TupleDer SatakeData
variable {k : Type} [Field k] {n r : ℕ} {L E : Subgroup (M k n)ˣ}

namespace Cent
open TupleDer
def left (g : M k n) : R k n →ₐ[k] R k n :=
  aeval (fun i => ∑ j, g i.1 j • (X (j,i.2) : R k n))
set_option maxHeartbeats 3200000 in
lemma left_eval (g x : M k n) (p : R k n) :
    eval (TwW.ent x) (left g p) = eval (TwW.ent (g*x)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [left]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    simp [left,TwW.ent,Algebra.smul_def,Matrix.mul_apply]

set_option maxHeartbeats 3200000 in
lemma dleft (g x : M k n) (p : R k n) :
    d x (left g p) = left g (d x p) := by
  have he (t : Fin n × Fin n) : d x (left g (X t)) = left g (d x (X t)) := by
    simp only [left,aeval_X,map_sum,Derivation.map_smul,TupleDer.act,map_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  induction p using MvPolynomial.induction_on with
  | C c =>
    change d x (left g (algebraMap k (R k n) c)) = left g (d x (algebraMap k (R k n) c))
    rw [AlgHom.commutes,Derivation.map_algebraMap,map_zero]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,Derivation.leibniz,smul_eq_mul,he,hp,map_add]

set_option maxHeartbeats 700000 in
lemma lie_le (he : E ≤ L) {x : M k n} (hx : x ∈ lie E) : x ∈ lie L := by
  intro f hf g
  have h : van E (left g.val.val f) := by
    intro z
    change eval (TwW.ent z.val.val) (left _ _) = _
    rw [left_eval]
    let u : L := ⟨z.val,he z.property⟩
    have eq := hf (g*u)
    change eval (TwW.ent (g*u).val.val) f = 0 at eq
    rw [Subgroup.coe_mul,Units.val_mul] at eq
    exact eq
  have d1 := hx _ h 1
  change eval (TwW.ent (1 : M k n)) (d x (left _ _)) = _ at d1
  rw [dleft,left_eval,mul_one] at d1
  exact d1

def test (g : M k n) (a b : Fin n) : R k n :=
  ∑ i, (g i b • (X (a,i) : R k n) - g a i • (X (i,b) : R k n))

set_option maxHeartbeats 3200000 in
lemma test_ev (g x : M k n) (a b : Fin n) :
    eval (TwW.ent x) (test g a b) = (x*g) a b - (g*x) a b := by
  simp [test,Algebra.smul_def,TwW.ent,Matrix.mul_apply,Finset.sum_sub_distrib,mul_comm]

set_option maxHeartbeats 3200000 in
lemma test_d (g x : M k n) (a b : Fin n) :
    eval (TwW.ent (1:M k n)) (d x (test g a b)) = (x*g) a b - (g*x) a b := by
  have t (u : Fin n × Fin n) : eval (TwW.ent (1:M k n)) (d x (X u)) = x u.1 u.2 := by
    rw [TupleDer.act]
    simp [TwW.ent,Algebra.smul_def,Matrix.one_apply]
  simp only [test,map_sum,map_sub,Derivation.map_smul]
  simp only [Algebra.smul_def,map_mul,t]
  simp [Matrix.mul_apply,Finset.sum_sub_distrib,mul_comm]

def comm (L E : Subgroup (M k n)ˣ) := L ⊓ Subgroup.centralizer (E : Set (M k n)ˣ)

set_option maxHeartbeats 3200000 in
lemma mem_comm {x : (M k n)ˣ} : x ∈ comm L E ↔ x ∈ L ∧ Fixed E x.val := by
  exact and_congr_right fun _ => ⟨fun h g hg => congrArg Units.val (h g hg).symm,
    fun h g hg => Units.ext (h g hg).symm⟩

set_option maxHeartbeats 3200000 in
lemma test_van (L : Subgroup (M k n)ˣ) {g : (M k n)ˣ} (hg : g ∈ E) (a b : Fin n) :
    van (comm L E) (test g.val a b) := by
  intro x
  change eval (TwW.ent x.val.val) (test _ _ _) = _
  rw [test_ev,(mem_comm.mp x.property).2 g hg,sub_self]

set_option maxHeartbeats 3200000 in
lemma comm_closed (h : TwW.Closed L) : TwW.Closed (comm L E) := by
  intro x hx
  refine mem_comm.mpr ⟨h x (fun p hp => hx p fun y => hp ⟨y.val,(mem_comm.mp y.property).1⟩),?_⟩
  intro g hg
  ext a b
  rw [← sub_eq_zero,← test_ev]
  exact hx _ (test_van L hg a b)

set_option maxHeartbeats 3200000 in
lemma fixed_of_lie {x : M k n} (hx : x ∈ lie (comm L E)) : Fixed E x := by
  intro g hg
  ext a b
  rw [← sub_eq_zero,← test_d]
  exact hx _ (test_van L hg a b) 1
end Cent

set_option maxHeartbeats 3200000 in
lemma centr_lie [IsAlgClosed k] [CharZero k] {u : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} (hL : model L u D)
    (hne : ¬ ∃ R:Finset L, ∀ x:L, Fixed E x.val.val → ∃ y∈R,x*y⁻¹∈Subgroup.center L) :
    ∃ X ∈ lie L, Fixed E X ∧ ¬ Fixed L X := by
  classical
  by_contra! bad
  let C := Cent.comm L E
  have hclosed : TwW.Closed C := Cent.comm_closed (TwW.closedL hL.2.1)
  obtain ⟨B,hB,_,sp,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn k (mats L)
  let o (g : C) (b : ↥B) := g.val.val * b.val * g.val.inv
  have fo (b : ↥B) : (Set.range fun g => o g b).Finite := by
    obtain ⟨u,hu,eq⟩ := hB b.property
    apply AscOrbit.finite C hclosed
    intro X hX
    rw [←eq]
    exact bad X (Cent.lie_le (show C ≤ L from inf_le_left) hX) (Cent.fixed_of_lie hX) u hu
  have fin : (Set.range o).Finite := (Set.Finite.pi' fo).subset (by
    rintro _ ⟨g,rfl⟩ i
    exact ⟨g,rfl⟩)
  let := fin.fintype
  let pick (j : Set.range o) : C := j.property.choose
  let inc (z : C) : L := ⟨z.val,z.property.1⟩
  apply hne
  refine ⟨Finset.univ.image (fun j => inc (pick j)⁻¹),?_⟩
  intro x hx
  let z : C := ⟨x.val, Cent.mem_comm.mpr ⟨x.property,hx⟩⟩
  let j : Set.range o := ⟨o z⁻¹,Set.mem_range_self z⁻¹⟩
  let y := inc (pick j)⁻¹
  have h : o (pick j) = o z⁻¹ := j.property.choose_spec
  refine ⟨y,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,Subgroup.mem_center_iff.mpr ?_⟩
  intro g
  have ht : g.val.val ∈ Submodule.span k (B : Set (M k n)) := by
    rw [sp]
    exact Submodule.subset_span (mats_mem g.property)
  have he : ∀ a ∈ Submodule.span k (B : Set (M k n)), y.val.inv * a * y.val.val = x.val.inv * a * x.val.val := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha => exact congrFun h ⟨a,ha⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add,add_mul,ha,hb,mul_add,add_mul]
    | smul c a _ ha => rw [mul_smul_comm,smul_mul_assoc,ha,mul_smul_comm,smul_mul_assoc]
  have eq : y⁻¹ * g * y = x⁻¹ * g * x := Subtype.ext (Units.ext (he _ ht))
  calc
    g * (x*y⁻¹) = x*(x⁻¹*g*x)*y⁻¹ := by group
    _ = (x*y⁻¹)*g := by rw [←eq];group
end NEl
end
noncomputable section
namespace NEl
open scoped Classical Matrix
open scoped LieRing
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData Module Module.End
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n r : ℕ}
    {L E : Subgroup (M k n)ˣ} {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {X Y : M k n}

def NonCentral (L E : Subgroup (M k n)ˣ) : Prop :=
  ∃ (c:(M k n)ˣ) (d:Fin n→ℤ),
    (∀ t:kˣ, c.val * pt d t * c.inv ∈ mats L ∧ Fixed E (c.val * pt d t * c.inv)) ∧
    ∃ t:kˣ, ¬ Fixed L (c.val * pt d t * c.inv)

set_option maxHeartbeats 3200000 in
lemma semisimple_co (hL : model L u D) (hy : Y ∈ TupleDer.lie L)
    (hfix : Fixed E Y) (hn : ¬ Fixed L Y)
    (X : M k n) (hs : ∀ t, ∀ z ∈ maxGenEigenspace X.toLin' t,Y.toLin' z=t • z) :
    NonCentral L E := by
  classical
  obtain ⟨b,e,q,hb,hq⟩ := eigen_cols X Y hs
  have he := (col_eq hq Y e).mpr hb
  unfold Fixed at hn
  push Not at hn
  obtain ⟨g,hg,hg'⟩ := hn
  rw [he] at hg'
  obtain ⟨S,a,φ,ha,c,hc⟩ := separates e q g.val hg'
  let d : Fin n → ℤ := fun i => φ (a i)
  refine ⟨q,d,?_,c,fun h => hc ?_⟩
  · intro t
    rw [ad_pt]
    constructor
    · let z : (M k n)ˣ := q * ((Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr
        (fun i => (show IsUnit (t.val ^ d i) from isUnit_iff_ne_zero.mpr (zpow_ne_zero _ t.ne_zero))))).unit) * q⁻¹
      have ez : z.val = columnAd q (fun i => t.val ^ d i) := rfl
      refine ⟨z,belongs L (TwW.closedL hL.2.1) hy z S φ t ?_,ez⟩
      exact lattice_spans Y z.val S φ t b a (fun i => by rw [ha,hb])
        ((col_eq hq _ _).mp ez)
    · intro z hz
      apply (ad_comm _ _ _).mpr
      intro i j hij
      have hu := hfix _ hz
      rw [he] at hu
      have ha' : a i = a j := Subtype.ext (by rw [ha,ha];exact (ad_comm _ _ _).mp hu i j hij)
      simp only [d,ha']
  · rw [ad_pt] at h
    exact h _ hg

omit [CharZero k] [IsAlgClosed k] in
set_option maxHeartbeats 3200000 in
lemma fixed_sub (hx : Fixed E X) (hy : Fixed E Y) : Fixed E (X-Y) :=
  fun g hg => by rw [sub_mul,mul_sub,hx g hg,hy g hg]

omit [CharZero k] [IsAlgClosed k] in
set_option maxHeartbeats 3200000 in
lemma nil_orth (hx : X ∈ TupleDer.lie L) (hn : IsNilpotent X) (hy : Fixed L Y) :
    Matrix.trace (X * Y) = 0 := by
  have he : Commute X Y := by
    change X * Y = Y * X
    ext i j
    rw [←sub_eq_zero,←Cent.test_d]
    apply hx _ _ 1
    intro g
    change MvPolynomial.eval (TwW.ent g.val.val) (Cent.test _ _ _) = 0
    rw [Cent.test_ev,hy g.val g.property,sub_self]
  exact (Matrix.isNilpotent_trace_of_isNilpotent (he.isNilpotent_mul_right hn)).eq_zero

set_option maxHeartbeats 3200000 in
lemma noncentral_co_aux (hL : model L u D)
    (htr : ∀ X ∈ TupleDer.lie L, Fixed E X → X ≠ 0 →
      ∃ Y ∈ TupleDer.lie L, Fixed E Y ∧ Matrix.trace (X*Y) ≠ 0)
    (hne : ¬ ∃ R:Finset L,∀ x:L, Fixed E x.val.val → ∃ y∈R,x*y⁻¹∈Subgroup.center L) :
    NonCentral L E := by
  letI : LieRing (TupleDer.M k n) := LieRing.ofAssociativeRing
  by_contra hN
  have decomp (Z : M k n) (hz : Z ∈ TupleDer.lie L) (hf : Fixed E Z) :
      ∃ S ∈ TupleDer.lie L, Fixed E S ∧ Fixed L S ∧ IsNilpotent (Z-S) := by
    obtain ⟨S,hS,hs⟩ := TupleDer.closedWeights L Z hz (AddMonoidHom.id k)
    obtain ⟨ht,hn⟩ := lie_fixed hz hf S hs
    refine ⟨S,hS,ht,?_,hn⟩
    by_contra h
    exact hN (semisimple_co hL hS ht h Z hs)
  obtain ⟨A,hA,ha,ha'⟩ := centr_lie hL hne
  obtain ⟨B,hB,hb,hb',hn⟩ := decomp A hA ha
  let N := A-B
  have hN' : N ∈ TupleDer.lie L := (TupleDer.lie L).sub_mem hA hB
  have hf : Fixed E N := fixed_sub ha hb
  obtain ⟨D,hD,hd,hd'⟩ := htr N hN' hf (fun e => ha' ((sub_eq_zero.mp e).symm ▸ hb'))
  obtain ⟨C,hC,hc,hc',hm⟩ := decomp D hD hd
  let M := D-C
  have hM : M ∈ TupleDer.lie L := (TupleDer.lie L).sub_mem hD hC
  have hmf : Fixed E M := fixed_sub hd hc
  have hnm : Matrix.trace (N*M) ≠ 0 := by
    dsimp only [M]
    rw [mul_sub,Matrix.trace_sub,nil_orth hN' hn hc',sub_zero]
    exact hd'
  have hsum : N+M ∈ TupleDer.lie L := (TupleDer.lie L).add_mem hN' hM
  have hfix : Fixed E (N+M) := fun g hg => by rw [add_mul,mul_add,hf g hg,hmf g hg]
  obtain ⟨J,hJ,_,hj,hq⟩ := decomp (N+M) hsum hfix
  have ht : Matrix.trace ((N+M)*(N+M-J)) = 0 := by
    rw [Matrix.trace_mul_comm,show N+M=(N+M-J)+J from (sub_add_cancel _ _).symm]
    rw [add_sub_cancel_right,mul_add,Matrix.trace_add,
      nil_orth ((TupleDer.lie L).sub_mem hsum hJ) hq hj,add_zero]
    exact (Matrix.isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_right hq)).eq_zero
  have nn : Matrix.trace (N*N) = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_right hn)).eq_zero
  have mm : Matrix.trace (M*M) = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_right hm)).eq_zero
  rw [mul_sub,Matrix.trace_sub,add_mul (N) M J,Matrix.trace_add,nil_orth hN' hn hj,
    nil_orth hM hm hj,zero_add,sub_zero,add_mul,mul_add,mul_add,
    Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,nn,mm,zero_add,add_zero,
    Matrix.trace_mul_comm M N,←two_mul] at ht
  exact hnm ((mul_eq_zero.mp ht).resolve_left (by norm_num))

end NEl
end

noncomputable section
namespace NEl
open SatakeData LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC
variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ} {L : Subgroup (M k n)ˣ}
    {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)} {b : Lattice r}

set_option maxHeartbeats 3200000 in
lemma all_zero_block (hL : model L u D) (hz : ∀ d ∈ D, pairing d.1 b = 0) :
    ∀ g ∈ L, block (grade u b) g.val := by
  have h := group L
  have hc := hL.grade_co b
  let S := RPar.blocks (mats L) (grade u b)
  have hk : GroupData S := RPar.blk_data h
  have hD : ∀ f, WG.zero S f → WG.zero (mats L) f := by
    apply path_dense ⟨_,hk.one⟩ (fun _ hg => hg.1) hL.irreducible
      (RPar.irr_block h hL.irreducible hL.isClosed hc)
    intro f hf
    unfold WG.zero at hf
    push Not at hf
    obtain ⟨x,hx,he⟩ := hf
    refine ⟨x,hx,by rw [ev_self]; exact he,?_⟩
    intro y hy
    have hli : lie (mats L) (x⁻¹ * y) := by
      have h0 : point (mats L) (path (ad 1 x) y) := by simpa [ad] using hy
      simpa [ad] using path_back h h.one hx.1 h0
    have hb : block (grade u b) (x⁻¹ * y) := by
      intro i j hn
      by_contra he'
      obtain ⟨a,ha⟩ := hL.root_of_entry hli (fun e => hn (congrArg _ e)) he'
      have hz' : pairing (u i - u j) b = 0 := hz _ ha
      rw [pairing_sub] at hz'
      exact hn (sub_eq_zero.mp hz')
    have hm := path_point hk hx (lie_levi h hL.irreducible hL.isClosed hc hli hb)
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (h.det hx.1)] at hm
    exact hm
  intro g hg i j he
  have hs : WG.zero S (MvPolynomial.X (i,j)) := by
    intro x hx
    rw [MvPolynomial.eval_X]
    exact hx.2 i j he
  have e := hD _ hs _ (mats_mem hg)
  rw [MvPolynomial.eval_X] at e
  exact e

set_option maxHeartbeats 3200000 in
lemma noncentral_pair (hL : model L u D) {t : kˣ} (hn : ¬Fixed L (pt (grade u b) t)) :
    ∃ d ∈ D, pairing d.1 b ≠ 0 := by
  by_contra! h
  apply hn
  intro g hg
  exact (WY.Cycle.block_pt.mp (all_zero_block hL h g hg) t).eq.symm
end NEl
end


noncomputable section
namespace NEl
open SatakeData LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC
variable {k : Type} [Field k] {n r : ℕ} {L E : Subgroup (M k n)ˣ}
    {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)} {b : Lattice r}

set_option maxHeartbeats 3200000 in
lemma fixed_move_iff (a : (M k n)ˣ) (X : M k n) :
    Fixed (moved a E) (a.val * X * a.inv) ↔ Fixed E X := by
  have eq (x : (M k n)ˣ) :
      a.val * X * a.inv * (a.val * x.val * a.inv) = (a.val * x.val * a.inv) * (a.val * X * a.inv)
        ↔ X * x.val = x.val * X := by
    have e (x y : M k n) : a.val * x * a.inv * (a.val*y*a.inv) = a.val * (x*y) * a.inv := by
      rw [←mul_assoc,←mul_assoc,mul_assoc (a.val*x) a.inv a.val,a.inv_val,mul_one,mul_assoc a.val x y]
    rw [e,e]
    constructor
    · intro h
      have ht := congrArg (fun z => a.inv * z * a.val) h
      simp only [←mul_assoc,a.inv_val,one_mul] at ht
      simpa only [mul_assoc,a.inv_val,mul_one] using ht
    intro h
    rw [h]
  constructor
  · intro h x hx
    exact (eq x).mp (h _ ⟨x,hx,rfl⟩)
  rintro h _ ⟨x,hx,rfl⟩
  exact (eq x).mpr (h x hx)

set_option maxHeartbeats 3200000 in
lemma possible_dom [IsAlgClosed k] (hL : model L u (D.image Prod.swap)) (h : Lattice r)
    {c : M k n} {e : Fin n → ℤ} (hc : IsUnit c.det) (he : ∀ t : kˣ, ad c (pt e t) ∈ mats L) :
    ∃ b, (∀ d ∈ D, 0 < pairing d.1 h → 0 ≤ pairing d.2 b) ∧
      b ∈ RPar.Roots.possible L u e c := by
  classical
  have hne : (RPar.Roots.possible L u e c).Nonempty := by
    obtain ⟨y,hy,ht⟩ := RPar.conjugateT (group L) hL.irreducible hL.isClosed hL.param hL.maximal hc he
    have hu : IsUnit (y*c).det := by rw [Matrix.det_mul]; exact ((group L).det hy).mul hc
    obtain ⟨v,hv,ha⟩ := RPar.weightChoice ht hu
    obtain ⟨b,hb⟩ := hL.coordinates v hv
    exact ⟨b,y,hy,by rw [show RPar.Roots.degree u b = v from hb]; exact ha⟩
  have hf := RPar.Roots.possibleFin (e:=e) hL hc
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image hf.toFinset (fun b => pairing b h) (by simpa using hne)
  rw [Set.Finite.mem_toFinset] at hz
  refine ⟨z,?_,hz⟩
  intro d hd hp
  have hd' := Finset.mem_image_of_mem Prod.swap hd
  have hle := hm _ (hf.mem_toFinset.mpr (RPar.Roots.refPossible hL hd' hz))
  change pairing (z - pairing d.2 z • d.1) h ≤ pairing z h at hle
  rw [pairing_sub,show pairing (pairing d.2 z • d.1) h = pairing d.2 z * pairing d.1 h
    from TcV.pair_smul _ _ _] at hle
  by_contra! hn
  have := mul_neg_of_neg_of_pos hn hp
  omega


set_option maxHeartbeats 3200000 in
lemma noncentral_dom [IsAlgClosed k] (hL : model L u (D.image Prod.swap)) (h : Lattice r)
    (hne : NonCentral L E) :
    ∃ b : Lattice r, ∃ a ∈ L, (∀ d ∈ D, 0 < pairing d.1 h → 0 ≤ pairing d.2 b) ∧
      (∃ d ∈ D, pairing d.2 b ≠ 0) ∧ ∀ t : kˣ, Fixed (moved a E) (pt (grade u b) t) := by
  obtain ⟨c,e,hc,t,ht⟩ := hne
  have hc' (s : kˣ) : ad c.val (pt e s) ∈ mats L := by
    rw [ad,Matrix.inv_eq_right_inv c.val_inv]
    exact (hc s).1
  obtain ⟨b,hd,_,⟨a,ha,rfl⟩,he⟩ :=
    possible_dom hL h ((Matrix.isUnit_iff_isUnit_det _).mp c.isUnit) hc'
  have hp (s : kˣ) :
      pt (grade u b) s = a.val * (c.val * pt e s * c.inv) * a.inv := by
    change pt (RPar.Roots.degree u b) s = _
    rw [←he s,ad_mul,ad,ad,Matrix.inv_eq_right_inv a.val_inv,Matrix.inv_eq_right_inv c.val_inv]
  refine ⟨b,a,ha,hd,?_,fun s => ?_⟩
  · have hn : ¬Fixed L (pt (grade u b) t) := by
      rw [hp]
      intro hh
      apply ht
      apply (fixed_move_iff a _).mp
      rintro _ ⟨y,hy,rfl⟩
      exact hh _ (L.mul_mem (L.mul_mem ha hy) (L.inv_mem ha))
    obtain ⟨d,hd',hn'⟩ := noncentral_pair hL hn
    obtain ⟨d,hD,rfl⟩ := Finset.mem_image.mp hd'
    exact ⟨d,hD,hn'⟩
  · rw [hp]
    exact (fixed_move_iff a _).mpr (hc s).2
end NEl
end

noncomputable section
namespace NEl
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData SatakeData.WeylStep
variable {k B Γ : Type} [Field k] [Field B] [Group Γ] {n r : ℕ}
  {E L : Subgroup (M k n)ˣ} {G : Subgroup (M B n)ˣ}
  {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
  {h b : Lattice r} {σ τ : Γ →* Equiv.Perm (Fin n)} {a : (M k n)ˣ}
namespace OrdW

def Pos (L : Subgroup (M k n)ˣ) (H Z : Fin n → ℤ) :=
  ∀ i j, Active L i j → H j < H i → Z j ≤ Z i

set_option maxHeartbeats 3200000 in
lemma reflect [IsAlgClosed k] (hL : model L u D) {i j : Fin n} (ha : Active L i j) :
    ∃ (ρ : ModelW L) (v : CW (group L)),
      WY.Cycle.diff (group L) i j v = 2 ∧ ∀ x,
      actLinear ρ x = x - WY.Cycle.diff (group L) i j x • v := by
  obtain ⟨a,hd⟩ := active_root hL ha
  obtain ⟨ρ,hr⟩ := hL.weyl_reflect hd
  have hp := ((hL.2.2.2.2.2.2 _ _).mp hd).2.1
  refine ⟨ρ,⟨grade u a,hL.grade_co a⟩,(pairing_sub (u i) (u j) a).symm.trans hp,?_⟩
  intro x
  obtain ⟨v,hv⟩ := hL.coordinates x.val x.property
  have e : x = (⟨grade u v,hL.grade_co v⟩ : CW (group L)) := Subtype.ext hv.symm
  rw [e]
  apply Subtype.ext
  funext t
  change pairing (u (WY.coord ρ t)) v =
    pairing (u t) v - (pairing (u i) v - pairing (u j) v) * pairing (u t) a
  have ht : pairing (u (WY.coord ρ t)) v =
      pairing (u t) v - pairing (u t) a * pairing (u i-u j) v := hr t v
  rw [ht,pairing_sub,mul_comm (pairing (u t) a)]

set_option maxHeartbeats 3200000 in
lemma neg [IsAlgClosed k] (hL : model L u D) (H Z : CW (group L))
    (hr : ∀ i j, Active L i j → H.val i ≠ H.val j)
    (hz : Pos L H.val Z.val) {i j : Fin n} (ha : Active L i j) (hi : H.val i < H.val j) :
    Z.val i ≤ Z.val j := by
  obtain ⟨ρ,v,hv,ht⟩ := reflect hL ha
  obtain ⟨x,y,hxy,hm⟩ := active_move ρ H hr i j ha
  have flip (z : CW (group L)) : z.val x - z.val y = -(z.val i - z.val j) := by
    let f := WY.Cycle.diff (group L) i j
    rw [←(hm z).1,←(hm z).2]
    change f (actLinear ρ z) = -(f z)
    rw [ht,map_sub,map_smul,show f v = 2 from hv,smul_eq_mul]
    dsimp only [f]
    omega
  have hn := flip H
  have h' := hz x y hxy (by omega)
  have he := flip Z
  omega

set_option maxHeartbeats 3200000 in
lemma uniq [IsAlgClosed k] (hL : model L u D) (H Y Z : CW (group L))
    (hr : ∀ i j, Active L i j → H.val i ≠ H.val j)
    (hy : Pos L H.val Y.val) (hz : Pos L H.val Z.val)
    (ho : ∃ s : ModelW L, actLinear s Z = Y) : Z = Y := by
  classical
  have := wg_finite (group L)
  let := Fintype.ofFinite (ModelW L)
  let S := Finset.univ.filter fun s : ModelW L => actLinear s Z = Y
  have hs : S.Nonempty := by obtain ⟨s,hs⟩ := ho; exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image S (fun s => dot H (actLinear s H)) hs
  have he := (Finset.mem_filter.mp hs).2
  by_cases h1 : s = 1
  · rw [h1] at he
    have e : actLinear (1 : ModelW L) Z = Z := WY.act_one Z
    exact e.symm.trans he
  have hc := WC.regular_central (group L) hL.irreducible hL.isClosed hL.param hL.maximal
  obtain ⟨i,j,ha,hp,hn⟩ := sign_flip hc s h1 H hr
  obtain ⟨x,y,hxy,hs'⟩ := active_move s H hr i j ha
  have le : Y.val i ≤ Y.val j := by
    rw [←he,(hs' Z).1,(hs' Z).2]
    rw [(hs' H).1,(hs' H).2] at hn
    exact neg hL H Z hr hz hxy hn
  let f := WY.Cycle.diff (group L) i j
  have yz : f Y = 0 := sub_eq_zero.mpr (le_antisymm le (hy i j ha hp))
  obtain ⟨ρ,v,hv,hρ⟩ := reflect hL ha
  have vv : 0 < dot v v := dot_pos (fun h0 => by rw [h0,map_zero] at hv;omega)
  have pos : 0 < dot H v := by
    have h := dot_reflection ρ f v hv hρ H
    have hpos := mul_pos (show 0 < f H from sub_pos.mpr hp) vv
    omega
  have hh (x : CW (group L)) : actLinear (ρ*s) x = actLinear ρ (actLinear s x) :=
    WY.act_mul ρ s x
  have hk : ρ*s ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [hh,he,hρ,yz,zero_smul,sub_zero]
  have hmax := hm _ hk
  change dot H (actLinear (ρ*s) H) ≤ dot H (actLinear s H) at hmax
  rw [hh,hρ,map_sub,map_smul,smul_eq_mul] at hmax
  have hh' := mul_neg_of_neg_of_pos (show f (actLinear s H) < 0 from sub_neg.mpr hn) pos
  dsimp only [f] at hh'
  omega
set_option maxHeartbeats 3200000 in
lemma acts [IsAlgClosed k] (hL : model L u D) (H Z Y : CW (group L))
    (hr : ∀ i j, Active L i j → H.val i ≠ H.val j)
    (hy : Pos L H.val Y.val) (hz : Pos L H.val Z.val)
    (hs : ∑ i, Z.val i = ∑ i, Y.val i)
    {x : M k n} (hx : x ∈ mats L) (he : WN.Rel Y.val Z.val x) : Z = Y := by
  have hw (A : CW (group L)) (ha : Pos L H.val A.val) :
      RPar.NegSub (mats L) A.val H.val := by
    intro t ht i j hij hlt
    have a : Active L i j := ⟨fun e => hlt.ne (congrArg A.val e),t,ht,hij⟩
    apply lt_of_not_ge
    intro h'
    exact hlt.not_ge (ha i j a (lt_of_le_of_ne h' (hr i j a).symm))
  have dh : WN.Bruhat (mats L) H.val := WG.bruhat (group L) hL.irreducible hL.isClosed
    hL.param hL.maximal hL.rank _ H.property
  obtain ⟨p,q,z,hp,hq,hp',hq',hn,eq⟩ := dh x hx
  have hpy : RPar.graded Y.val Y.val 0 p⁻¹ :=
    (RPar.transferHigh (group L) hL.irreducible hL.isClosed H.property Y.property
      (hw Y hy) hp hp').inv ((group L).group _ hp).1
  have hqz : RPar.graded Z.val Z.val 0 q⁻¹ :=
    (RPar.transferHigh (group L) hL.irreducible hL.isClosed H.property Z.property
      (hw Z hz) hq hq').inv ((group L).group _ hq).1
  have hxy : RPar.graded Y.val Z.val 0 x := by
    intro i j hi
    by_contra hx
    exact (sub_neg.mp hi).ne (he i j hx)
  have hf := (hpy.prod hxy).prod hqz
  rw [eq,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((group L).det hp),one_mul,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((group L).det hq),mul_one,add_zero,add_zero] at hf
  let N : WY.Norm (mats L) := ⟨z,hn⟩
  let s : ModelW L := ⟨onT (group L) N,N,rfl⟩
  have le (i) : (actLinear s Z).val i ≤ Y.val i := by
    obtain ⟨π,hπ⟩ := WY.nz_perm z ((group L).det hn.1)
    rw [(moved_entries s N rfl Z).1 i _ (hπ i)]
    exact le_of_not_gt (fun h => hπ i (hf _ _ (sub_neg.mpr h)))
  have se : ∑ i, (actLinear s Z).val i = ∑ i, Y.val i :=
    (Equiv.sum_comp (WY.coord s) Z.val).trans hs
  exact uniq hL H Y Z hr hy hz ⟨s, Subtype.ext (funext (fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp se i (Finset.mem_univ i)))⟩

set_option maxHeartbeats 3200000 in
lemma perm_active {s : Equiv.Perm (Fin n)}
    (hs : ∀ x∈L, ∃ y∈L, y.val = Matrix.of fun i j => x.val (s i) (s j))
    {i j} (h : Active L i j) : Active L (s.symm i) (s.symm j) := by
  obtain ⟨hne,y,hy,hij⟩ := h
  refine ⟨fun e => hne (s.symm.injective e),Matrix.of (fun i j => y (s i) (s j)),?_,by simpa using hij⟩
  let f := fun j : IX n => (s j.1,s j.2)
  intro p hp
  have hz : WG.zero (mats L) (MvPolynomial.rename f p) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,he⟩ := hs x hx
    have hv := hp _ (mats_mem hz)
    rw [he] at hv
    rw [MvPolynomial.eval_rename]
    exact hv
  have e := hy _ hz
  rw [MvPolynomial.eval₂_rename] at e
  simpa only [Function.comp_def,f,Matrix.one_apply,Equiv.apply_eq_iff_eq,Matrix.of_apply] using e

set_option maxHeartbeats 3200000 in
lemma pt_perm (Z : Fin n → ℤ) (s : Equiv.Perm (Fin n)) (t : kˣ) :
    pt (Z ∘ ⇑s) t = Matrix.of fun i j => pt Z t (s i) (s j) := by
  ext i j
  simp [pt,Matrix.diagonal_apply]
end OrdW
set_option maxHeartbeats 3200000 in
lemma over_fixed [IsAlgClosed k] [IsAlgClosed B] (hG:model G w D) (hL:model L u (D.image Prod.swap))
    (hr:∀ d∈D,pairing d.1 h ≠ 0)
    (hh:∀ g i, grade w h (σ g i)=grade w h i)
    (hp:∀ g i j, pairing (w (σ g i)) (u (τ g j)) = pairing (w i) (u j))
    (hs:∀ g, ∀ x∈L, ∃ y∈L, y.val = Matrix.of fun i j => x.val (τ g⁻¹ i) (τ g⁻¹ j))
    (hb : ∀ d∈D, 0<pairing d.1 h → 0≤pairing d.2 b) (he:Over τ L E)
    (hf:∀ t:kˣ, Fixed E (pt (grade u b) t)) :
    (∀ g i, grade u b (τ g i)=grade u b i) ∧ ∀ g l, l∈L → l*perm k (τ g) ∈ E →
    l∈leviGroup L (grade u b) := by
  classical
  let H : CW (group L) := ⟨grade u (dualHeight w h),hL.grade_co _⟩
  let Y : CW (group L) := ⟨grade u b,hL.grade_co _⟩
  have reg : ∀ i j, Active L i j → H.val i ≠ H.val j :=
    active_regular hL (hG.gram_regular_swap h hr)
  have hy : OrdW.Pos L H.val Y.val := by
    intro i j ha hij
    obtain ⟨t,ht⟩ := active_root hL ha
    obtain ⟨d,hd,e⟩ := Finset.mem_image.mp ht
    have ed : d.2 = u i - u j := congrArg Prod.fst e
    have p : 0 < pairing d.1 h := by
      rw [←hG.gram_pos h hd,ed,pairing_sub]
      exact sub_pos.mpr hij
    have le := hb d hd p
    rw [ed,pairing_sub] at le
    exact sub_nonneg.mp le
  have key (g : Γ) (l : (M k n)ˣ) (hl : l∈L) (he' : l*perm k (τ g) ∈ E) :
      (∀ i, Y.val (τ g i) = Y.val i) ∧ block Y.val l.val := by
    let s := (τ g)⁻¹
    have hc : co (mats L) (Y.val ∘ ⇑s) := by
      intro t
      obtain ⟨x,hx,ex⟩ := Y.property t
      obtain ⟨y,hy,ey⟩ := hs g x hx
      refine ⟨y,hy,?_⟩
      rw [ey,ex,map_inv,OrdW.pt_perm]
    let Z : CW (group L) := ⟨Y.val ∘ ⇑s,hc⟩
    have hz : OrdW.Pos L H.val Z.val := by
      intro i j ha hij
      have hr' : ∀ x∈L, ∃ y∈L, y.val = Matrix.of fun i j => x.val (τ g i) (τ g j) := by
        simpa only [inv_inv] using hs g⁻¹
      have ha' := OrdW.perm_active (s:=τ g) hr' ha
      have hh' (j) : H.val (s j) = H.val j := by
        have e := grade_dualHeight w u h _ _ (hp g) (hh g) ((τ g).symm j)
        rw [Equiv.apply_symm_apply] at e
        exact e.symm
      exact hy _ _ ha' (by rw [hh',hh'];exact hij)
    have rel : WN.Rel Y.val Z.val l.val := by
      apply WN.rel_of_diag
      intro t
      have eq := hf t _ he'
      change pt Y.val t * (l.val * (perm k (τ g)).val) =
        l.val * (perm k (τ g)).val * pt Y.val t at eq
      have e := congrArg (fun m : M k n => m * (perm k (τ g)).inv) eq
      change pt Y.val t * l.val = l.val * pt (Y.val ∘ ⇑s) t
      rw [OrdW.pt_perm,show s = (τ g)⁻¹ from rfl,←perm_act]
      simpa only [mul_assoc,(perm k (τ g)).val_inv,mul_one] using e
    have ez : Z = Y := OrdW.acts hL H Z Y reg hy hz (Equiv.sum_comp s Y.val) (mats_mem hl) rel
    constructor
    · intro i
      have e : Y.val ((τ g).symm (τ g i)) = Y.val (τ g i) := congrFun (congrArg Subtype.val ez) (τ g i)
      rw [Equiv.symm_apply_apply] at e
      exact e.symm
    · rw [ez] at rel
      exact fun i j hij => Classical.byContradiction fun ne => hij (rel i j ne)
  refine ⟨?_,fun g l hl hl' => ⟨hl,(key g l hl hl').2⟩⟩
  intro g
  obtain ⟨l,hl,e⟩ := he.1 g
  exact (key g l hl e).1
end NEl
end

namespace NEl
open SatakeData
set_option maxHeartbeats 3200000 in
theorem reduce_all {k B Γ : Type} [Field k] [Field B] [Group Γ] [IsAlgClosed B] [IsAlgClosed k] [CharZero k]
    {n r : ℕ} (σ τ : Γ →* Equiv.Perm (Fin n)) (w u : Fin n → Lattice r) (h : Lattice r) :
    CanReduce σ τ w u h B k := by
  intro D G L E hG hL hr hh hp hs he hc hne
  have hn := he.normal hs
  have hnz := noncentral_co_aux hL (E:=E) (fun _ => trace_pair hL hn hc) hne
  obtain ⟨b,a,ha,hd,hne',hf⟩ := noncentral_dom hL h hnz
  obtain ⟨hb,fit⟩ := over_fixed hG hL hr hh hp hs hd (he.transport hs ha) hf
  exact ⟨b,a,ha,hb,hd,hne',fit⟩
end NEl

open SatakeData
set_option maxHeartbeats 4600000 in
theorem Conjectures.LanglandsBridges.V4NonellipticWeilStandardLevi : (by
  classical
  exact
    ∀ (p l n r: ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k: Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι: k ≃+* ℂ),
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ (root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i)))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v: ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v: P => Nat.card (IsLocalRing.ResidueField v.val)
    let c := fun x: B => ∃ d: ℕ, 0 < d ∧ x ^ (p ^ d)=x
    let geom := {g: Γ | ∀ x, c x → g x=x}
    let W := {g: Γ | ∃ d: ℕ, (∀ x, c x → g x=x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ) (ρ: Γ → L)
      (V: P → ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := fun v: P => (V v).valuation.Completion
    let O := fun v: P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x: B) => (↑(WithVal.toVal (V v).valuation x): E v)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a: M (E v) | ∃ b, desc b ∧ ∀ i j, a i j=inc v (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let U := {v: P | ∀ g∈(V v).inertiaSubgroup F, C g.val ∧ ρ g.val=1}
    let stable := fun Y: Submodule k (I → k) =>
      ∀ g∈W, C g → ∀ x∈Y, (ρ g).val.val.mulVec x∈Y
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    D ≠ ∅ → p ≠ l → 0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    (∀ g∈W, ∀ a∈W, (ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) →
    (∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) geom) →
    (∃ A: Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
      ∀ g∈W, ∀ i j, (ρ g).val.val i j∈A) →
    let elliptic := ∃ R: Finset L, ∀ b: L,
      (∀ g∈W, b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
      ∃ a∈R, b*a⁻¹∈Subgroup.center L ∧ ∀ g, act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    (∀ v, (V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
    (∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y') → ¬elliptic →
    ∃ (b c:X) (a:L) (G₀:Subgroup (M B)ˣ) (L₀:Subgroup (M k)ˣ) (ψ:Γ → L₀),
      let wt := fun i => pair b (u i)
      let D₀ := D.filter fun d => pair b d.2=0
      fix c ∧ (∀ g i, wt (τ g i)=wt i) ∧ D₀ ≠ D ∧
      (∀ d∈pos, 0 ≤ pair d.1 c ∧ 0 ≤ pair b d.2) ∧
      (∀ d∈D, pair d.1 c=0 ↔ pair b d.2=0) ∧
      (∀ x, x∈G₀ ↔ (x∈G ∧ (∀ i j, deg c i ≠ deg c j → x.val i j=0))) ∧
      (∀ x, x∈L₀ ↔ (x∈L ∧ (∀ i j, wt i ≠ wt j → x.val i j=0))) ∧
      model B G₀ w D₀ ∧ model k L₀ u (D₀.image Prod.swap) ∧
      (∀ g∈W, (ψ g).val.val=a.val.val * (ρ g).val.val * act g a.val.inv) ∧
      ∃ R:Finset L₀, ∀ x:L₀,
        (∀ g∈W, x.val.val * (ψ g).val.val=(ψ g).val.val * act g x.val.val) →
        ∃ y∈R, x*y⁻¹∈Subgroup.center L₀ ∧ ∀ g, act g (x*y⁻¹).val.val=(x*y⁻¹).val.val) := by
  classical
  intro p l n r hp hl F k hF hRat hFun hk hPad hAlg hak ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hD hpl hn heq hG hL hr ho hh hd hpL hpG hco hcon hfin elliptic hv hu hs hne
  let : CharZero k := ι.toRingHom.charZero
  obtain ⟨E₀,hc,he,ht,hne'⟩ := NEl.mkE p (V:=V) hv σ τ ρ ho (fun g => (hd g).1) hco hs hne
  have hov : NEl.Over τ L E₀ := by
    constructor
    · intro g
      obtain ⟨z,hz,heq⟩ := ht g
      exact ⟨(ρ z).val,(ρ z).property,(he _).mpr ⟨z,hz,by rw [heq]⟩⟩
    · intro x hx
      obtain ⟨g,_,rfl⟩ := (he _).mp hx
      exact ⟨g,_,(ρ g).property,rfl⟩
  have hm : SatakeData.model G w D := hG
  have hm' : SatakeData.model L u (D.image Prod.swap) := hL
  have hh' : ∀ g i, grade w h (σ g i) = grade w h i := hh
  have hr' : ∀ d∈D, pairing d.1 h ≠ 0 := hr
  have hp' : ∀ g i j, pairing (w (σ g i)) (u (τ g j)) = pairing (w i) (u j) :=
    fun g => (hd g).2.2.2.1
  have hns : NEl.Respect τ L := fun g => (hd g).2.2.1
  obtain ⟨b,a,⟨ha,hb,hdb,⟨d,hD',hnz⟩,fit⟩,hR⟩ :=
    NEl.least_levi (NEl.reduce_all σ τ w u h) hm hm' hr' hh' hp' hns hov hc hne'
  obtain ⟨hfix,hpos,hiff,hg₀,hl₀⟩ := NEl.levi_dual hm hm' σ τ hp' hb hdb
  obtain ⟨ψ,hψ,hell⟩ := NEl.back p τ ρ ht ha hns he fit hR
  have ew : (fun i => pair b (u i)) = grade u b := funext fun i => pair_flip _ _
  have hw : ∀ g i, pair b (u (τ g i)) = pair b (u i) := fun g i =>
    (pair_flip b _).trans ((hb g i).trans (pair_flip _ b))
  refine ⟨b,dualHeight u b,⟨a,ha⟩,NEl.leviGroup G (grade w (dualHeight u b)),
    NEl.leviGroup L (grade u b),ψ,hfix,hw,?_,hpos,hiff,fun _ => Iff.rfl,
    ?_,hg₀,hl₀,hψ,hell⟩
  swap
  · rw [←ew]
    exact fun x => Iff.rfl
  intro eq
  apply hnz
  have hm : d ∈ D.filter (fun d => pairing b d.2 = 0) := by
    change d ∈ D.filter (fun d => pair b d.2 = 0)
    rwa [eq]
  exact (pair_flip _ _).trans (Finset.mem_filter.mp hm).2
