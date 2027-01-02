-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.KernelIso in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 34eecc69378bdd07b39fd8b2f22c56e254b51853.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.BaseIso
namespace IsoPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity PinKernel PinWord FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] [IsAlgClosed K] {n m r : ℕ}
    {G : Subgroup (Sq K n)ˣ} {F : Subgroup (Sq K m)ˣ}
    {T : TorusChart r G} {S : TorusChart r F}
    {w : Fin n → Xr r} {d : Fin m → Xr r} {R : Finset (Xr r × Xr r)}
    {Δ : Finset (Xr r)} {c : Xr r → Xr r}
    {p : Xr r → Sq K n} {q : Xr r → Sq K m}
    {U V : Xr r → K → G} {Y Z : Xr r → K → F}
    {H H' : Weight r →+ ℤ}


open PinDense
open PinPair (diag stage get_diag ev_nil ev_byConj GeneratorDense)
variable {I : Type} {P Q : I → K → G × F}
abbrev fst (G : Type) (F : Type) [Group G] [Group F] : G × F →* G := MonoidHom.fst G F
abbrev snd (G : Type) (F : Type) [Group G] [Group F] : G × F →* F := MonoidHom.snd G F

def fiber (J : Subgroup (G × F)) : Subgroup F where
  carrier := {y | (1,y) ∈ J}
  one_mem' := J.one_mem
  mul_mem' := by
    intro x y hx hy
    change (1,x) ∈ J at hx
    change (1,y) ∈ J at hy
    change (1,x*y) ∈ J
    simpa using J.mul_mem hx hy
  inv_mem' := by
    intro x hx
    change (1,x) ∈ J at hx
    change (1,x⁻¹) ∈ J
    simpa using J.inv_mem hx

lemma first_ne {z : G × F} (hd : z ∈ pairedT G F w d) (i : Fin n) :
    diag (fst G F) z i ≠ 0 := by
  obtain ⟨t,ht,_⟩ := hd
  change z.1.val.val i i ≠ 0
  rw [ht,tor,Matrix.diagonal_apply_eq]
  exact Units.ne_zero _

lemma second_monomial (hg : Model G w R) (F : Subgroup (Sq K m)ˣ) (d : Fin m → Xr r) (j : Fin m) :
    ∃ e : Fin n → ℤ, ∀ z ∈ pairedT G F w d,
      diag (snd G F) z j = ∏ i, diag (fst G F) z i ^ e i := by
  obtain ⟨e,he⟩ := hg.2.2.2.1 (d j)
  refine ⟨e,?_⟩
  rintro z ⟨t,ht,ht'⟩
  change z.2.val.val j j = ∏ i, z.1.val.val i i ^ e i
  rw [ht,ht']
  simp only [tor,Matrix.diagonal_apply_eq]
  have hz : PinMatrix.ev t (d j) =
      ∏ i, (PinMatrix.ev t (w i)) ^ e i := by
    rw [show d j = (fun a => ∑ i, e i * w i a) from funext he]
    exact PinMatrix.ev_prod_lemma Finset.univ w e t
  have hd := congrArg Units.val hz
  simpa only [PinMatrix.ev,Units.coe_prod,Units.val_zpow_eq_zpow_val] using hd


def groupOf (w : Fin n → Xr r) (d : Fin m → Xr r) (P Q : I → K → G × F) :=
  Subgroup.closure (gens (pairedT G F w d) P Q)

theorem pivot (hg : Model G w R)
    (s : Xr r) (h : Rules (pairedT G F w d) P Q)
    (hl : ∀ i a, Lower (height w s) (Q i a).1.val.val ∧ Lower (height d s) (Q i a).2.val.val)
    (hr : ∀ i a, Upper (height w s) (P i a).1.val.val ∧ Upper (height d s) (P i a).2.val.val)
    (hv : ∀ i, (∃ p, Along (fun a => (Q i a).1) p) ∧ (∃ p, Along (fun a => (Q i a).2) p))
    (y : F) (hy : (1,y) ∈ Subgroup.closure (gens (pairedT G F w d) P Q)) : Pivot (height d s) (Matrix.toLin' y.val.val) := by
  have hf := stage (fst G F) (height w s) h (by
    rintro d ⟨t,ht,_⟩
    exact get_diag (z := d.1) ht)
    (fun i a => (hl i a).1) (fun i a => (hr i a).1) (fun i => (hv i).1)
  have hs := stage (snd G F) (height d s) h (by
    rintro d ⟨t,_,ht⟩
    exact get_diag (z := d.2) ht)
    (fun i a => (hl i a).2) (fun i a => (hr i a).2) (fun i => (hv i).2)
  have h1 (i j : Fin n) : PinPair.m (fst G F) (1,y) i j = if i = j then 1 else 0 :=
    Matrix.one_apply
  exact pivot_of_rows (kernel_pivot (z := ((1 : G),y)) h hy hf hs h1 (fun _ hd => first_ne hd)
    (second_monomial hg F d))


theorem torus_second (hg : Model G w R) {t : Fin r → Kˣ} {g : F}
    (ht : g.val.val = tor d t) : ∃ x : G, (x,g) ∈ pairedT G F w d := by
  obtain ⟨x,hx,he⟩ := hg.2.2.2.2.1 t
  exact ⟨⟨x,hx⟩,t,he,ht⟩

theorem paired_grading (hg : Model G w R) (hf : Model F d R) (s : Xr r)
    (P Q : I → K → G × F) :
    Grading (natural (fiber (Subgroup.closure (gens (pairedT G F w d) P Q)))) (height d s) (powers (k := K)) := by
  let J := Subgroup.closure (gens (pairedT G F w d) P Q)
  let N := fiber J
  refine ⟨powers_sep,?_⟩
  intro t y
  let u : Fin r → Kˣ := fun j => t ^ s j
  obtain ⟨g0,hg0,hval⟩ := hf.2.2.2.2.1 u
  let g : F := ⟨g0,hg0⟩
  obtain ⟨x,hx⟩ := torus_second hg (g := g) (t := u) hval
  have hxg : (x,g) ∈ J := Subgroup.subset_closure (Or.inl hx)
  have hmem : g⁻¹ * y.val * g ∈ N := by
    have hy : ((1 : G),y.val) ∈ J := y.property
    change (1,g⁻¹ * y.val * g) ∈ J
    simpa using J.mul_mem (J.mul_mem (J.inv_mem hxg) hy) hxg
  let z : N := ⟨_,hmem⟩
  have heq : y.val * g = g * z.val := by
    change y.val * g = g * (g⁻¹ * y.val * g)
    rw [← mul_assoc g,mul_inv_cancel_left]
  have hmat : y.val.val.val * g.val.val = g.val.val * z.val.val.val :=
    congrArg (fun b : F => b.val.val) heq
  have hscale : scale (height d s) (powers t) = Matrix.toLin' g.val.val := by
    apply LinearMap.ext
    intro v
    funext i
    change _ = (Matrix.mulVec g0.val v) i
    rw [hval,tor,Matrix.mulVec_diagonal]
    have H : (∏ j, u j ^ d i j) = t ^ height d s i := by
      unfold u height
      simp_rw [← zpow_mul,mul_comm (s _)]
      exact PinMatrix.prod_zpow_sum _ _ _
    rw [H]
    rfl
  refine ⟨z,?_⟩
  intro v
  rw [hscale]
  change Matrix.toLin' y.val.val.val (Matrix.toLin' g.val.val v) =
    Matrix.toLin' g.val.val (Matrix.toLin' z.val.val.val v)
  rw [← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply,hmat]

theorem unipotent (hg : Model G w R) (hf : Model F d R)
    (s : Xr r) (h : Rules (pairedT G F w d) P Q)
    (hl : ∀ i a, Lower (height w s) (Q i a).1.val.val ∧ Lower (height d s) (Q i a).2.val.val)
    (hr : ∀ i a, Upper (height w s) (P i a).1.val.val ∧ Upper (height d s) (P i a).2.val.val)
    (hv : ∀ i, (∃ p, Along (fun a => (Q i a).1) p) ∧ (∃ p, Along (fun a => (Q i a).2) p))
    (y : F) (hy : (1,y) ∈ Subgroup.closure (gens (pairedT G F w d) P Q)) : (y.val.val-1)^m = 0 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_pow,map_sub,Matrix.toLin'_one,map_zero]
  exact PinKernel.unipotent (paired_grading hg hf s P Q)
    (fun z => pivot hg s h hl hr hv z.val z.property) ⟨y,hy⟩

open MvPolynomial

def SndDense (J : Subgroup (G × F)) :=
  ∀ p : Reg m K, (∀ y : F, (∃ x, (x,y) ∈ J) → ev p y.val = 0) →
    ∀ y : F, ev p y.val = 0

def closedFiber (J : Subgroup (G × F)) : Subgroup F :=
  (PinDense.hull ((fiber J).map F.subtype)).comap F.subtype

theorem normal_closedFiber {J : Subgroup (G × F)} (hd : SndDense J) :
    (closedFiber J).Normal := by
  constructor
  intro z hz y
  change z.val ∈ PinDense.hull ((fiber J).map F.subtype) at hz
  change (y.val * z.val * y.val⁻¹) ∈ PinDense.hull ((fiber J).map F.subtype)
  intro p hp
  rw [← ev_right,← ev_left]
  apply hz
  rintro _ ⟨u,hu,rfl⟩
  rw [ev_left,ev_right]
  change ev p (y.val * u.val * y.val⁻¹) = 0
  rw [← ev_byConj]
  apply hd
  rintro g ⟨x,hx⟩
  rw [ev_byConj]
  have he : ((1 : G),g*u*g⁻¹) ∈ J := by
    change ((1 : G),u) ∈ J at hu
    simpa using J.mul_mem (J.mul_mem hx hu) (J.inv_mem hx)
  exact hp _ ⟨g*u*g⁻¹,he,rfl⟩

theorem closedFiber_unipotent {J : Subgroup (G × F)}
    (hu : ∀ y : F, (1,y) ∈ J → (y.val.val-1)^m = 0) :
    ∀ z ∈ closedFiber J, (z.val.val-1)^m = 0 := by
  intro z hz
  change z.val ∈ PinDense.hull ((fiber J).map F.subtype) at hz
  ext i j
  rw [Matrix.zero_apply,← ev_nil]
  apply hz
  rintro _ ⟨y,hy,rfl⟩
  rw [ev_nil]
  change ((y.val.val - 1)^m) i j = 0
  rw [hu y hy,Matrix.zero_apply]

theorem fiber_trivial_of_dense (hg : Model F d R) {J : Subgroup (G × F)}
    (hd : SndDense J) (hu : ∀ y : F, (1,y) ∈ J → (y.val.val-1)^m = 0) :
    fiber J = ⊥ := by
  have h := hg.2.2.1 (closedFiber J) (normal_closedFiber hd) (closedFiber_unipotent hu)
  apply le_bot_iff.mp
  rw [← h]
  intro y hy
  exact PinDense.le_hull _ (show y.val ∈ (fiber J).map F.subtype from ⟨y,hy,rfl⟩)

theorem snd_dense_of_generators (hg : Model G w R) (hd : GeneratorDense d Δ Y Z) :
    SndDense (J w d Δ U V Y Z) := by
  have hle : Subgroup.closure (generators (TSet F d) Δ Y Z) ≤
      (J w d Δ U V Y Z).map (snd G F) := by
    apply (Subgroup.closure_le _).mpr
    rintro m (⟨t,ht⟩|⟨x,hx,s,h⟩)
    · obtain ⟨u,hu⟩ := torus_second hg ht
      exact ⟨(u,m),Subgroup.subset_closure (Or.inl hu),rfl⟩
    · let i : ↥Δ := ⟨x,hx⟩
      rcases h with rfl|rfl
      · exact ⟨pairCurves Δ U Y i s,
          Subgroup.subset_closure (Or.inr (Or.inl ⟨i,s,rfl⟩)),rfl⟩
      · exact ⟨pairCurves Δ V Z i s,
          Subgroup.subset_closure (Or.inr (Or.inr ⟨i,s,rfl⟩)),rfl⟩
  intro p hp
  apply hd p
  intro y hy
  obtain ⟨⟨x,z⟩,hx,hz⟩ := hle hy
  change z = y at hz
  exact hp y ⟨x,hz ▸ hx⟩

theorem fst_dense_of_generators (hf : Model F d R) (hd : GeneratorDense w Δ U V) :
    ∀ p : MP K n, (∀ y : J w d Δ U V Y Z, MvPolynomial.eval (point y.val.1.val) p = 0) →
      ∀ x : G, MvPolynomial.eval (point x.val) p = 0 := by
  have hle : Subgroup.closure (generators (TSet G w) Δ U V) ≤
      (J w d Δ U V Y Z).map (fst G F) := by
    apply (Subgroup.closure_le _).mpr
    rintro m (⟨t,ht⟩|⟨x,hx,s,h⟩)
    · obtain ⟨u,hu,he⟩ := hf.2.2.2.2.1 t
      exact ⟨(m,⟨u,hu⟩),Subgroup.subset_closure (Or.inl ⟨t,ht,he⟩),rfl⟩
    · let i : ↥Δ := ⟨x,hx⟩
      rcases h with rfl|rfl
      · exact ⟨pairCurves Δ U Y i s,
          Subgroup.subset_closure (Or.inr (Or.inl ⟨i,s,rfl⟩)),rfl⟩
      · exact ⟨pairCurves Δ V Z i s,
          Subgroup.subset_closure (Or.inr (Or.inr ⟨i,s,rfl⟩)),rfl⟩
  intro p hp
  apply hd p
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hle hx
  exact hp ⟨z,hz⟩


end
end IsoPair
