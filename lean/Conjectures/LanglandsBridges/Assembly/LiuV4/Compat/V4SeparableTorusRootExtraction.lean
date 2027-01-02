-- Adapted from the community proof Conjectures.LanglandsBridges.V4SeparableTorusRootExtraction in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob a2725880b851ac758382492b1bef7f0237777eaa.
-- Import paths point to the compatible assembly copies.
import Mathlib
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Conjugacy
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.Stage2
import Conjectures.LanglandsBridges.V4GeometricNormalPSubgroups
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Weyl

noncomputable section
namespace RootS
open LiuWeyl LiuWeyl.WY SatakeData
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

def pairs (G : Subgroup (M k n)ˣ) (w : Fin n → Lattice r) :
    Set (Lattice r × Lattice r) :=
  {d | root G w d.1 ∧ pairing d.1 d.2 = 2 ∧ ∃ g ∈ G, ∀ t : Fin r → kˣ,
    g.val * tor w t * g.inv = tor w (fun i => t i / chi t d.1 ^ d.2 i)}

lemma finite_pairs [IsAlgClosed k]
    (hs : ∀ a:Lattice r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j) :
    (pairs G w).Finite := by
  apply Set.Finite.of_finite_image (f := Prod.fst)
  · apply (Set.finite_range (fun i : Fin n × Fin n => w i.1 - w i.2)).subset
    rintro _ ⟨d,⟨⟨_,x,h⟩,_⟩,rfl⟩
    by_contra hn
    apply h.1
    ext i j
    by_contra he
    exact hn ⟨(i,j),h.2.1 _ _ he⟩
  rintro ⟨a,b⟩ ⟨_,hb,g,_,hg⟩ ⟨c,d⟩ ⟨_,hd,f,_,hf⟩ heq
  change a = c at heq
  subst c
  exact Prod.ext rfl (PinMatrix.coroot_unique (a:=a) (b:=b) (c:=d) hs hb hd g f hg hf)

def Data (D : Finset (Lattice r × Lattice r)) : Prop :=
    (∀ d∈D,pairing d.1 d.2=2) ∧
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) ∧
    (∀ d∈D,∀ e∈D,
      (e.1 - pairing e.1 d.2 • d.1,e.2 - pairing d.1 e.2 • d.2)∈D) ∧
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2)

lemma twice_ne {a b : Lattice r} (he : pairing a b = 2) :
    a ≠ (2:ℤ) • a ∧ b ≠ (2:ℤ) • b := by
  have h (x : Lattice r) (hx : x = (2:ℤ) • x) : x = 0 := by
    rw [two_zsmul] at hx
    exact (add_left_cancel (show x+x=x+0 from hx.symm.trans (add_zero _).symm))
  constructor
  · intro e
    rw [h _ e] at he
    simp [pairing] at he
  intro e
  rw [h _ e] at he
  simp [pairing] at he

lemma model_data [IsAlgClosed k] (hG : model G w D) : Data D := by
  have hm : PinBundle.Model G w D := hG
  obtain ⟨T,ht⟩ := PinLines.torus hm
  have gr := PinLines.geom hm
  have red := FL.roots_reduced T gr.2.1 gr.1 (fun {_} {_} hu => PinLines.full gr hu)
  have hp (d : Lattice r × Lattice r) (hd : d ∈ D) : pairing d.1 d.2 = 2 :=
    PinHeight.pair_of_mem hm hd
  have hc (a b v : Lattice r) (he : (a,b) ∈ D) (hv : 0 < pairing b v) :
      a ∈ PinHeight.chamber T (PinHeight.gram D v) :=
    ⟨(PinHeight.mem_root hm ht).mpr ⟨_,he⟩, (PinHeight.gram_sign hm he v).1.mpr hv⟩
  refine ⟨hp,?_,?_,?_⟩
  · rintro ⟨a,b⟩ hd ⟨c,d⟩ he (e|e)
    · change a = c at e
      subst c
      exact Prod.ext rfl (PinHeight.unique hm hd he)
    change b = d at e
    subst d
    have hpos : 0 < pairing b a := by rw [pair_flip, hp (a,b) hd]; decide
    exact Prod.ext (PinExtreme.cor_unique hm ht (hc _ _ _ hd hpos) hd (hc _ _ _ he hpos) he) rfl
  · rintro ⟨a,b⟩ hd ⟨c,d⟩ he
    have e := PinHeight.closed_pairs hm hd he
    change (c - pairing c b • a, d - pairing a d • b) ∈ D
    rw [pair_flip a d]
    exact e
  rintro ⟨a,b⟩ hd ⟨c,d⟩ he
  have h2 : pairing a b = 2 := hp (a,b) hd
  have hpos : 0 < pairing b a := by rw [pair_flip,h2]; decide
  have hn := twice_ne h2
  constructor
  · intro e
    change c = (2:ℤ) • a at e
    have eq := red c ((PinHeight.mem_root hm ht).mpr ⟨_,he⟩)
      a ((PinHeight.mem_root hm ht).mpr ⟨_,hd⟩) 1 2 (by decide) (by decide) (by rw [one_smul,e])
    exact hn.1 (eq.symm.trans e)
  intro e
  change d = (2:ℤ) • b at e
  have hv : 0 < pairing d a := by
    rw [e,two_zsmul]
    simpa only [pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib] using add_pos hpos hpos
  have eq := PinExtreme.dual_reduced hm ht (hc a b a hd hpos) hd
    (d:=d) ⟨c,he,hv⟩ 2 (by decide) e
  exact hn.2 (eq.symm.trans e)
end RootS
end


namespace RootS
open LiuWeyl LiuWeyl.WY SatakeData
lemma mkData {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ}
    {G : Subgroup (M k n)ˣ} {w : Fin n → Lattice r}
    (hi : ∀ f h, vanish G (f*h) → vanish G f ∨ vanish G h)
    (hc : ∀ g : (M k n)ˣ, (∀ f, vanish G f → MvPolynomial.eval (coord g.val g.inv) f = 0) → g ∈ G)
    (hr : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^n = 0) → N = ⊥)
    (hs : ∀ a : Lattice r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j)
    (ht : ∀ t : Fin r → kˣ, ∃ g ∈ G, g.val = tor w t)
    (hm : ∀ g ∈ G, (∀ t : Fin r → kˣ, Commute g.val (tor w t)) → ∃ t, g.val = tor w t) :
    ∃ D, Data D ∧ model G w D := by
  classical
  have hf := finite_pairs (G:=G) hs
  have h : model G w hf.toFinset :=
    ⟨hi,hc,hr,hs,ht,hm,fun a b => hf.mem_toFinset⟩
  exact ⟨_,model_data h,h⟩
end RootS


namespace TorBasis
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC SatakeData
open NPGroupRoute NPGroupRoute.MaxWeights NPHypFib NPHypFib.MatrixAssembly
variable {k : Type} [Field k] {n : ℕ} {H : Subgroup (M k n)ˣ}

lemma frame_eq (H : Subgroup (M k n)ˣ) (b : (M k n)ˣ) :
    mats (H.map (MulAut.conj b⁻¹).toMonoidHom) = frame (mats H) b := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    change changeMat b (changeMat b⁻¹ y.val) ∈ mats H
    rw [change_forth]
    exact mats_mem hy
  intro h
  change changeMat b x ∈ mats H at h
  obtain ⟨y,hy,e⟩ := h
  refine ⟨_,⟨y,hy,rfl⟩,?_⟩
  change changeMat b⁻¹ y.val = x
  rw [e,change_back]

lemma vanRename (p : P k n) :
    vanish H (MvPolynomial.rename (fun i => (true,i)) p) ↔ WG.zero (mats H) p := by
  constructor
  · rintro h _ ⟨g,hg,rfl⟩
    have e := h g hg
    rw [MvPolynomial.eval_rename] at e
    exact e
  intro h g hg
  rw [MvPolynomial.eval_rename]
  exact h _ (mats_mem hg)

lemma into_irred (hirr : ∀ f g, vanish H (f*g) → vanish H f ∨ vanish H g) :
    irred (mats H) := by
  intro p q h
  rw [←vanRename,map_mul] at h
  rw [←vanRename,←vanRename]
  exact hirr _ _ h

lemma into_closed
    (hcl : ∀ g : (M k n)ˣ, (∀ f, vanish H f → MvPolynomial.eval (coord g.val g.inv) f = 0) → g ∈ H) :
    WG.closed (mats H) := by
  intro x hx hp
  refine ⟨hx.unit,hcl _ ?_,rfl⟩
  intro f hf
  have he := TcV.vanPair hp hx f hf
  rw [TcV.pairEv,MvPolynomial.aeval_eq_eval,←hx.unit_spec,TcV.un_inv] at he
  exact he

lemma from_irred (hi : irred (mats H)) (f g : MvPolynomial (Bi n) k) (hf : vanish H (f*g)) :
    vanish H f ∨ vanish H g := by
  have hh := irred_rational hi (fun _ h => (group H).det h) (rat_eval f) (rat_eval g)
  have hem (p : MvPolynomial (Bi n) k) :
      vanish H p ↔ ∀ x ∈ mats H, MvPolynomial.eval (coord x x⁻¹) p = 0 := by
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

lemma from_closed (h : WG.closed (mats H)) (x : (M k n)ˣ)
    (hx : ∀ p, vanish H p → MvPolynomial.eval (coord x.val x.inv) p = 0) : x ∈ H := by
  have hm : x.val ∈ mats H := by
    apply h x.val x.isUnit
    intro f hf
    have he := hx _ ((vanRename f).mpr hf)
    rw [MvPolynomial.eval_rename] at he
    rw [ev_self]
    exact he
  obtain ⟨y,hy,e⟩ := hm
  exact (show y=x from Units.ext e) ▸ hy

lemma transport
    (hcl : ∀ g : (M k n)ˣ, (∀ f, vanish H f → MvPolynomial.eval (coord g.val g.inv) f = 0) → g ∈ H)
    (hirr : ∀ f g, vanish H (f*g) → vanish H f ∨ vanish H g)
    (hred : ∀ N : Subgroup H, N.Normal → (∀ g∈N, (g.val.val-1)^n = 0) → N = ⊥)
    (b : (M k n)ˣ) :
    let G := H.map (MulAut.conj b⁻¹).toMonoidHom
    (∀ f g, vanish G (f*g) → vanish G f ∨ vanish G g) ∧
    (∀ g : (M k n)ˣ, (∀ f, vanish G f → MvPolynomial.eval (coord g.val g.inv) f = 0) → g ∈ G) ∧
    (∀ N : Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n = 0) → N = ⊥) := by
  intro G
  refine ⟨from_irred ?_,from_closed ?_,?_⟩
  · rw [frame_eq]
    exact frame_irred (into_irred hirr) (units_sub (group H) (Set.Subset.refl _)) b
  · rw [frame_eq]
    exact frame_closed (into_closed hcl) b
  intro N hn hp
  let e : H ≃* G := H.equivMapOfInjective (MulAut.conj b⁻¹).toMonoidHom
    (MulAut.conj b⁻¹).injective
  let A := N.comap e.toMonoidHom
  have hA : A.Normal := by infer_instance
  have hbot : A = ⊥ := by
    apply hred A hA
    intro x hx
    have h0 := hp (e x) hx
    change (changeMat b⁻¹ x.val.val - 1)^n = 0 at h0
    have hf : changeMat b⁻¹ (x.val.val - 1) = changeMat b⁻¹ x.val.val - 1 := by
      rw [changeMat,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Units.mul_inv]
      rfl
    rw [←hf,←change_pow] at h0
    rw [← change_forth b ((x.val.val-1)^n),h0]
    simp [changeMat]
  apply (Subgroup.eq_bot_iff_forall N).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [(Subgroup.eq_bot_iff_forall A).mp hbot x hy,map_one]
end TorBasis


noncomputable section
namespace TorBasis
open LiuWeyl LiuWeyl.WY LiuWeyl.WG SatakeData
variable {k : Type} [Field k] {n r : ℕ} {G : Set (M k n)}

lemma basis [IsAlgClosed k] (hg : GroupData G) :
    ∃ (r : ℕ) (u : Fin n → Lattice r),
    (∀ a:Lattice r,∃ e:Fin n→ℤ,∀ j,a j = ∑ i,e i * u i j) ∧
    (∀ j, co G (fun i => u i j)) ∧ (∀ v, co G v → ∃ b, grade u b = v) := by
  classical
  let U := coSubmodule hg
  let : Module.Free ℤ ((Fin n → ℤ) ⧸ U) := co_free hg
  obtain ⟨s,hs⟩ := Module.projective_lifting_property U.mkQ LinearMap.id U.mkQ_surjective
  let r := Module.finrank ℤ U
  let b : Module.Basis (Fin r) ℤ U := Module.finBasis ℤ U
  let u : Fin n → Lattice r := fun i j => (b j).val i
  refine ⟨r,u,?_,fun j => (b j).property,?_⟩
  · let t := (LinearMap.id : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) - s.comp U.mkQ
    have ht (x) : t x ∈ U := by
      have h : U.mkQ (s (U.mkQ x)) = U.mkQ x := DFunLike.congr_fun hs (U.mkQ x)
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      change U.mkQ (x-s (U.mkQ x)) = 0
      rw [map_sub,h,sub_self]
    let π := t.codRestrict U ht
    have hπ (y : U) : π y.val = y := by
      apply Subtype.ext
      change y.val-s (U.mkQ y.val)=y.val
      have hz : U.mkQ y.val=0 := by
        rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact y.property
      rw [hz,map_zero,sub_zero]
    intro a
    let φ := (b.constr ℤ a).comp π
    refine ⟨fun i => φ (Pi.single i 1),?_⟩
    intro j
    have ex : ∑ i, u i j • (Pi.single i 1 : Fin n → ℤ) = (b j).val := by
      ext i
      simp [u,Finset.sum_apply,Pi.single_apply]
    have he : φ (b j).val = a j := by rw [LinearMap.comp_apply,hπ,Module.Basis.constr_basis]
    rw [← he,← ex,map_sum]
    simp only [map_smul]
    simp only [smul_eq_mul,mul_comm]
  · intro v hv
    let x : U := ⟨v,hv⟩
    refine ⟨b.repr x,funext fun i => ?_⟩
    have he := congrArg (fun y : U => y.val i) (b.sum_repr x)
    simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply] at he
    simp only [smul_eq_mul] at he
    simpa only [SatakeData.grade,pairing,u,mul_comm] using he

lemma tor_in (hg : GroupData G) (u : Fin n → Lattice r)
    (hc : ∀ j, co G (fun i => u i j)) (t : Fin r → kˣ) : tor u t ∈ G := by
  have h (s : Finset (Fin r)) :
      Matrix.diagonal (fun i => ((∏ j ∈ s,t j ^ u i j : kˣ):k)) ∈ G := by
    induction s using Finset.induction_on with
    | empty => simpa using hg.one
    | @insert j s hj ih =>
      have hm := (hg.group _ (hc j (t j))).2.2 _ ih
      simpa only [Finset.prod_insert hj,pt,Matrix.diagonal_mul_diagonal,Units.val_mul] using hm
  exact h Finset.univ

end TorBasis
end

noncomputable section
namespace TorBasis
open LiuWeyl LiuWeyl.WY LiuWeyl.WG NPGroupRoute.MaxWeights SatakeData

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

lemma diag_units (hg : GroupData G) {x : M k n} (hx : x∈G) (hd : WY.diag x) :
    ∃ a : Fin n → kˣ, dm a = x := by
  have hu := (hg.group x hx).1
  rw [diag_eq hd,Matrix.isUnit_diagonal,Pi.isUnit_iff] at hu
  exact ⟨fun i => (hu i).unit,(diag_eq hd).symm⟩

lemma mon_torsion (hg : GroupData G) (hc : WG.closed G)
    (z : ExpVec n) (hz : ∀ f : ExpVec n →ₗ[ℤ] ℤ, co G (fun i => f (axis i)) → f z=0) :
    ∃ m : ℕ, 0 < m ∧ ∀ a : Fin n → kˣ, dm a ∈ G → mon a z ^ m = 1 := by
  classical
  obtain ⟨B,hB⟩ := finite_relations hg hc
  have step (R : Finset (ExpVec n)) : ∃ m : ℕ, 0 < m ∧
      (consequence R z → (m : ℤ) • z ∈ Submodule.span ℤ (↑R : Set (ExpVec n))) := by
    by_cases h : consequence R z
    · obtain ⟨m,hm,hm'⟩ := of_consequence _ _ h
      exact ⟨m,hm,fun _ => hm'⟩
    · exact ⟨1,one_pos,fun e => (h e).elim⟩
  choose m pos factor using step
  refine ⟨∏ R ∈ B.powerset,m R, Finset.prod_pos fun R _ => pos R, ?_⟩
  intro a ha
  let R := B.filter (fun x => mon a x = 1)
  have hcon : consequence R z := by
    intro f hf
    apply hz f
    intro c
    have h : dm a ∈ frame G 1 := by rwa [frame_one]
    have e := hB 1 a (fun i => c ^ f (axis i)) h (fun y hy he => by
      rw [mon_lin,hf y (Finset.mem_filter.mpr ⟨hy,he⟩),zpow_zero])
    rw [frame_one] at e
    exact e
  obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem m (Finset.mem_powerset.mpr
    (show R ⊆ B from Finset.filter_subset _ _))
  have he := mon_span (u:=a) (R:=R) (fun _ hh => (Finset.mem_filter.mp hh).2) (factor R hcon)
  rw [mon_zsmul,zpow_natCast] at he
  rw [hb,pow_mul,he,one_pow]

def monP (z : ExpVec n) : P k n :=
  ∏ i, MvPolynomial.X (i,i) ^ (z i).toNat

lemma monP_eval (a : Fin n → kˣ) (z : ExpVec n) :
    MvPolynomial.eval (coords (dm a)) (monP z) = ((∏ i, a i ^ (z i).toNat : kˣ) : k) := by
  simp [monP, map_prod,coords,dm]

lemma monP_eq (a : Fin n → kˣ) (z : ExpVec n) (c : k) :
    MvPolynomial.eval (coords (dm a)) (monP z - MvPolynomial.C c * monP (-z)) = 0 ↔
    (mon a z).val = c := by
  rw [map_sub,map_mul,MvPolynomial.eval_C,monP_eval,monP_eval,sub_eq_zero,
    ← div_eq_iff (Units.ne_zero _)]
  have he : (∏ i, a i ^ (z i).toNat) / (∏ i, a i ^ ((-z) i).toNat) = mon a z := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast,← zpow_natCast,div_eq_mul_inv,← zpow_sub]
    exact congrArg (fun e : ℤ => a i ^ e) (by simp only [Pi.neg_apply];omega)
  rw [← he]
  simp

lemma mon_one (hg : GroupData G) (hc : WG.closed G) (hi : irred G)
    (hd : ∀ x∈G,WY.diag x) (z : ExpVec n)
    (hz : ∀ f : ExpVec n →ₗ[ℤ] ℤ, co G (fun i => f (axis i)) → f z=0)
    (a : Fin n → kˣ) (ha : dm a ∈ G) : mon a z = 1 := by
  classical
  obtain ⟨m,hm,hz'⟩ := mon_torsion hg hc z hz
  let R := Polynomial.nthRootsFinset m (1:k)
  let P : k → WG.P k n := fun c => monP z - MvPolynomial.C c * monP (-z)
  have e : ∃ c∈R, WG.zero G (P c) := by
    by_contra! hn
    apply irr_prod hi R P ⟨_,hg.one⟩ hn
    intro x hx
    obtain ⟨u,rfl⟩ := diag_units hg hx (hd _ hx)
    rw [map_prod]
    have hr : (mon u z).val ∈ R := (Polynomial.mem_nthRootsFinset hm _).mpr (by
      rw [← Units.val_pow_eq_pow_val,hz' u hx,Units.val_one])
    exact Finset.prod_eq_zero hr ((monP_eq u z _).mpr rfl)
  obtain ⟨c,_,h⟩ := e
  have h1 : dm (fun _ : Fin n => (1:kˣ)) ∈ G := by simpa [dm] using hg.one
  have hc1 := (monP_eq _ z c).mp (h _ h1)
  apply Units.ext
  exact ((monP_eq a z c).mp (h _ ha)).trans (by simpa [mon] using hc1.symm)

end TorBasis
end
namespace TorBasis
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC SatakeData
open NPGroupRoute NPGroupRoute.MaxWeights NPHypFib NPHypFib.MatrixAssembly
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {G : Subgroup (M k n)ˣ}

lemma irred_levi (hi : irred (mats G)) (hc : WG.closed (mats G)) {w : Fin n → ℤ}
    (hw : co (mats G) w) : irred (levi (mats G) w) :=
  RPar.irr_block (group G) hi hc hw


omit [IsAlgClosed k] in
lemma pTriv (p : ℕ) [Fact p.Prime] [CharP k p]
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n = 0) → N = ⊥)
    {N : Set (M k n)} (hN : GroupData N) (hng : N ⊆ mats G)
    (hn : ∀ g ∈ mats G, ∀ x ∈ N, ad g x ∈ N)
    (hp : ∀ x ∈ N, ∃ r : ℕ, x^(p^r)=1) : N = {1} := by
  have hk : ringChar k = p := ringChar.eq k p
  have hpr : (ringChar k).Prime := hk.symm ▸ Fact.out
  let A : Subgroup G :=
    { carrier := {x | x.val.val ∈ N}
      one_mem' := hN.one
      mul_mem' := fun hx hy => (hN.group _ hx).2.2 _ hy
      inv_mem' := by
        intro a ha
        change (a.val⁻¹).val ∈ N
        rw [Matrix.coe_units_inv]
        exact (hN.group _ ha).2.1 }
  have hnr : A.Normal := by
    constructor
    intro x hx g
    change g.val.val * x.val.val * (g.val⁻¹).val ∈ N
    rw [Matrix.coe_units_inv]
    exact hn _ (mats_mem g.property) _ hx
  have hbot : A = ⊥ := by
    apply hred A hnr
    intro x hx
    by_cases h : 0 < n
    · obtain ⟨r,hr⟩ := hp x.val.val hx
      apply NPHypFib.uniform_nil h _ hpr
      refine ⟨r,Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val,hk]
      exact hr
    ext i
    exact False.elim (h (Nat.zero_lt_of_lt i.isLt))
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hN.one)
  intro x hx
  obtain ⟨a,ha,rfl⟩ := hng hx
  have he := (Subgroup.eq_bot_iff_forall A).mp hbot ⟨a,ha⟩ hx
  exact congrArg (fun x : G => x.val.val) he

lemma diag_cent (p : ℕ) [Fact p.Prime] [CharP k p]
    (hi : irred (mats G)) (hc : WG.closed (mats G))
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n = 0) → N = ⊥)
    {w : Fin n → ℤ} (hw : co (mats G) w) (hm : NPGroupRoute.MaxWeights.maximal (mats G) w) :
    ∀ x ∈ levi (mats G) w, WY.diag x := by
  classical
  have h := group G
  obtain ⟨e,he,hpow⟩ := uniform_block_power (Fact.out : p.Prime) h hc hw hm
  obtain ⟨U,hU,hsub,hui,hpu,hstable,hfinite⟩ := unipotent_piece p h hw he hpow
  have hsimp := simple_fix_np k p n (mats G) w e U h hi hc hw he hpow hU hsub hui hpu hstable
  obtain ⟨N,hN,hun,hng,hn,hpn⟩ :=
    normal_from_simple p h hU (fun _ hu => (hsub hu).1) hsimp
  have htriv : U = {1} := Set.Subset.antisymm (hun.trans
    (pTriv p hred hN hng hn hpn).le) (Set.singleton_subset_iff.mpr hU.one)
  obtain ⟨V,hvf,hvs,hcov⟩ := NPGroupRoute.NP.finite_cover p h hc he hpow (hfinite htriv)
  obtain ⟨q,hq,hq'⟩ := NPGroupRoute.avoid_finite h hvf.toFinset
    (fun u hmem => hvs (hvf.mem_toFinset.mp hmem))
  have hq0 : ¬WG.zero (levi (mats G) w) q :=
    fun heq => hq ((ev_self _ _).trans (heq _ (levi_group h w).one))
  intro x hx i j hij
  have hz : WG.zero (levi (mats G) w) (MvPolynomial.X (i,j)) := by
    apply irr_cut (irred_levi hi hc hw) hq0
    intro a ha
    obtain ⟨v,hv,hd⟩ := hcov a ha.1
    rw [MvPolynomial.eval_X]
    exact hq' a ha.1.1 ha.2 ⟨v,hvf.mem_toFinset.mpr hv,hd⟩ i j hij
  have he' := hz x hx
  rw [MvPolynomial.eval_X] at he'
  exact he'
end TorBasis


namespace TorBasis
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC SatakeData
open NPGroupRoute NPGroupRoute.MaxWeights NPHypFib NPHypFib.MatrixAssembly
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {G : Subgroup (M k n)ˣ}

lemma same_cent (p : ℕ) [Fact p.Prime] [CharP k p]
    (hi : irred (mats G)) (hc : WG.closed (mats G))
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n = 0) → N = ⊥)
    {w : Fin n → ℤ} (hw : co (mats G) w) (hm : NPGroupRoute.MaxWeights.maximal (mats G) w) :
    ∀ x ∈ levi (mats G) w, ∀ i j, w i = w j → x i i = x j j := by
  classical
  have h := group G
  obtain ⟨e,he,hpow⟩ := uniform_block_power (Fact.out : p.Prime) h hc hw hm
  obtain ⟨d,f,hf,hf'⟩ := local_scalar p he hpow
  have hf0 : ¬WG.zero (levi (mats G) w) f :=
    fun heq => hf ((ev_self _ _).trans (heq _ (levi_group h w).one))
  intro x hx i j hij
  have hz : WG.zero (levi (mats G) w) (MvPolynomial.X (i,i) - MvPolynomial.X (j,j)) := by
    apply irr_cut (irred_levi hi hc hw) hf0
    intro a ha
    let y : M k n := Matrix.of fun i j => if w i = w j then 1 else 0
    have hy : block w y := fun i j hn => ite_eq_right hn
    have hd := diag_cent p hi hc hred hw hm _ ha.1
    have he : Commute y a := (show Commute a y from
      NPGroupRoute.NP.intertwine_diag_pow p hd hd (d:=d) (hf' _ ha.1 ha.2 y hy).eq.symm).symm
    rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_X,sub_eq_zero]
    exact (diag_comm hd).mp he i j (by simp [y,hij])
  have he' := hz x hx
  rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_X,sub_eq_zero] at he'
  exact he'
end TorBasis


noncomputable section
namespace TorBasis
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC SatakeData NPGroupRoute.MaxWeights

variable {k : Type} [Field k] {n r : ℕ}

lemma mon_sum (a : Fin n → kˣ) (s : Finset (Fin r)) (v : Fin r → ExpVec n) :
    mon a (∑ j∈s,v j) = ∏ j∈s,mon a (v j) := by
  induction s using Finset.induction_on with
  | empty => simp [mon]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,mon_add,ih]

lemma recover {G : Set (M k n)} (hg : GroupData G) (hc : WG.closed G)
    (hi : irred G) (hd : ∀ x∈G,WY.diag x) (u : Fin n → Lattice r)
    (hu : ∀ a:Lattice r,∃ e:Fin n→ℤ,∀ j,a j = ∑ i,e i * u i j)
    (hs : ∀ v, co G v → ∃ b, SatakeData.grade u b = v) (x : M k n) (hx : x∈G) :
    ∃ t : Fin r → kˣ, x=tor u t := by
  classical
  obtain ⟨a,rfl⟩ := diag_units hg hx (hd x hx)
  choose e he using hu
  let v : Fin r → ExpVec n := fun j => e (Pi.single j 1)
  have hv (j d : Fin r) : (Pi.single j 1 : Lattice r) d = ∑ i,v j i * u i d := he (Pi.single j 1) d
  refine ⟨fun j => mon a (v j),?_⟩
  apply congrArg Matrix.diagonal
  ext i
  apply congrArg Units.val
  let z := axis i - ∑ j,u i j • v j
  have hz : ∀ f : ExpVec n →ₗ[ℤ] ℤ, co G (fun i => f (axis i)) → f z=0 := by
    intro f hf
    obtain ⟨b,hb⟩ := hs _ hf
    have ha' (i : Fin n) : f (axis i) = ∑ j,u i j * b j := (congrFun hb i).symm
    have hval (j : Fin r) : f (v j) = b j := by
      have ex : ∑ l,v j l • axis l = v j := by
        ext l
        simp [axis,Finset.sum_apply,Pi.single_apply]
      rw [← ex,map_sum]
      simp only [map_smul,ha']
      simp only [smul_eq_mul,Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,← hv]
      simp [Pi.single_apply]
    dsimp only [z]
    rw [map_sub,map_sum,ha']
    simp only [map_smul,hval,smul_eq_mul,sub_self]
  have heq := mon_one hg hc hi hd z hz a hx
  dsimp only [z] at heq
  rw [mon_sub,mon_axis,div_eq_one,mon_sum] at heq
  simpa only [chi,mon_zsmul] using heq

lemma weights [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {G : Subgroup (M k n)ˣ} (hi : irred (mats G)) (hc : WG.closed (mats G))
    (hred : ∀ N : Subgroup G,N.Normal → (∀ g∈N,(g.val.val-1)^n = 0) → N=⊥)
    {w : Fin n → ℤ} (hw : co (mats G) w) (hm : NPGroupRoute.MaxWeights.maximal (mats G) w) :
    ∃ (r : ℕ) (u : Fin n → Lattice r),
    (∀ a:Lattice r,∃ e:Fin n→ℤ,∀ j,a j = ∑ i,e i * u i j) ∧
    (∀ t:Fin r→kˣ,∃ g∈G,g.val=tor u t) ∧
    (∀ g∈G,(∀ t:Fin r→kˣ,Commute g.val (tor u t)) → ∃ t,g.val=tor u t) := by
  let L := levi (mats G) w
  have hl := levi_group (group G) w
  obtain ⟨r,u,hu,hc',hs⟩ := basis hl
  refine ⟨r,u,hu,fun t => (tor_in hl u hc' t).1,?_⟩
  intro g hg hcom
  have hw' : co L w := fun c => ⟨hw c,block_diag (pt_diag w c) w⟩
  obtain ⟨b,hb⟩ := hs w hw'
  have hlg : g.val ∈ L := by
    refine ⟨mats_mem hg,block_commute.mpr fun c => ?_⟩
    rw [← hb,←tor_pow]
    exact hcom _
  exact recover hl (levi_closed hc w) (irred_levi hi hc hw) (diag_cent p hi hc hred hw hm)
    u hu hs _ hlg

end TorBasis
end

namespace TorBasis
open LiuWeyl LiuWeyl.WY LiuWeyl.WG SatakeData NPGroupRoute.MaxWeights
lemma ready {k : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {n : ℕ} {H : Subgroup (M k n)ˣ}
    (hcl : ∀ g : (M k n)ˣ, (∀ f, vanish H f → MvPolynomial.eval (coord g.val g.inv) f = 0) → g ∈ H)
    (hirr : ∀ f g, vanish H (f*g) → vanish H f ∨ vanish H g)
    (hred : ∀ N : Subgroup H, N.Normal → (∀ g∈N, (g.val.val-1)^n = 0) → N = ⊥)
    (b : (M k n)ˣ) {w : Fin n → ℤ} (hw : co (frame (mats H) b) w)
    (hm : maximal (frame (mats H) b) w) :
    ∃ (r : ℕ) (u : Fin n → Lattice r) (D : Finset (Lattice r × Lattice r)), RootS.Data D ∧
      model (H.map (MulAut.conj b⁻¹).toMonoidHom) u D := by
  obtain ⟨hi,hc,hr⟩ := transport hcl hirr hred b
  rw [←frame_eq] at hw hm
  obtain ⟨r,u,hs,ht,hmax⟩ := weights p (into_irred hi) (into_closed hc) hr hw hm
  exact ⟨r,u,RootS.mkData hi hc hr hs ht hmax⟩
end TorBasis

noncomputable section
namespace TorBasis
open LiuWeyl LiuWeyl.WY LiuWeyl.WG NPGroupRoute.MaxWeights SatakeData
variable {k : Type} [Field k] {n : ℕ}

lemma pull {H : Subgroup (M k n)ˣ} (b : (M k n)ˣ) {f : WG.P k n}
    (hf : ¬ WG.zero (frame (mats H) b) f) :
    ∃ q : MvPolynomial (Bi n) k, ¬ vanish H q ∧ ∀ x ∈ H,
    MvPolynomial.eval (coord x.val x.inv) q ≠ 0 → WG.ev (changeMat b⁻¹ x.val) f ≠ 0 := by
  let z := MvPolynomial.bind₁ (WG.left (b⁻¹).val) (MvPolynomial.bind₁ (WG.right ((b⁻¹)⁻¹).val) f)
  let q := MvPolynomial.rename (fun i : IX n => (true,i)) z
  have he (x : (M k n)ˣ) :
      MvPolynomial.eval (coord x.val x.inv) q = WG.ev (changeMat b⁻¹ x.val) f := by
    unfold q
    rw [MvPolynomial.eval_rename]
    change MvPolynomial.eval (coords x.val) z = _
    rw [← WG.ev_self]
    unfold z
    rw [WG.left_eval,WG.right_eval]
    rfl
  refine ⟨q,?_,fun x _ hx => (he x) ▸ hx⟩
  intro hq
  apply hf
  intro y hy
  obtain ⟨x,hx,heq⟩ := hy
  change x.val=changeMat b y at heq
  have hh := hq x hx
  rw [he,heq,change_back,WG.ev_self] at hh
  exact hh

end TorBasis
end

noncomputable section
namespace TorBasis
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC SatakeData NPGroupRoute.MaxWeights
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}

lemma reg_open (p : ℕ) [Fact p.Prime] [CharP k p] {H G : Subgroup (M k n)ˣ}
    (b : (M k n)ˣ) (eG : mats G = frame (mats H) b) (hi : irred (mats G))
    (hc : WG.closed (mats G))
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g∈N,(g.val.val-1)^n = 0) → N=⊥)
    {w : Fin n → ℤ} (hw : co (mats G) w) (hm : maximal (mats G) w) :
    ∃ q : MvPolynomial (Bi n) k, ¬ vanish H q ∧ ∀ x ∈ H,
    MvPolynomial.eval (coord x.val x.inv) q ≠ 0 →
    ∃ g∈mats G, ∃ a : M k n, ad g a = changeMat b⁻¹ x.val ∧ WY.diag a ∧
      (∀ z, Commute z a → block w z) := by
  have h := group G
  obtain ⟨e,he,hpow⟩ := uniform_block_power (Fact.out : p.Prime) h hc hw hm
  have h1 : ¬WG.zero (levi (mats G) w) 1 := fun hh =>
    one_ne_zero ((map_one _).symm.trans (hh _ (levi_group h w).one))
  obtain ⟨f,hf,ho⟩ := NPGroupRoute.open_blocks_np h hi hc hw he hpow h1
  obtain ⟨q,hq,hq'⟩ := pull (H:=H) b (f:=f) (eG ▸ hf)
  refine ⟨q,hq,?_⟩
  intro x hx hx'
  have hy : changeMat b⁻¹ x.val ∈ mats G := by
    rw [eG]
    change changeMat b (changeMat b⁻¹ x.val) ∈ mats H
    rw [NPHypFib.MatrixAssembly.change_forth]
    exact mats_mem hx
  obtain ⟨g,hg,a,⟨ha,_,hcom⟩,heq⟩ := ho _ hy (hq' x hx hx')
  exact ⟨g,hg,a,heq,diag_cent p hi hc hred hw hm _ ha,hcom⟩

end TorBasis
end

noncomputable section
namespace TorDiag
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC NPGroupRoute NPGroupRoute.MaxWeights
variable {k : Type} [Field k] {n : ℕ} {F : Type} [Field F] [Algebra F k]

lemma col_aux (K : IntermediateField F k) (v : Fin n → k) (L : (Fin n → k) →ₗ[k] k)
    (h : L v ≠ 0) : ∃ f : k →ₗ[K] K, L (fun i => ↑(f (v i))) ≠ 0 := by
  classical
  let ι := Module.Free.ChooseBasisIndex K k
  let a : Module.Basis ι K k := Module.Free.chooseBasis K k
  let s : Finset ι := Finset.univ.biUnion fun i => (a.repr (v i)).support
  have e : ∑ t ∈ s, a t • (fun i => (a.coord t (v i) : k)) = v := by
    funext i
    have hs : (a.repr (v i)).support ⊆ s := Finset.subset_biUnion_of_mem (fun l => (a.repr (v l)).support) (Finset.mem_univ i)
    have E := a.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at E
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) E
    exact mul_comm _ _
  by_contra! hz
  apply h
  rw [← e, map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [map_smul, hz, smul_zero]

lemma change_col {x : M k n} {d : Fin n → k} {b : M k n}
    (hx : RPar.sep F x) (hd : ∀ i, d i ∈ separableClosure F k)
    (j : Fin n) (he : ∀ i, (x * b) i j = b i j * d j) (hu : b.det ≠ 0) :
    ∃ v : Fin n → k, (b.updateCol j v).det ≠ 0 ∧
      (∀ i, v i ∈ separableClosure F k) ∧ ∀ i, (∑ l, x i l * v l) = v i * d j := by
  let K := separableClosure F k
  have hL : detCol b j (fun i => b i j) ≠ 0 := by
    change (b.updateCol j (fun i => b i j)).det ≠ 0
    rwa [Matrix.updateCol_eq_self]
  obtain ⟨f,hf⟩ := col_aux K _ _ hL
  refine ⟨fun i => f (b i j),hf,fun i => (f (b i j)).property,fun i => ?_⟩
  have M (z y : k) (hz : z ∈ K) : (f (z * y) : k) = z * (f y : k) := by
    exact congrArg (fun v : K => (v : k)) (map_smul f (⟨z,hz⟩ : K) y)
  have e := he i
  rw [Matrix.mul_apply, mul_comm (b i j)] at e
  have heq := congrArg (fun y => (f y : k)) e
  simp only [map_sum, IntermediateField.coe_sum, M _ _ (hd j)] at heq
  rw [mul_comm _ (d j), ← heq]
  exact Finset.sum_congr rfl fun l _ => (M _ _ (hx i l)).symm

end TorDiag
end

noncomputable section
namespace TorDiag
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC NPGroupRoute NPGroupRoute.MaxWeights
variable {k : Type} [Field k] {n : ℕ} {F : Type} [Field F] [Algebra F k]

lemma full_cols {x : M k n} {d : Fin n → k} {b : (M k n)ˣ}
    (hx : RPar.sep F x) (hd : ∀ i, d i ∈ separableClosure F k)
    (hb : x * b.val = b.val * Matrix.diagonal d) (s : Finset (Fin n)) :
    ∃ c : M k n, c.det ≠ 0 ∧ (∀ j ∈ s, ∀ i, c i j ∈ separableClosure F k) ∧
      x * c = c * Matrix.diagonal d := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨b.val, ((Matrix.isUnit_iff_isUnit_det _).mp b.isUnit).ne_zero, by simp, hb⟩
  | @insert j s hj ih =>
    obtain ⟨c,hc,hs,he⟩ := ih
    obtain ⟨v,hu,hv,hxv⟩ := change_col hx hd j
      (fun i => by rw [he,Matrix.mul_diagonal]) hc
    refine ⟨c.updateCol j v,hu,?_,?_⟩
    · intro l hl i
      by_cases hh : l = j
      · subst l
        rw [Matrix.updateCol_self]
        exact hv i
      rw [Matrix.updateCol_ne hh]
      exact hs l ((Finset.mem_insert.mp hl).resolve_left hh) i
    · ext i l
      rw [Matrix.mul_apply,Matrix.mul_diagonal]
      by_cases hh : l = j
      · subst l
        simpa only [Matrix.updateCol_self] using hxv i
      have e := congrArg (fun a : M k n => a i l) he
      change (x * c) i l = (c * Matrix.diagonal d) i l at e
      rw [Matrix.mul_apply,Matrix.mul_diagonal] at e
      simpa only [Matrix.updateCol_ne hh] using e

lemma sep_pow {x : M k n} (hx : RPar.sep F x) (t : ℕ) : RPar.sep F (x^t) := by
  induction t with
  | zero => rw [pow_zero]; exact RPar.sep.one F
  | succ t ih => rw [pow_succ]; exact ih.mul hx

lemma better_frame [Algebra.IsAlgebraic F k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (b : (M k n)ˣ) {a : M k n} (ha : WY.diag a) (hs : RPar.sep F (changeMat b a)) :
    ∃ c : (M k n)ˣ, RPar.sep F c.val ∧ Commute (b⁻¹*c).val a := by
  obtain ⟨t,ht⟩ := (RPar.eventually_sep p F a).exists
  let d : Fin n → k := fun i => (a i i)^(p^t)
  have hd (i : Fin n) : d i ∈ separableClosure F k := ht i i
  have hdg : a^(p^t) = Matrix.diagonal d := by
    conv => lhs; rw [diag_eq ha, Matrix.diagonal_pow]
    rfl
  have hb : changeMat b a ^ (p^t) * b.val = b.val * Matrix.diagonal d := by
    rw [← change_pow,hdg]
    simp [changeMat,mul_assoc]
  obtain ⟨c,hu,hc,he⟩ := full_cols (sep_pow hs _) hd hb Finset.univ
  obtain ⟨u,rfl⟩ := (Matrix.isUnit_iff_isUnit_det c).mpr (isUnit_iff_ne_zero.mpr hu)
  refine ⟨u,fun i j => hc j (Finset.mem_univ j) i,?_⟩
  have h := congrArg (fun x => (b⁻¹).val * x) he
  rw [← change_pow,← hdg,changeMat] at h
  simp only [← mul_assoc,Units.inv_mul,one_mul] at h
  exact (NP.intertwine_diag_pow p ha ha (by simpa [mul_assoc] using h)).symm

end TorDiag
end

noncomputable section
namespace TorDiag
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC NPGroupRoute NPGroupRoute.MaxWeights
variable {k : Type} [Field k] {n : ℕ} {F : Type} [Field F] [Algebra F k]

open NPHypFib.MatrixAssembly
variable {G : Set (M k n)} {w : Fin n → ℤ}

lemma find_sep [Algebra.IsAlgebraic F k] [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : GroupData G) (b : (M k n)ˣ) (hw : co (frame G b) w)
    (hm : maximal (frame G b) w) {x : M k n} (hs : RPar.sep F x)
    (hreg : ∃ g ∈ frame G b, ∃ a : M k n,
      ad g a = changeMat b⁻¹ x ∧ WY.diag a ∧ (∀ z, Commute z a → block w z)) :
    ∃ c : (M k n)ˣ, RPar.sep F (c⁻¹).val ∧ co (frame G c) w ∧ maximal (frame G c) w := by
  obtain ⟨g,hg,a,he,ha,hr⟩ := hreg
  have hB := frame_group h b
  obtain ⟨u,rfl⟩ := (hB.group _ hg).1
  have hsu : RPar.sep F (changeMat (b*u) a) := by
    have he' : changeMat u a = changeMat b⁻¹ x := by
      rw [ad, ← Matrix.coe_units_inv u] at he
      exact he
    have hbu : changeMat (b*u) a = changeMat b (changeMat u a) := by
      simp [changeMat,mul_assoc]
    rwa [hbu, he', change_forth]
  obtain ⟨c,hc,hec⟩ := better_frame p (b*u) ha hsu
  refine ⟨c,?_,?_,?_⟩
  · rw [Matrix.coe_units_inv c]
    exact hc.inv c.isUnit
  · have huo : co (frame G (b*u)) w := by
      rw [← frame_frame]
      intro t
      change u.val * pt w t * (u⁻¹).val ∈ frame G b
      have hui := (hB.group _ hg).2.1
      rw [← Matrix.coe_units_inv u] at hui
      exact (hB.group _ ((hB.group _ hg).2.2 _ (hw t))).2.2 _ hui
    have hco := block_co huo (b:=(b*u)⁻¹*c) (hr _ hec)
    rwa [frame_frame, mul_inv_cancel_left] at hco
  · intro d v hv
    apply hm (b⁻¹*(c*d)) v
    rw [frame_frame,mul_inv_cancel_left,← frame_frame]
    exact hv

end TorDiag
end

-- Adapted from our earlier V4IntegralAdjointBasisComparison, generic fibre specialization lemmas.
namespace TorFibre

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

end TorFibre

namespace TorFibre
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

end TorFibre

section
noncomputable section
namespace SepReg
open TensorProduct
open scoped nonZeroDivisors


variable {F B A : Type} [Field F] [Field B] [Algebra F B] [CommRing A] [Algebra F A]


section
open Polynomial
-- Denominator identities from TorFibre in V4IntegralAdjointBasisComparison.
set_option maxHeartbeats 1900000 in
private lemma clear_poly (A : Type) [CommRing A] [IsDomain A]
    {K : Type} [Field K] [Algebra A K] [IsFractionRing A K] (g : Polynomial K) :
    ∃ (b : A) (P : Polynomial A), b ≠ 0 ∧
      P.map (algebraMap A K) = C (algebraMap A K b) * g := by
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec A⁰ g
  refine ⟨b,IsLocalization.integerNormalization A⁰ g,nonZeroDivisors.ne_zero hb,?_⟩
  rw [h,← IsScalarTower.algebraMap_smul K b g,smul_eq_C_mul]

set_option maxHeartbeats 1900000 in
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


set_option maxHeartbeats 1900000 in
lemma clear_eqn (A : Type) [CommRing A] [IsDomain A] {K L : Type} [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    (x : L) (hx : IsSeparable K x) :
    ∃ (P U W : Polynomial A) (b : A), b ≠ 0 ∧
      U * P + W * P.derivative = Polynomial.C b ∧ P.eval₂ (algebraMap A L) x = 0 := by
  obtain ⟨P,U,W,b,c,_,hb,bez,rel⟩ := clear_identity A (minpoly K x) hx
  refine ⟨P,U,W,b,hb,bez,?_⟩
  rw [IsScalarTower.algebraMap_eq A K L,← Polynomial.eval₂_map,rel,Polynomial.eval₂_mul,
    ← Polynomial.aeval_def,← Polynomial.aeval_def,minpoly.aeval,mul_zero]

set_option maxHeartbeats 1900000 in
lemma specField [IsAlgClosed B] {T K L I : Type} [CommRing T] [IsDomain T] [Field K] [Field L]
    [Algebra T K] [IsFractionRing T K] [Algebra T L] [Algebra K L] [IsScalarTower T K L]
    [Algebra.IsSeparable K L] [Algebra F T] [Finite I]
    (hT : ∀ x : T, x ≠ 0 → ∃ φ : T →ₐ[F] F, φ x ≠ 0)
    (D : Subalgebra T L) [Algebra.FiniteType T D] (u : I → D) :
    ∃ ψ : D →+* B, (∀ c : F, ψ (algebraMap T D (algebraMap F T c)) = algebraMap F B c) ∧
      ∀ i, IsSeparable F (ψ (u i)) := by
  classical
  let := Fintype.ofFinite I
  choose P U W b nb bez root using
    fun i => clear_eqn T (K:=K) (u i).val (Algebra.IsSeparable.isSeparable K _)
  have : FaithfulSMul T D := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b e
    apply (algebraMap K L).injective.comp (IsFractionRing.injective T K)
    rw [Function.comp_apply,Function.comp_apply,← IsScalarTower.algebraMap_apply T K L,
      ← IsScalarTower.algebraMap_apply T K L]
    exact congrArg D.val e
  obtain ⟨h,_,nh,_,lift⟩ := TorFibre.open_lift (A:=T) u
  obtain ⟨φ,hφ⟩ := hT (h * ∏ i, b i)
    (mul_ne_zero nh (Finset.prod_ne_zero_iff.mpr fun i _ => nb i))
  rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at hφ
  let e := (algebraMap F B).comp φ.toRingHom
  obtain ⟨ψ,hψ,_⟩ := lift B e (fun h' => hφ.1 ((map_eq_zero (algebraMap F B)).mp h'))
  refine ⟨ψ,fun c => ?_, fun i => ?_⟩
  · rw [hψ]
    change algebraMap F B (φ _) = _
    rw [φ.commutes]
    rfl
  have sep : ((P i).map φ.toRingHom).Separable := by
    have eq := congrArg (Polynomial.map φ.toRingHom) (bez i)
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,← Polynomial.derivative_map] at eq
    refine ⟨Polynomial.C ((φ (b i))⁻¹) * (U i).map φ.toRingHom,
      Polynomial.C ((φ (b i))⁻¹) * (W i).map φ.toRingHom, ?_⟩
    rw [mul_assoc,mul_assoc,← mul_add,eq]
    change Polynomial.C ((φ (b i))⁻¹) * Polynomial.C (φ (b i)) = 1
    rw [← RingHom.map_mul,inv_mul_cancel₀ (hφ.2 i (Finset.mem_univ i)),map_one]
  apply sep.of_dvd
  apply minpoly.dvd
  have hz : (P i).eval₂ (algebraMap T D) (u i) = 0 := by
    apply (show Function.Injective D.val.toRingHom from Subtype.val_injective)
    rw [Polynomial.hom_eval₂, map_zero]
    exact root i
  have hy := congrArg ψ hz
  rw [Polynomial.hom_eval₂,map_zero,show ψ.comp (algebraMap T D) = e from RingHom.ext hψ] at hy
  rw [Polynomial.aeval_def,Polynomial.eval₂_map]
  exact hy
end

set_option maxHeartbeats 1900000 in
lemma pointTrans {K : Type} [Field K] [Algebra F K] [Infinite F] {s : Finset K}
    (h : IsTranscendenceBasis F ((↑) : s → K)) :
    ∀ x : Algebra.adjoin F (s : Set K), x ≠ 0 →
      ∃ φ : Algebra.adjoin F (s : Set K) →ₐ[F] F, φ x ≠ 0 := by
  have ha : Set.range ((↑) : s → K) = (s : Set K) := Subtype.range_val
  rw [← ha]
  intro x hx
  let e := h.1.aevalEquiv
  have hn := (map_ne_zero_iff e.symm e.symm.injective).mpr hx
  obtain ⟨z,hz⟩ : ∃ z : s → F, MvPolynomial.eval z (e.symm x) ≠ 0 := by
    by_contra! hzero
    exact hn (MvPolynomial.funext fun z => by rw [hzero,map_zero])
  exact ⟨(MvPolynomial.aeval z).comp e.symm.toAlgHom,hz⟩

set_option maxHeartbeats 1900000 in
lemma goodPow [IsAlgClosed B] [IsDomain (A ⊗[F] B)] (p : ℕ) [Fact p.Prime] [CharP F p]
    {ι : Type} [Fintype ι] (v : ι → A) (h : LinearIndependent F v) :
    LinearIndependent F (fun i => v i ^ p) := by
  have hp := (Fact.out : p.Prime)
  have : IsDomain (B ⊗[F] A) := Function.Injective.isDomain
      (Algebra.TensorProduct.comm F B A) (Algebra.TensorProduct.comm F B A).injective
  have : CharP (B ⊗[F] A) p := charP_of_injective_algebraMap (algebraMap F (B ⊗[F] A)).injective p
  have hb := Module.Flat.linearIndependent_one_tmul (S := B) h
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro g he
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap F B (g i)) hp.pos
  have hz : (∑ i, d i • ((1:B) ⊗ₜ[F] v i)) ^ p = 0 := by
    rw [← frobenius_def, map_sum]
    have ef := congrArg (Algebra.TensorProduct.includeRight (A:=B) (R:=F)) he
    rw [map_sum,map_zero] at ef
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ef
    rw [frobenius_def,smul_pow,hd,algebraMap_smul,map_smul,map_pow]
    rfl
  have hd0 := hb d ((pow_eq_zero_iff hp.ne_zero).mp hz)
  intro i
  apply (algebraMap F B).injective
  rw [map_zero, ← hd, hd0, zero_pow hp.ne_zero]

set_option maxHeartbeats 1900000 in
lemma fracPow [IsAlgClosed B] [IsDomain A] [IsDomain (A ⊗[F] B)]
    (p : ℕ) [Fact p.Prime] [CharP F p] (s : Finset (FractionRing A))
    (h : LinearIndepOn F id (s : Set (FractionRing A))) :
    LinearIndepOn F (· ^ p) (s : Set (FractionRing A)) := by
  classical
  let K := FractionRing A
  let e := IsScalarTower.toAlgHom F A K
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ (fun i : s => (i.val : K))
  choose u hu using hb
  let a : K := algebraMap A K b.val
  have na : a ≠ 0 := fun ha => nonZeroDivisors.ne_zero b.property
    (IsFractionRing.to_map_eq_zero_iff.mp ha)
  have mult (c : K) (hc : c ≠ 0) : LinearIndependent F (fun i : s => c * (i.val : K)) :=
    LinearIndependent.map' (v := fun i : s => (i.val : K)) h (LinearMap.mulLeft F c)
      (LinearMap.ker_eq_bot.mpr (show Function.Injective (fun t : K => c * t) from
        fun _ _ he => mul_left_cancel₀ hc he))
  have hd (i : s) : e (u i) = a * (i.val : K) := (hu i).trans (Algebra.smul_def _ _)
  have li : LinearIndependent F u := by
    apply LinearIndependent.of_comp e.toLinearMap
    convert mult a na using 1
    exact funext hd
  have lip := goodPow (F:=F) (B:=B) p u li
  have li' := lip.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective A K))
  apply LinearIndependent.of_comp (LinearMap.mulLeft F (a ^ p))
  convert li' using 1
  ext i
  change a ^ p * (i.val : K) ^ p = e (u i ^ p)
  rw [map_pow,hd,mul_pow]

open scoped IntermediateField.algebraAdjoinAdjoin
set_option maxHeartbeats 1900000 in
lemma specAlg [IsAlgClosed B] [Infinite F] [IsDomain A] [IsDomain (A ⊗[F] B)]
    [Algebra.FiniteType F A] (p : ℕ) [Fact p.Prime] [CharP F p]
    {I : Type} [Finite I] (u : I → A) (r : A) (hr : r ≠ 0) :
    ∃ ψ : A →ₐ[F] B, ψ r ≠ 0 ∧ ∀ i, IsSeparable F (ψ (u i)) := by
  classical
  let L := FractionRing A
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L A⁰
  have : Algebra.EssFiniteType F L := .comp F A L
  obtain ⟨s,hs,hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType
      p Fact.out (fracPow (A:=A) (F:=F) (B:=B) p)
  let T := Algebra.adjoin F (s : Set L)
  let K := IntermediateField.adjoin F (s : Set L)
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R:=F) (A:=A)
  let e := IsScalarTower.toAlgHom F A L
  let Z := insert (e r)⁻¹ (e '' (S : Set A))
  let D := Algebra.adjoin T Z
  have : Algebra.FiniteType T D := .adjoin_of_finite
    ((S.finite_toSet.image e).insert _)
  have hm (a : A) : e a ∈ D := by
    have hle : (⊤ : Subalgebra F A) ≤ (D.restrictScalars F).comap e := by
      rw [← hS]
      exact Algebra.adjoin_le fun x hx => Algebra.subset_adjoin (show e x ∈ Z from
        Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx))
    exact hle (show a ∈ (⊤ : Subalgebra F A) from trivial)
  let eD : A →ₐ[F] D := e.codRestrict (D.restrictScalars F) hm
  obtain ⟨ψ,hψ,hse⟩ := specField (F:=F) (K:=K) (B:=B) (pointTrans hs) D (eD ∘ u)
  refine ⟨{ toRingHom := ψ.comp eD.toRingHom
            commutes' := fun c => ?_ },?_,hse⟩
  · change ψ (eD (algebraMap F A c)) = _
    rw [eD.commutes]
    exact hψ c
  · let j : D := ⟨(e r)⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    have eq : eD r * j = 1 := by
      apply Subtype.ext
      exact mul_inv_cancel₀ (show e r ≠ 0 from fun hz => hr (IsFractionRing.to_map_eq_zero_iff.mp hz))
    have ne := congrArg ψ eq
    rw [ψ.map_mul,ψ.map_one] at ne
    exact left_ne_zero_of_mul_eq_one ne



open MvPolynomial
variable {I : Type}
def tPoly (F B : Type) [Field F] [Field B] [Algebra F B]
    {A : Type} [CommRing A] [Algebra F A] (x : I → A) :
    MvPolynomial I B →+* A ⊗[F] B :=
  eval₂Hom (Algebra.TensorProduct.includeRight (R:=F) (A:=A)).toRingHom
    (fun i => x i ⊗ₜ[F] (1:B))

set_option maxHeartbeats 1900000 in
lemma tPoly_base (x : I → A) (P : MvPolynomial I F) :
    tPoly F B x (MvPolynomial.map (algebraMap F B) P) =
      (aeval x P) ⊗ₜ[F] (1:B) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [map_C,aeval_C,tPoly,eval₂Hom_C]
    exact (Algebra.TensorProduct.includeRight (R:=F) (A:=A) (B:=B)).commutes c
  | add p q hp hq => rw [(MvPolynomial.map (algebraMap F B)).map_add,(tPoly F B x).map_add,hp,hq,map_add (aeval x : MvPolynomial I F →ₐ[F] A),add_tmul]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,map_X,aeval_X,tPoly,eval₂Hom_X',
      Algebra.TensorProduct.tmul_mul_tmul,one_mul]

set_option maxHeartbeats 1900000 in
lemma tPoly_surj (x : I → A) (hx : Function.Surjective (aeval x : MvPolynomial I F →ₐ[F] A)) :
    Function.Surjective (tPoly F B x) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add p q hp hq =>
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨q,rfl⟩ := hq
    exact ⟨p+q,(tPoly F B x).map_add _ _⟩
  | tmul a b =>
    obtain ⟨p,rfl⟩ := hx a
    refine ⟨MvPolynomial.map (algebraMap F B) p * C b,?_⟩
    rw [map_mul,tPoly_base,tPoly,eval₂Hom_C]
    change _ * ((1:A) ⊗ₜ[F] b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

def tLift (ψ : A →ₐ[F] B) : A ⊗[F] B →ₐ[F] B :=
  Algebra.TensorProduct.lift ψ (AlgHom.id F B) (fun _ _ => Commute.all _ _)

set_option maxHeartbeats 1900000 in
lemma tLift_eval (ψ : A →ₐ[F] B) (x : I → A) (P : MvPolynomial I B) :
    tLift ψ (tPoly F B x P) = eval (ψ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [tPoly,eval₂Hom_C,eval_C]
    change tLift ψ ((1:A) ⊗ₜ[F] c) = c
    rw [tLift,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  | add p q hp hq => rw [(tPoly F B x).map_add,map_add (tLift ψ),hp,hq,(eval (ψ ∘ x)).map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,eval_X,tPoly,eval₂Hom_X',tLift,
      Algebra.TensorProduct.lift_tmul,AlgHom.id_apply,mul_one]
    rfl

set_option maxHeartbeats 1900000 in
lemma specFrom [IsAlgClosed B] [Infinite F] [Algebra.IsIntegral F B] [Finite I]
    (p : ℕ) [Fact p.Prime] [CharP F p] (x : I → A)
    (hx : Function.Surjective (aeval x : MvPolynomial I F →ₐ[F] A))
    (V : MvPolynomial I B → Prop) (hir : ∀ P Q, V (P*Q) → V P ∨ V Q)
    (hv : ∀ P, V P ↔ tPoly F B x P = 0) (f : MvPolynomial I B) (hn : ¬ V f) :
    ∃ a : I → B, eval a f ≠ 0 ∧ (∀ q, V q → eval a q = 0) ∧ ∀ i, IsSeparable F (a i) := by
  have nf := mt (hv f).mpr hn
  have : Nontrivial (A ⊗[F] B) := ⟨_,_,nf⟩
  have : NoZeroDivisors (A ⊗[F] B) := by
    constructor
    intro a b
    obtain ⟨P,rfl⟩ := tPoly_surj x hx a
    obtain ⟨Q,rfl⟩ := tPoly_surj x hx b
    rw [← map_mul,← hv,← hv,← hv]
    exact hir P Q
  have : IsDomain (A ⊗[F] B) := NoZeroDivisors.to_isDomain _
  have : IsDomain A := by
    apply Function.Injective.isDomain (algebraMap A (A ⊗[F] B))
    intro a b hab
    apply Module.Flat.tensorProduct_mk_injective F A B
    have h := congrArg (Algebra.TensorProduct.comm F A B) hab
    change (Algebra.TensorProduct.comm F A B) (a ⊗ₜ[F] (1:B)) =
      (Algebra.TensorProduct.comm F A B) (b ⊗ₜ[F] (1:B)) at h
    rw [Algebra.TensorProduct.comm_tmul,Algebra.TensorProduct.comm_tmul] at h
    exact h
  have : Algebra.FiniteType F A := .of_surjective _ hx
  obtain ⟨r,nr,g,hg⟩ := (Algebra.IsIntegral.isIntegral (R:=A) (tPoly F B x f)).isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero nf)
  obtain ⟨ψ,hψ,hs⟩ := specAlg (B:=B) (F:=F) p x r nr
  refine ⟨ψ ∘ x,?_,fun q hq => ?_,hs⟩
  · intro hz
    have e := congrArg (tLift ψ) hg
    rw [map_mul,tLift_eval,hz,zero_mul] at e
    change tLift ψ (r ⊗ₜ[F] (1:B)) = 0 at e
    rw [tLift, Algebra.TensorProduct.lift_tmul,map_one,mul_one] at e
    exact hψ e
  · rw [← tLift_eval, (hv q).mp hq, map_zero]

set_option maxHeartbeats 1900000 in
lemma hitPoint [IsAlgClosed B] [Infinite F] [Algebra.IsIntegral F B] [Finite I]
    (p : ℕ) [Fact p.Prime] [CharP F p] {Y : Type} (v : Y → I → B)
    (V : MvPolynomial I B → Prop) (hv : ∀ q, V q ↔ ∀ y, eval (v y) q = 0)
    (hir : ∀ P Q, V (P*Q) → V P ∨ V Q)
    (hrat : ∀ f, V f → f ∈ Ideal.span {q | V q ∧ ∃ a : MvPolynomial I F,
      MvPolynomial.map (algebraMap F B) a = q}) (f : MvPolynomial I B) (hn : ¬ V f) :
    ∃ a : I → B, eval a f ≠ 0 ∧ (∀ q, V q → eval a q = 0) ∧ ∀ i, IsSeparable F (a i) := by
  let e : MvPolynomial I F →ₐ[F] (Y → B) := aeval (fun i y => v y i)
  let D := e.range
  let x : I → D := fun i => e.rangeRestrict (X i)
  have hx : Function.Surjective (aeval x : MvPolynomial I F →ₐ[F] D) := by
    rw [show (aeval x : MvPolynomial I F →ₐ[F] D) = e.rangeRestrict from by
      ext i; rw [aeval_X]]
    exact e.rangeRestrict_surjective
  let ρ (y : Y) := (Pi.evalAlgHom F (fun _ : Y => B) y).comp D.val
  have he (y : Y) : ρ y ∘ x = v y := by
    ext i
    change (aeval (fun i y => v y i) (X i : MvPolynomial I F) : Y → B) y = _
    rw [aeval_X]
  apply specFrom p x hx V hir _ f hn
  intro q
  constructor
  · intro hq
    have hle : Ideal.span {q | V q ∧ ∃ a : MvPolynomial I F,
        MvPolynomial.map (algebraMap F B) a = q} ≤ RingHom.ker (tPoly F B x) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨hs,a,rfl⟩
      rw [SetLike.mem_coe,RingHom.mem_ker,tPoly_base]
      have eq : aeval x a = 0 := by
        apply Subtype.ext
        ext y
        change ρ y (aeval x a) = 0
        rw [comp_aeval_apply]
        have h := (hv _).mp hs y
        rw [eval_map,← he y] at h
        exact h
      rw [eq,zero_tmul]
    exact hle (hrat q hq)
  · intro eq
    apply (hv q).mpr
    intro y
    rw [← he,← tLift_eval,eq,map_zero]

open LiuWeyl.WY SatakeData

set_option maxHeartbeats 1900000 in
lemma hit {F : Type} [Field F] [Infinite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (H : Subgroup (M (AlgebraicClosure F) m)ˣ)
    (hcl : ∀ x : (M (AlgebraicClosure F) m)ˣ, (∀ f, vanish H f →
      eval (coord x.val x.inv) f = 0) → x ∈ H)
    (hirr : ∀ f g, vanish H (f*g) → vanish H f ∨ vanish H g)
    (hrat : ∀ f, vanish H f → f ∈ Ideal.span {q | vanish H q ∧
      ∃ a : MvPolynomial (Bi m) F, MvPolynomial.map (algebraMap F (AlgebraicClosure F)) a = q})
    (f : MvPolynomial (Bi m) (AlgebraicClosure F)) (hne : ¬ vanish H f) :
    ∃ x ∈ H, eval (coord x.val x.inv) f ≠ 0 ∧ ∀ i j, IsSeparable F (x.val i j) := by
  classical
  let B := AlgebraicClosure F
  let v := fun x : H => coord x.val.val x.val.inv
  have hv (q) : vanish H q ↔ ∀ y, eval (v y) q = 0 :=
    ⟨fun h y => h y.val y.property,fun h y hy => h ⟨y,hy⟩⟩
  obtain ⟨a,hne',hvan,hsep⟩ := hitPoint p v (vanish H) hv hirr hrat f hne
  let A : Bool → M B m := fun b i j => a (b,i,j)
  have inv (b : Bool) : A b * A (!b) = 1 := by
    ext i j
    let q : MvPolynomial (Bi m) B :=
      (∑ k, X (b,i,k) * X (!b,k,j)) - C ((1 : M B m) i j)
    have hz : vanish H q := by
      intro y _
      have mul : (if b then y.val else y.inv) * (if !b then y.val else y.inv) = 1 := by
        cases b
        · exact y.inv_val
        · exact y.val_inv
      have h := congrArg (fun z : M B m => z i j) mul
      cases b <;> simpa [q,SatakeData.coord,Matrix.mul_apply,sub_eq_zero] using h
    rw [Matrix.mul_apply]
    simpa [q,A,sub_eq_zero] using hvan q hz
  let x : (M B m)ˣ := ⟨A true,A false,inv true,inv false⟩
  have hx : coord x.val x.inv = a := by
    funext i
    rcases i with ⟨_|_,i,j⟩ <;> rfl
  refine ⟨x,hcl x ?_,?_,fun i j => hsep (true,i,j)⟩
  · rw [hx]
    exact hvan
  · rwa [hx]
end SepReg
end
end

open NPGroupRoute.MaxWeights in
set_option maxHeartbeats 3400000 in
theorem Conjectures.LanglandsBridges.V4SeparableTorusRootExtraction : (by
  classical
  exact
    ∀ (p m:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ (H:Subgroup (M B m)ˣ),
    let van:=fun f:MvPolynomial (Z m) B=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    (∀ x:(M B m)ˣ,(∀ f,van f→MvPolynomial.eval (pt x) f=0)→x∈H) →
    (∀ f g,van (f*g)→van f∨van g) →
    (∀ N:Subgroup H,N.Normal→(∀ x∈N,(x.val.val-1)^m=0)→N=⊥) →
    (∀ f,van f→f∈Ideal.span {q | van q ∧ ∃ a:MvPolynomial (Z m) F,
      MvPolynomial.map (algebraMap F B) a=q}) →
    ∃ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∃ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) ∧
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) ∧
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) ∧
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) ∧
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∃ (c:(M B m)ˣ) (u:Fin m→X),
    (∀ i j,IsSeparable F (c.val i j)) ∧
    model (H.map (MulAut.conj c).toMonoidHom) u D) := by
  classical
  intro p m hp F _ _ _ B _Γ M Z coord pt H van hcl hirr hred hrat
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  obtain ⟨b,w,hw,hm⟩ := exists_maximal (SatakeData.group H)
  obtain ⟨hi,hc,hr⟩ := TorBasis.transport hcl hirr hred b
  have e := TorBasis.frame_eq H b
  have huw := hw
  have hum := hm
  rw [← e] at huw hum
  obtain ⟨q,hq,ho⟩ := TorBasis.reg_open p b e (TorBasis.into_irred hi)
    (TorBasis.into_closed hc) hr huw hum
  obtain ⟨x,hx,hnz,hs⟩ := SepReg.hit p H hcl hirr hrat q hq
  have hrx := ho x hx hnz
  rw [e] at hrx
  have hs' : RPar.sep F x.val := fun i j => hs i j
  obtain ⟨c,hcs,hwc,hmc⟩ := TorDiag.find_sep p (SatakeData.group H) b hw hm hs' hrx
  obtain ⟨r,u,D,⟨ha,hb,hc',hd⟩,hmod⟩ := TorBasis.ready p hcl hirr hred c hwc hmc
  exact ⟨r,D,ha,hb,hc',hd,c⁻¹,u,fun i j => hcs i j,hmod⟩
