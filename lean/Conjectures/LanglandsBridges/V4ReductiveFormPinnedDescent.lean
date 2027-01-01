import Mathlib
import Conjectures.LanglandsBridges.V4ReductiveFormPinnedDescent.Forms
import Conjectures.LanglandsBridges.V4ReductiveFormPinnedDescent.Chamber

-- Local lemmas from our proofs of V4SeparableTorusRootExtraction and
-- V4MarkedTorusPinnedDescent, combined to obtain unmarked descent.
namespace FormDescent

noncomputable section
namespace MDesc
open MvPolynomial Orbit4 PinnedJet PinBundle PinRigidity PinOpen FL
open ResearchSupport.Defs.Ramanujan.C3

variable {k F : Type} [Field k] [Field F] {n m r : ℕ}
  {G : Subgroup (Sq k n)ˣ} {L : Subgroup (Sq k m)ˣ}
  {w : Fin n → Xr r} {u : Fin m → Xr r} {h : Xr r} {D : Finset (Xr r × Xr r)}

set_option maxHeartbeats 1900000 in
lemma inner_scalar [IsAlgClosed k] (hG : Model G w D) (hr : ∀ x ∈ D, PinCheck.dot x.1 h ≠ 0)
    (hsc : ∀ c : Xr r → kˣ, ∃ t : Fin r → kˣ,
      ∀ a ∈ (PinHeight.chosen D h).image Prod.fst, (∏ i,t i ^ a i) = c a)
    (f : G →* G) (hi : Function.Injective f)
    (ht : ∀ t, ∀ x : G, x.val.val = tor w t → f x=x)
    (E : Idx n → MP k n) (he : ∀ x : G, ∀ i, eval (point x.val) (E i) = point (f x).val i) :
    ∃ d:G, ∀ x:G, f x = d*x*d⁻¹ := by
  classical
  let Δ := (PinHeight.chosen D h).image Prod.fst
  obtain ⟨T,hT⟩ := PinLines.torus hG
  have hr1 := (PinHeight.primary hG hT h hr).1
  have e1 := PinExtreme.primary_iff hG hT h hr
  have pick (x : Xr r) : ∃ y, x ∈ Δ → (x,y) ∈ D := by
    by_cases hx : x ∈ Δ
    · obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      simp only [PinHeight.chosen,Finset.mem_filter] at hu
      exact ⟨j,fun _ => hu.1.1⟩
    · exact ⟨0,fun hv => False.elim (hx hv)⟩
  choose d hd using pick
  have pex (x : Xr r) : ∃ z, x ∈ Δ → pinning G w x z := by
    by_cases hx : x ∈ Δ
    · obtain ⟨z,hz⟩ := ((hG.2.2.2.2.2.2 _ _).mp (hd x hx)).1.2
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun hv => False.elim (hx hv)⟩
  choose a ha using pex
  obtain ⟨U,V,hp⟩ := PinFlag.family hG hT d hd a ha
  have ht' : ∀ t ∈ TSet G w, f t = t := by
    rintro x ⟨t,hx⟩
    exact ht t x hx
  have scal (x : Xr r) : ∃ c : kˣ, x ∈ Δ → ∀ s, f (U x s) = U x (c.val*s) := by
    by_cases hx : x ∈ Δ
    · obtain ⟨c,hc⟩ := ray_scalar (hp x hx).data.pos f ht' E he
      have hn : c ≠ 0 := by
        intro h0
        have hz : U x 1 = U x 0 := hi (by rw [hc,hc,h0,zero_mul,zero_mul])
        obtain ⟨p,pp⟩ := (hp x hx).pos.2.2.2.2.2.1
        have H := pp 1
        simp only [hz] at H
        exact one_ne_zero (H.symm.trans (pp 0))
      exact ⟨Units.mk0 c hn, fun _ => hc⟩
    · exact ⟨1,fun hv => False.elim (hx hv)⟩
  choose c hc using scal
  obtain ⟨t,hs⟩ := hsc c
  let y : G := torusMon T t
  let g : G →* G := (MulAut.conj y⁻¹).toMonoidHom.comp f
  have gdef (x:G) : g x = y⁻¹ * f x * y := by
    change y⁻¹ * f x * (y⁻¹)⁻¹ = _
    rw [inv_inv]
  have gu (x) (hx:x ∈ Δ) (s) : g (U x s) = U x s := by
    have hconj : y * U x s = U x ((c x).val*s) * y := by
      apply Subtype.ext
      rw [←hs x hx]
      exact PinFlag.conjugate_pos (hp x hx).pos t s
    rw [gdef,hc x hx,mul_assoc,←hconj,inv_mul_cancel_left]
  let R := fun i:Idx n => bind₁ E
    (PinDense.left y.val⁻¹ (PinDense.right y.val (X i)))
  have hR (x:G) (i) : eval (point x.val) (R i) = point (g x).val i := by
    unfold R
    rw [Orbit4.eval_bind]
    simp only [he]
    change PinDense.ev _ (f x).val = _
    rw [PinDense.ev_left,PinDense.ev_right,PinDense.ev,eval_X,gdef]
    rfl
  have rg : Rigid G w Δ a := rigidity ha
    ⟨U,V,fun x => PinFlag.coroot T (d x),fun x hx => (hp x hx).data,
      PinDense.density hG hT ⟨_,hr1,fun x => (e1 x).mpr⟩ hp⟩
  have gg : ∀ x, g x = x := by
    apply rg g
    refine ⟨?_,R,hR,?_⟩
    · intro x z hx
      have heq : x = torusMon T z := Subtype.ext (Units.ext (hx.trans (hT z).symm))
      rw [gdef,ht z x hx,heq]
      have hcomm : torusMon T z * y = y * torusMon T z :=
        ((Commute.all z t).map (torusMon T)).eq
      rw [mul_assoc,hcomm,inv_mul_cancel_left]
      rw [inv_one]
      exact hT z
    · intro x hx
      have H := (hp x hx).data
      exact TwoPins.jet_curve H.pos.zero H.start H.start R (fun s i => by rw [hR,gu x hx])
  refine ⟨y,fun x => ?_⟩
  have eq := gg x
  rw [gdef] at eq
  conv => rhs; rw [←eq]
  group

end MDesc
end

noncomputable section
namespace MDesc
open MvPolynomial Orbit4 PinnedJet PinBundle PinRigidity PinOpen FL
open ResearchSupport.Defs.Ramanujan.C3

variable {k F : Type} [Field k] [Field F] {n m r : ℕ}
  {G : Subgroup (Sq k n)ˣ} {L : Subgroup (Sq k m)ˣ}
  {w : Fin n → Xr r} {u : Fin m → Xr r} {h : Xr r} {D : Finset (Xr r × Xr r)}

variable [Algebra F k]
def reperm (s : Equiv.Perm (Fin n)) : (Sq k n)ˣ →* (Sq k n)ˣ :=
  Units.map (Matrix.reindexRingEquiv k s).toMonoidHom

def undoU (g : k ≃ₐ[F] k) (s : Equiv.Perm (Fin n)) : (Sq k n)ˣ →* (Sq k n)ˣ :=
  (ICv.mp g.symm.toRingEquiv.toRingHom).comp (reperm s⁻¹)

lemma undo_mem (ig : PinnedJet.integral G) (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n))
    (hg : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (g : k ≃ₐ[F] k) (x : G) : undoU g (σ g) x.val ∈ G := by
  obtain ⟨S,he⟩ := ig
  obtain ⟨y,hy,eq⟩ := hg g⁻¹ _ x.property
  have er : reperm (σ g)⁻¹ x.val = y := by
    apply Units.ext
    ext i j
    have h := eq (σ g i) (σ g j)
    change x.val.val (σ g i) (σ g j) = y.val i j
    simpa using h.symm
  rw [undoU,MonoidHom.comp_apply,er]
  apply (he _).mpr
  intro f hf
  change ICv.ev (ICv.mp g.symm.toRingEquiv.toRingHom y) f = _
  rw [← ICv.evmap,show ICv.ev y f = 0 from (he _).mp hy _ hf,map_zero]

def goL (g : k ≃ₐ[F] k) (P : (Sq k m)ˣ)
    (hs : ∀ x, x ∈ L ↔ P * ICv.mp g.toRingEquiv.toRingHom x * P⁻¹ ∈ L) : L →* L :=
  (((MulAut.conj P).toMonoidHom.comp (ICv.mp g.toRingEquiv.toRingHom)).comp
    L.subtype).codRestrict L (fun x => (hs x.val).mp x.property)

def compareAct (ig : PinnedJet.integral G) (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n))
    (hg : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (e : L ≃* G) (g : k ≃ₐ[F] k) (P : (Sq k m)ˣ)
    (hs : ∀ x, x ∈ L ↔ P * ICv.mp g.toRingEquiv.toRingHom x * P⁻¹ ∈ L) : G →* G :=
  e.toMonoidHom.comp ((goL g P hs).comp (e.symm.toMonoidHom.comp
    (((undoU g (σ g)).comp G.subtype).codRestrict G (undo_mem ig σ hg g))))

lemma undoU_inj (g : k ≃ₐ[F] k) (s : Equiv.Perm (Fin n)) : Function.Injective
    (undoU g s : (Sq k n)ˣ → (Sq k n)ˣ) := by
  intro x y hx
  apply Units.ext
  ext i j
  have he : g.symm (x.val (s (s⁻¹ i)) (s (s⁻¹ j))) =
      g.symm (y.val (s (s⁻¹ i)) (s (s⁻¹ j))) :=
    congrArg (fun a : (Sq k n)ˣ => a.val (s⁻¹ i) (s⁻¹ j)) hx
  simpa using g.symm.injective he

lemma goL_inj (g : k ≃ₐ[F] k) (P : (Sq k m)ˣ)
    (hs : ∀ x, x ∈ L ↔ P * ICv.mp g.toRingEquiv.toRingHom x * P⁻¹ ∈ L) :
    Function.Injective (goL g P hs) := by
  intro x y h
  have he : P * ICv.mp g.toRingEquiv.toRingHom x.val * P⁻¹ =
      P * ICv.mp g.toRingEquiv.toRingHom y.val * P⁻¹ := congrArg Subtype.val h
  have he' := mul_left_cancel (mul_right_cancel he)
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact g.injective (congrArg (fun a : (Sq k m)ˣ => a.val i j) he')

lemma compareAct_inj (ig : PinnedJet.integral G) (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n))
    (hg : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (e : L ≃* G) (g : k ≃ₐ[F] k) (P : (Sq k m)ˣ)
    (hs : ∀ x, x ∈ L ↔ P * ICv.mp g.toRingEquiv.toRingHom x * P⁻¹ ∈ L) :
    Function.Injective (compareAct ig σ hg e g P hs) := by
  intro x y h
  simp only [compareAct,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] at h
  have hv := e.symm.injective ((goL_inj g P hs) (e.injective h))
  exact Subtype.ext ((undoU_inj g (σ g)) (congrArg Subtype.val hv))


def pullT (g : k ≃ₐ[F] k) (A : LAut r) (t : Fin r → kˣ) : Fin r → kˣ :=
  fun i => Units.map g.symm.toRingEquiv.toRingHom.toMonoidHom (pushT A t i)

lemma pull_char (g : k ≃ₐ[F] k) (A : LAut r) (t : Fin r → kˣ) (a : Xr r) :
    (∏ i, (pullT g A t i) ^ a i).val = g.symm (∏ j, t j ^ (A a) j).val := by
  rw [← push_char]
  change _ = (Units.map g.symm.toRingEquiv.toRingHom.toMonoidHom
    (∏ i, pushT A t i ^ a i)).val
  rw [map_prod]
  simp_rw [map_zpow]
  rfl

lemma undo_tor (g : k ≃ₐ[F] k) (A : LAut r) (s : Equiv.Perm (Fin n))
    (hw : ∀ i, w (s i) = A (w i)) (t : Fin r → kˣ) (x : G) (hx : x.val.val = tor w t) :
    (undoU g s x.val).val = tor w (pullT g A t) := by
  ext i j
  change g.symm (x.val.val (s i) (s j)) = _
  rw [hx]
  by_cases h : i = j
  · subst j
    rw [tor,tor,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,pull_char,hw]
  · simp [tor,h]

lemma goL_tor (g : k ≃ₐ[F] k) (A : LAut r) (P : (Sq k m)ˣ)
    (hs : ∀ x, x ∈ L ↔ P * ICv.mp g.toRingEquiv.toRingHom x * P⁻¹ ∈ L)
    (hp : ∀ i j, P.val i j ≠ 0 → u i = A (u j))
    (t : Fin r → kˣ) (y : L) (hy : y.val.val = tor u (pullT g A t)) :
    (goL g P hs y).val.val = tor u t := by
  change P.val * (ICv.mp g.toRingEquiv.toRingHom y.val).val * P.inv = _
  have eq : (ICv.mp g.toRingEquiv.toRingHom y.val).val = tor (fun i => A (u i)) t := by
    ext i j
    change g (y.val.val i j) = _
    rw [hy]
    by_cases h : i = j
    · subst j
      rw [tor,tor,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,pull_char,g.apply_symm_apply]
    · simp [tor,h]
  have e : P.val * tor (fun i => A (u i)) t = tor u t * P.val := by
    ext i j
    rw [tor,tor,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
    by_cases h : P.val i j = 0
    · rw [h,mul_zero,mul_zero]
    rw [hp i j h]
  rw [eq,e,mul_assoc,P.val_inv,mul_one]

lemma compareAct_tor (hL : Model L u D) (ig : PinnedJet.integral G)
    (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n))
    (hg : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (e : L ≃* G) (ht : ∀ t, ∀ x : L, x.val.val = tor u t → (e x).val.val = tor w t)
    (g : k ≃ₐ[F] k) (A : LAut r) (P : (Sq k m)ˣ)
    (hw : ∀ i, w (σ g i) = A (w i))
    (hs : ∀ x, x ∈ L ↔ P * ICv.mp g.toRingEquiv.toRingHom x * P⁻¹ ∈ L)
    (hp : ∀ i j, P.val i j ≠ 0 → u i = A (u j)) :
    ∀ t, ∀ x : G, x.val.val = tor w t → compareAct ig σ hg e g P hs x = x := by
  intro t x hx
  let y : G := ⟨_,undo_mem ig σ hg g x⟩
  obtain ⟨z,hz,he⟩ := hL.2.2.2.2.1 (pullT g A t)
  have ey : e.symm y = ⟨z,hz⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (Units.ext ((undo_tor g A _ hw t x hx).trans (ht _ _ he).symm))
  change e (goL g P hs (e.symm y)) = x
  rw [ey]
  exact Subtype.ext (Units.ext ((ht _ _ (goL_tor g A P hs hp t _ he)).trans hx.symm))


def permI (s : Equiv.Perm (Fin n)) (i : Idx n) : Idx n :=
  (i.1,s i.2.1,s i.2.2)

lemma undo_coord (g : k ≃ₐ[F] k) (s : Equiv.Perm (Fin n)) (x : (Sq k n)ˣ) :
    g.toRingEquiv.toRingHom ∘ point (undoU g s x) = point x ∘ permI s := by
  funext i
  rcases i with ⟨_|_,i,j⟩
  · exact g.apply_symm_apply (x.inv (s i) (s j))
  · exact g.apply_symm_apply (x.val (s i) (s j))

lemma act_coord (g : k ≃ₐ[F] k) (x : (Sq k n)ˣ) (i : Idx n) :
    g (point x i) = point (ICv.mp g.toRingEquiv.toRingHom x) i := by
  rcases i with ⟨_|_,i,j⟩ <;> rfl

def actPoly (E : Idx n → MP k m) (R : Idx m → MP k n)
    (s : Equiv.Perm (Fin n)) (P : (Sq k m)ˣ) (i : Idx n) : MP k n :=
  bind₁ (fun j => rename (permI s) (R j))
    (PinDense.left P (PinDense.right P⁻¹ (E i)))

lemma compareAct_poly (ig : PinnedJet.integral G) (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n))
    (hg : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (e : L ≃* G) (g : k ≃ₐ[F] k) (P : (Sq k m)ˣ)
    (hs : ∀ x, x ∈ L ↔ P * ICv.mp g.toRingEquiv.toRingHom x * P⁻¹ ∈ L)
    (E : Idx n → MP k m) (R : Idx m → MP k n)
    (he : ∀ x : L, ∀ i, eval (point x.val) (E i) = point (e x).val i)
    (hrv : ∀ x : G, ∀ i, eval (point x.val) (R i) = point (e.symm x).val i) :
    ∀ x : G, ∀ i, eval (point x.val) (actPoly E (fun j => MvPolynomial.map
      g.toRingEquiv.toRingHom (R j)) (σ g) P i) = point (compareAct ig σ hg e g P hs x).val i := by
  intro x i
  let y : G := ⟨_,undo_mem ig σ hg g x⟩
  let z := ICv.mp g.toRingEquiv.toRingHom (e.symm y).val
  have he' (j) : eval (point x.val) (rename (permI (σ g))
      (MvPolynomial.map g.toRingEquiv.toRingHom (R j))) = point z j := by
    rw [eval_rename,← undo_coord g,← MvPolynomial.map_eval]
    change g (eval (point y.val) (R j)) = _
    rw [hrv,act_coord]
  rw [actPoly,eval_bind]
  simp only [he']
  change PinDense.ev (PinDense.left P (PinDense.right P⁻¹ (E i))) z = _
  rw [PinDense.ev_left,PinDense.ev_right]
  exact he (goL g P hs (e.symm y)) i


variable [Algebra.IsIntegral F k]
lemma localP (q : MP k n) : IsLocallyConstant (fun g : k ≃ₐ[F] k =>
    MvPolynomial.map g.toRingEquiv.toRingHom q) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h (d : q.support) := (IsLocallyConstant.iff_eventually_eq _).mp
    (localEntry F (q.coeff d.val)) g
  refine (Filter.eventually_all.mpr h).mono ?_
  intro g' hh
  ext d
  rw [coeff_map,coeff_map]
  by_cases hd : d ∈ q.support
  · exact hh ⟨d,hd⟩
  · rw [notMem_support_iff.mp hd,map_zero,map_zero]

lemma compareAct_local (ig : PinnedJet.integral G) (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n))
    (hlσ : IsLocallyConstant σ)
    (hg : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (e : L ≃* G) (P : (k ≃ₐ[F] k) → (Sq k m)ˣ) (hlP : IsLocallyConstant P)
    (hs : ∀ g x, x ∈ L ↔ P g * ICv.mp g.toRingEquiv.toRingHom x * (P g)⁻¹ ∈ L)
    (E : Idx n → MP k m) (R : Idx m → MP k n)
    (he : ∀ x : L, ∀ i, eval (point x.val) (E i) = point (e x).val i)
    (hrv : ∀ x : G, ∀ i, eval (point x.val) (R i) = point (e.symm x).val i) :
    IsLocallyConstant (fun g => compareAct ig σ hg e g (P g) (hs g)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h (j) := (IsLocallyConstant.iff_eventually_eq _).mp (localP (F:=F) (R j)) g
  have hσ := (IsLocallyConstant.iff_eventually_eq _).mp hlσ g
  have hP := (IsLocallyConstant.iff_eventually_eq _).mp hlP g
  refine (hσ.and (hP.and (Filter.eventually_all.mpr h))).mono ?_
  rintro g' ⟨eσ,eP,eR⟩
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  apply Units.ext
  ext i j
  let a := (true,i,j)
  have ha := compareAct_poly ig σ hg e g (P g) (hs g) E R he hrv x a
  have hb := compareAct_poly ig σ hg e g' (P g') (hs g') E R he hrv x a
  have eq : (fun j => MvPolynomial.map g'.toRingEquiv.toRingHom (R j)) =
      fun j => MvPolynomial.map g.toRingEquiv.toRingHom (R j) := funext eR
  have hp : actPoly E (fun j => MvPolynomial.map g'.toRingEquiv.toRingHom (R j)) (σ g') (P g') a =
      actPoly E (fun j => MvPolynomial.map g.toRingEquiv.toRingHom (R j)) (σ g) (P g) a := by rw [eσ,eP,eq]
  exact hb.symm.trans ((congrArg (eval (point x.val)) hp).trans ha)


omit [Algebra.IsIntegral F k] in
lemma undo_surj (ig : PinnedJet.integral G) (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n))
    (hg : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (g : k ≃ₐ[F] k) (x : G) :
    ∃ z : G, undoU g (σ g) z.val = x.val ∧ z.val.val =
      Matrix.of (fun i j => g (x.val.val (σ g⁻¹ i) (σ g⁻¹ j))) := by
  obtain ⟨S,he⟩ := ig
  have hm : ICv.mp g.toRingEquiv.toRingHom x.val ∈ G := by
    apply (he _).mpr
    intro f hf
    change ICv.ev (ICv.mp g.toRingEquiv.toRingHom x.val) f = _
    rw [← ICv.evmap,show ICv.ev x.val f = 0 from (he _).mp x.property _ hf,map_zero]
  obtain ⟨z,hz,h⟩ := hg g _ hm
  refine ⟨⟨z,hz⟩,?_,?_⟩
  · apply Units.ext
    ext i j
    change g.symm (z.val (σ g i) (σ g j)) = _
    rw [h]
    exact g.symm_apply_apply _
  · ext i j
    have hi := h (σ g⁻¹ i) (σ g⁻¹ j)
    change z.val i j = (ICv.mp g.toRingEquiv.toRingHom x.val).val (σ g⁻¹ i) (σ g⁻¹ j)
    simpa using hi


set_option maxHeartbeats 1600000 in
lemma adapt [IsAlgClosed k]
    (hG : Model G w D) (ig : PinnedJet.integral G) (hL : Model L u D)
    (hr : ∀ x ∈ D, PinCheck.dot x.1 h ≠ 0)
    (hsc : ∀ c : Xr r → kˣ, ∃ t : Fin r → kˣ,
      ∀ a ∈ (PinHeight.chosen D h).image Prod.fst, (∏ i,t i ^ a i) = c a)
    (α : (k ≃ₐ[F] k) →* LAut r) (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n))
    (hlσ : IsLocallyConstant σ) (hw : ∀ g i, w (σ g i) = α g (w i))
    (hg : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (P : (k ≃ₐ[F] k) → (Sq k m)ˣ) (hlP : IsLocallyConstant P)
    (hs : ∀ g x, x ∈ L ↔ P g * ICv.mp g.toRingEquiv.toRingHom x * (P g)⁻¹ ∈ L)
    (hp : ∀ g i j, (P g).val i j ≠ 0 → u i = α g (u j))
    (e : L ≃* G) (ht : ∀ t, ∀ x : L, x.val.val = tor u t → (e x).val.val = tor w t)
    (E : Idx n → MP k m) (R : Idx m → MP k n)
    (he : ∀ x : L, ∀ i, eval (point x.val) (E i) = point (e x).val i)
    (hrv : ∀ x : G, ∀ i, eval (point x.val) (R i) = point (e.symm x).val i) :
    ∃ d : (k ≃ₐ[F] k) → G, IsLocallyConstant d ∧ ∀ g, ∀ x y : L,
      y.val = P g * ICv.mp g.toRingEquiv.toRingHom x.val * (P g)⁻¹ →
      (e y).val.val = (d g).val.val * (Matrix.of fun i j =>
        g ((e x).val.val (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv := by

  classical
  let U := fun g => compareAct ig σ hg e g (P g) (hs g)
  let RigidBy := fun f : G →* G => fun d : G => ∀ x, f x = d*x*d⁻¹
  let pick (f : G →* G) : G := if t : ∃ d, RigidBy f d then Classical.choose t else 1
  have hact (g : k ≃ₐ[F] k) : RigidBy (U g) (pick (U g)) := by
    have t : ∃ d, RigidBy (U g) d :=
      inner_scalar hG hr hsc _ (compareAct_inj ig σ hg e g (P g) (hs g))
        (compareAct_tor hL ig σ hg e ht g (α g) _ (hw g) (hs g) (hp g))
        _ (compareAct_poly ig σ hg e g _ (hs g) E R he hrv)
    rw [show pick (U g) = Classical.choose t from dite_eq_left t]
    exact Classical.choose_spec t
  refine ⟨pick ∘ U,(compareAct_local ig σ hlσ hg e P hlP hs E R he hrv).comp pick,?_⟩
  intro g x y hy
  obtain ⟨z,hz,hz'⟩ := undo_surj ig σ hg g (e x)
  let y' : G := ⟨_,undo_mem ig σ hg g z⟩
  have ey : e.symm y' = x := by
    rw [show y' = e x from Subtype.ext hz,e.symm_apply_apply]
  have eq : U g z = e y := by
    change e (goL g (P g) (hs g) (e.symm y')) = _
    rw [ey]
    exact congrArg e (Subtype.ext hy.symm)
  have ha := eq.symm.trans (hact g z)
  rw [ha,← hz']
  rfl

end MDesc
end

namespace MDesc
noncomputable section
open Orbit4 PinnedJet RootOver
variable {k F : Type} [Field k] [Field F] [Algebra F k] {n m : ℕ}

set_option maxHeartbeats 1400000 in
lemma untwist (H:Subgroup (Sq k m)ˣ) (c:(Sq k m)ˣ)
    (hst:∀ g:k ≃ₐ[F] k,∀ x,x∈H ↔ ICv.mp g.toRingEquiv.toRingHom x ∈ H)
    (G:Subgroup (Sq k n)ˣ) (σ : (k ≃ₐ[F] k) →* Equiv.Perm (Fin n)) :
    let L := H.map (MulAut.conj c).toMonoidHom
    let C := fun g:k ≃ₐ[F] k => c*(ICv.mp g.toRingEquiv.toRingHom c)⁻¹
    ∀ (y:(k ≃ₐ[F] k) → L), IsLocallyConstant y →
    let P := fun g => (y g).val*C g
    ∀ (e:L ≃* G) (d:(k ≃ₐ[F] k) → G), IsLocallyConstant d →
    (∀ g, ∀ x z : L, z.val = P g * ICv.mp g.toRingEquiv.toRingHom x.val * (P g)⁻¹ →
      (e z).val.val = (d g).val.val * (Matrix.of fun i j =>
        g ((e x).val.val (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv) →
    let f := (rebase H c).trans e
    ∃ d' : (k ≃ₐ[F] k) → G, IsLocallyConstant d' ∧ ∀g, ∀x:H, ∃z:H,
      (∀ i j,z.val.val i j=g (x.val.val i j)) ∧
      (f z).val.val=(d' g).val.val * (Matrix.of fun i j =>
        g ((f x).val.val (σ g⁻¹ i) (σ g⁻¹ j))) * (d' g).val.inv := by
  intro L C y hy P e d hd h f
  refine ⟨fun g => (e (y g))⁻¹ * d g,(hy.comp (fun x => (e x)⁻¹)).mul hd,?_⟩
  intro g x
  let M := ICv.mp g.toRingEquiv.toRingHom (I := Fin m)
  let z : H := ⟨M x.val,(hst g x.val).mp x.property⟩
  refine ⟨z,fun i j => rfl,?_⟩
  have eq : (y g * rebase H c z * (y g)⁻¹).val =
      P g * M (rebase H c x).val * (P g)⁻¹ := by
    change (y g).val * (c * M x.val * c⁻¹) * (y g).val⁻¹ =
      ((y g).val * (c * (M c)⁻¹)) * M (c * x.val * c⁻¹) * ((y g).val * (c * (M c)⁻¹))⁻¹
    rw [map_mul,map_mul,map_inv]
    group
  have he := h g (rebase H c x) _ eq
  rw [map_mul,map_mul,map_inv] at he
  let Y := (e (y g)).val
  let A := Matrix.of fun i j => g ((f x).val.val (σ g⁻¹ i) (σ g⁻¹ j))
  change Y.val * (f z).val.val * Y.inv = (d g).val.val * A * (d g).val.inv at he
  change (f z).val.val = Y.inv * (d g).val.val * A * ((d g).val.inv * Y.val)
  calc
    _ = Y.inv * (Y.val * (f z).val.val * Y.inv) * Y.val := by
      rw [← mul_assoc,← mul_assoc,Y.inv_val,one_mul,mul_assoc,Y.inv_val,mul_one]
    _ = _ := by rw [he];simp only [mul_assoc]

end
end MDesc

set_option maxHeartbeats 4900000 in
lemma pinned : (by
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
    ∀ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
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
    ∀ (c:(M B m)ˣ) (u:Fin m→X),
    (∀ i j,IsSeparable F (c.val i j)) →
    model (H.map (MulAut.conj c).toMonoidHom) u D →
    ∃ (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 h≠0) ∧
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) ∧
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) ∧
    (∀ g:Γ,β g h=h) ∧
    Set.Finite (Set.range α) ∧ IsOpen (α.ker:Set Γ) ∧
    let pos:=D.filter fun d=>0 < pair d.1 h
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ) (σ:Γ →* Equiv.Perm (Fin n)),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    (∀ g i,w (σ g i)=α g (w i)) → (∀ g,σ g=1↔α g=1) →
    (∀ g,∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) →
    (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,α g d.1=d.1→∀ i j,t (σ g i) (σ g j)=t i j) →
    let poly:=fun {u v:ℕ} {A:Subgroup (M B u)ˣ} {C:Subgroup (M B v)ˣ} (e:A ≃* C)=>
      ∀ i:Z v,∃ f:MvPolynomial (Z u) B,(∀ j,IsSeparable F (f.coeff j)) ∧
        ∀ x:A,MvPolynomial.eval (pt x.val) f=pt (e x).val i
    ∃ (e:H ≃* G) (d:Γ→G),
    let tw:=fun (g:Γ) (x:M B n)=>(d g).val.val *
      (Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    (∀ x:H,∀ t:J→Bˣ,(c*x.val*c⁻¹).val=T u t→(e x).val.val=T w t) ∧
    poly e ∧ poly e.symm ∧ IsLocallyConstant d ∧
    (∀ g,∀ x:H,∃ y:H,(∀ i j,y.val.val i j=g (x.val.val i j)) ∧
      (e y).val.val=tw g (e x).val.val) ∧
    (∀ g x,x∈G→(∀ i j,IsSeparable F (x.val i j))→∀ i j,IsSeparable F (tw g x.val i j)) ∧
    (∀ g k x,x∈G→tw (g*k) x.val=tw g (tw k x.val))) := by
  classical
  intro p m hp F _ _ _ B Γ M Z coord pt H van hcl hirr _ hrat r J X pair D
    htwo _ href _ ev T pin model c u hcs hmod
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  let K := (separableClosure F (AlgebraicClosure F)).toSubfield
  have : Infinite K := Infinite.of_injective _ (algebraMap F (separableClosure F (AlgebraicClosure F))).injective
  let L := H.map (MulAut.conj c).toMonoidHom
  let C := fun g : Γ => c * (ICv.mp g.toRingEquiv.toRingHom c)⁻¹
  have hst := MDesc.stable F H hcl hrat
  obtain ⟨hl,hm,hs⟩ := MDesc.conj_stable F H c hst
  have hL : SatakeData.model L u D := hmod
  obtain ⟨h,α,β,hr,he,hd,hb,hf,ho,y,hy,hp',hs'⟩ := MDesc.adjust hL href htwo C hl hm hs
  refine ⟨h,α,β,hr,he,hd,hb,hf,ho,?_⟩
  intro pos simple n w G σ _ hmodel hint hw hk hg _ poly
  let P := fun g => (y g).val * C g
  have hlP : IsLocallyConstant P := (hy.comp Subtype.val).mul hl
  have hlσ := MDesc.localSig ho hk
  have hG : PinBundle.Model G w D := hmodel
  have hi : PinnedJet.integral G := hint
  have hL' : PinBundle.Model L u D := hmod
  obtain ⟨e,he,hem,her⟩ := RootOver.sepIso K hL' hG h hr
    (RootOver.span_left p H hcl hirr hrat c hcs) (RootOver.span_int F p hi)
  have hem₀ := hem
  have her₀ := her
  choose E _hE hE using hem₀
  choose R _hR hR using her₀
  obtain ⟨d,hld,hdy⟩ := MDesc.adapt hG hi hL' hr (RouteScale.solve hG hr)
    α σ hlσ hw hg P hlP hs' hp' e (fun t x => he x t)
    E R (fun x i => hE i x) (fun x i => hR i x)
  obtain ⟨d',hld',htw⟩ := MDesc.untwist H c hst G σ y hy e d hld hdy
  let m' := (RootOver.rebase H c).trans e
  obtain ⟨hf,hi'⟩ := RootOver.sepRebase (G:=H) (K:=K) c hcs
  have hp1 : RootOver.PolyK K m' := hem.comp hf
  have hp2 : RootOver.PolyK K m'.symm := hi'.comp her
  refine ⟨m',d',?_⟩
  intro tw
  exact ⟨fun x => he (RootOver.rebase H c x),hp1,hp2,hld',htw,
    RootOver.finishTw m' hp1 hp2 tw htw⟩

end FormDescent


set_option maxHeartbeats 800000 in
theorem Conjectures.LanglandsBridges.V4ReductiveFormPinnedDescent : (by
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
    ∃ (D:Finset (X × X)) (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 d.2=2) ∧
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) ∧
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) ∧
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) ∧
    (∀ d∈D,pair d.1 h≠0) ∧
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) ∧
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) ∧
    (∀ g:Γ,β g h=h) ∧
    Set.Finite (Set.range α) ∧ IsOpen (α.ker:Set Γ) ∧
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
    let pos:=D.filter fun d=>0 < pair d.1 h
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ) (σ:Γ →* Equiv.Perm (Fin n)),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    (∀ g i,w (σ g i)=α g (w i)) → (∀ g,σ g=1↔α g=1) →
    (∀ g,∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) →
    (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,α g d.1=d.1→∀ i j,t (σ g i) (σ g j)=t i j) →
    let poly:=fun {u v:ℕ} {A:Subgroup (M B u)ˣ} {C:Subgroup (M B v)ˣ} (e:A ≃* C)=>
      ∀ i:Z v,∃ f:MvPolynomial (Z u) B,(∀ j,IsSeparable F (f.coeff j)) ∧
        ∀ x:A,MvPolynomial.eval (pt x.val) f=pt (e x).val i
    ∃ (e:H ≃* G) (d:Γ→G),
    let tw:=fun (g:Γ) (x:M B n)=>(d g).val.val *
      (Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    poly e ∧ poly e.symm ∧ IsLocallyConstant d ∧
    (∀ g,∀ x:H,∃ y:H,(∀ i j,y.val.val i j=g (x.val.val i j)) ∧
      (e y).val.val=tw g (e x).val.val) ∧
    (∀ g x,x∈G→(∀ i j,IsSeparable F (x.val i j))→∀ i j,IsSeparable F (tw g x.val i j)) ∧
    (∀ g k x,x∈G→tw (g*k) x.val=tw g (tw k x.val))) := by
  classical
  intro p m hp F instF instA instFF B Γ M Z coord pt H van hcl hi hr hs
  obtain ⟨r,D,h2,hu,hc,hd,c,u,hsu,hm⟩ := FormDescent.extractTorus p m F H hcl hi hr hs
  obtain ⟨h,α,β,hh,hab,hD,hβ,hf,ho,hrest⟩ :=
    FormDescent.pinned p m F H hcl hi hr hs r D h2 hu hc hd c u hsu hm
  refine ⟨r,D,h,α,β,h2,hu,hc,hd,hh,hab,hD,hβ,hf,ho,?_⟩
  intro ev T pin model pos simple n w G σ hn hmod heq hw hk hg hpin
  obtain ⟨e,d,he⟩ := hrest n w G σ hn hmod heq hw hk hg hpin
  exact ⟨e,d,he.2⟩
