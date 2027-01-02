-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.ReadIso in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob e483933e76be736fdd8c42b6a9242607880a8762.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.KernelIso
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


open PinTurns PinFlag
open PinMatch (propagation conjugate)
variable {J' : Subgroup (G × F)}

def Linked (T : TorusChart r G) (S : TorusChart r F) (J' : Subgroup (G × F)) (x : Xr r) :=
  ∃ (y : Xr r) (U : K → G) (V : K → F), RootMap T G x (fun t => (U t).val) ∧
    RootMap S F y (fun t => (V t).val) ∧ ∀ t, (U t,V t) ∈ J'

omit [IsAlgClosed K] in
theorem linked_conj {a b c d x : Xr r} (h1 : pairing a b = 2) (h2 : pairing c d = 2)
    {g : G} {h : F} (gh : (g,h) ∈ J')
    (he : ∀ t, g.val * T.t t * g.val⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹))
    (hf : ∀ t, h.val * S.t t * h.val⁻¹ = S.t (t * coEval d (wtEval c t)⁻¹))
    (hx : Linked T S J' x) : Linked T S J' (reflWeight a b x) := by
  obtain ⟨y,U,V,hU,hV,hy⟩ := hx
  exact ⟨reflWeight c d y,fun t => g⁻¹*U t*g,fun t => h⁻¹*V t*h,
    conjugate h1 _ g.property he hU,conjugate h2 _ h.property hf hV,
    fun t => J'.mul_mem (J'.mul_mem (J'.inv_mem gh) (hy t)) gh⟩


theorem matched (hg : GeomReductive G) (hreg : ∀ a, Positive T G a → H a ≠ 0)
    (he : ∀ a, extreme (PinDense.pos T H) a → a ∈ Δ)
    (hu : ∀ a ∈ Δ, FullPair T w a (c a) (p a) (U a) (V a))
    (hy : ∀ a ∈ Δ, FullPair S d a (c a) (q a) (Y a) (Z a)) :
    ∀ a, Positive T G a → Linked T S (J w d Δ U V Y Z) a := by
  let J₀ := J w d Δ U V Y Z
  refine propagation hg _ H hreg ?_
  intro a ha
  have hi := he a ha
  have h1 := hu a hi
  have h2 := hy a hi
  have hp (s : K) : (U a s,Y a s) ∈ J₀ :=
    Subgroup.subset_closure (Or.inr (Or.inl ⟨⟨a,hi⟩,s,rfl⟩))
  have hn (s : K) : (V a s,Z a s) ∈ J₀ :=
    Subgroup.subset_closure (Or.inr (Or.inr ⟨⟨a,hi⟩,s,rfl⟩))
  have hturn : (turn (U a) (V a) 1,turn (Y a) (Z a) 1) ∈ J₀ :=
    J₀.mul_mem (J₀.mul_mem (hp _) (hn _)) (hp _)
  exact ⟨⟨a,U a,Y a,h1.pos,h2.pos,hp⟩,c a,
    h1.in_subgroup G (fun s => (U a s).property) (fun s => (V a s).property),
    fun _ hx => linked_conj h1.pair h2.pair hturn (h1.reflect 1) (h2.reflect 1) hx⟩

end
end IsoPair

namespace IsoPeel
noncomputable section
open Orbit4 PinnedJet PinBundle MvPolynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinPeel (coords Input Word evalWord raises supplied readout)

variable {K : Type} [Field K] {n m r : ℕ} {G : Subgroup (Sq K n)ˣ} {A : Subgroup (Sq K m)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}
    {a : Xr r} {T : TorusChart r G} {S : TorusChart r A} {J : Subgroup (G × A)}
    {F H : G → A}

theorem single (J : Subgroup (G × A)) (h : IsoPair.fiber J = ⊥)
    {x : G} {y z : A} (hy : (x,y) ∈ J) (hz : (x,z) ∈ J) : y = z := by
  have hh : y⁻¹*z ∈ IsoPair.fiber J := by
    change (1,y⁻¹*z) ∈ J
    simpa using J.mul_mem (J.inv_mem hy) hz
  rw [h,Subgroup.mem_bot,inv_mul_eq_one] at hh
  exact hh

def polynomial (F : G → A) : Prop :=
  ∀ i j, ∃ p : Input K n, ∀ y, eval (coords y) p = (F y).val.val i j

theorem mul_poly {H : G → A} (hf : polynomial F) (hh : polynomial H) :
    polynomial (fun y => F y * H y) := by
  choose f hF using hf
  choose g hH using hh
  intro i j
  refine ⟨∑ u, f i u * g u j,?_⟩
  intro y
  change _ = ((F y).val.val * (H y).val.val) i j
  simp only [map_sum,map_mul,hF,hH,Matrix.mul_apply]

theorem root_poly {U : Xr r → K → A} (hu : RootMap S A a (fun t => (U a t).val)) (p : Input K n) :
    polynomial (fun y : G => U a (eval (coords y) p)) := by
  intro i j
  obtain ⟨q,hq⟩ := hu.2.2.2.2.1 i j
  refine ⟨Polynomial.eval₂ C p q,?_⟩
  intro y
  have h : (eval (coords y)).comp (Polynomial.eval₂RingHom C p) =
      Polynomial.evalRingHom (eval (coords y) p) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  exact (DFunLike.congr_fun h q).trans (hq _).symm

def Both (F : G → A) := polynomial F ∧ polynomial (fun y => (F y)⁻¹)

theorem both_one : Both (fun _ : G => (1 : A)) := by
  have h : polynomial (fun _ : G => (1 : A)) := by
    intro i j
    exact ⟨C ((1 : Sq K m) i j),fun _ => eval_C _⟩
  exact ⟨h,by simpa only [inv_one] using h⟩

theorem Both.mul (hf : Both F) (hh : Both H) :
    Both (fun y => F y * H y) := by
  refine ⟨mul_poly hf.1 hh.1,?_⟩
  simp only [mul_inv_rev]
  exact mul_poly hh.2 hf.2

theorem both_root {V : K → A} (hv : RootMap S A a (fun t => (V t).val))
    (p : Input K n) : Both (fun z : G => V (eval (coords z) p)) := by
  have hi (t : K) : (V t)⁻¹ = V (-t) := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    exact (hv.2.2.1 t (-t)).symm.trans (by rw [add_neg_cancel];exact hv.2.1)
  refine ⟨root_poly (G := G) (a := a) (U := fun _ => V) hv p,?_⟩
  simp only [hi]
  simpa only [map_neg] using root_poly (G := G) (a := a) (U := fun _ => V) hv (-p)

theorem Both.coords (h : Both F) (i : Idx m) :
    ∃ p : MP K n, ∀ y : G, eval (point y.val) p = point (F y).val i := by
  let Q : Fin n × Fin n → MP K n := fun v => X (true,v)
  have he (y : G) : (fun j => eval (point y.val) (Q j)) = PinPeel.coords y := by
    funext j
    rw [show Q j = X (true,j) from rfl,eval_X]
    rfl
  rcases i with ⟨u,i,j⟩
  cases u
  · obtain ⟨P,hP⟩ := h.2 i j
    refine ⟨bind₁ Q P,fun y => ?_⟩
    rw [Orbit4.eval_bind,he]
    exact hP y
  · obtain ⟨P,hP⟩ := h.1 i j
    refine ⟨bind₁ Q P,fun y => ?_⟩
    rw [Orbit4.eval_bind,he]
    exact hP y

theorem paired_word {U : Xr r → K → G}
    (hu : ∀ x, Positive T G x → ∃ (a : Xr r) (V : K → A),
      RootMap S A a (fun t => (V t).val) ∧ ∀ t, (U x t,V t) ∈ J)
    (l : Word K n r) (hl : ∀ z ∈ l, Positive T G z.1) :
    ∃ F : G → A, Both F ∧ ∀ y : G, (evalWord U l y,F y) ∈ J := by
  induction l with
  | nil => exact ⟨fun _ => 1,both_one,fun _ => J.one_mem⟩
  | cons z l ih =>
    obtain ⟨a,V,hV,hJ⟩ := hu z.1 (hl _ List.mem_cons_self)
    obtain ⟨F,hF,hf⟩ := ih (fun t hm => hl t (List.mem_cons_of_mem _ hm))
    refine ⟨_,(both_root (G := G) hV z.2).mul hF,?_⟩
    intro y
    exact J.mul_mem (hJ (eval (coords y) z.2)) (hf y)

/-- Read the second matrix in a correspondence using polynomial coordinates
of its first matrix when the latter raises heights strictly off the identity. -/
theorem single_read [IsAlgClosed K] (h : Model G w R)
    (ht : ∀ t, (T.t t).val = tor w t) (b : Xr r)
    (hroot : ∀ x, Positive T G x → ∃ (y : Xr r) (U : K → G) (V : K → A),
      RootMap T G x (fun t => (U t).val) ∧ RootMap S A y (fun t => (V t).val) ∧
      ∀ t, (U t,V t) ∈ J)
    (hker : IsoPair.fiber J = ⊥) :
    ∀ i : Idx m, ∃ p : MP K n, ∀ z ∈ J, raises w b z.1 →
      MvPolynomial.eval (point z.1.val) p = point z.2.val i := by
  classical
  have pick (x : Xr r) : ∃ U : K → G, Positive T G x →
      RootMap T G x (fun t => (U t).val) ∧
      ∃ (y : Xr r) (V : K → A), RootMap S A y (fun t => (V t).val) ∧
        ∀ t, (U t,V t) ∈ J := by
    by_cases hx : Positive T G x
    · obtain ⟨y,U,V,hu,hv,hJ⟩ := hroot x hx
      exact ⟨U,fun _ => ⟨hu,y,V,hv,hJ⟩⟩
    exact ⟨fun _ => 1,fun hp => False.elim (hx hp)⟩
  choose U hU using pick
  have hs : supplied T b U := fun x hx _ => (hU x hx).1
  obtain ⟨l,hl,hword⟩ := readout h ht hs
  obtain ⟨F,hF,hf⟩ := paired_word (S := S) (J := J) (T := T) (U := U)
    (fun x hx => (hU x hx).2) l (fun z hz => (hl z hz).1)
  intro i
  obtain ⟨P,hP⟩ := hF.coords i
  refine ⟨P,?_⟩
  rintro ⟨x,y⟩ hxy hx
  have hh := hf x
  rw [← hword x hx] at hh
  have he : F x = y := single J hker hh hxy
  exact (hP x).trans (congrArg (fun t : A => point t.val i) he)

end
end IsoPeel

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

theorem read_one {E : Xr r → K → G} {E₂ : Xr r → K → F}
    (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t) (s : Xr r)
    (hr : ∀ x, Positive T G x → Linked T S (J w d Δ U V Y Z) x)
    (hk : fiber (J w d Δ U V Y Z) = ⊥)
    (hh : ∀ i : ↥Δ, ∀ a : K, pairCurves Δ E E₂ i a ∈ J w d Δ U V Y Z)
    (hi : ∀ i : ↥Δ, ∀ a : K, (pairCurves Δ E E₂ i a)⁻¹ = pairCurves Δ E E₂ i (-a))
    (hl : ∀ i : ↥Δ, ∀ a : K, Lower (height w s) (E i.val a).val.val) :
    SingleRead Δ E E₂ := by
  have hs : family (pairCurves Δ E E₂) ≤ J w d Δ U V Y Z := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,a,rfl⟩
    exact hh i a
  intro i
  obtain ⟨P,hP⟩ := IsoPeel.single_read (S := S) (J := J w d Δ U V Y Z) h ht s hr hk i
  refine ⟨P,?_⟩
  intro z hz
  apply hP z (hs hz)
  exact PinFinish.raises_lower s z.1 (PinPair.lower_family (MonoidHom.fst G F) hi hl z hz)

theorem readBoth (hg : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hf : Model F d R) (hs : ∀ t, (S.t t).val = tor d t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (hreg' : ∀ x, Positive S F x → H' x ≠ 0)
    (he : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber T H) x)
    (he' : ∀ x, x ∈ Δ ↔ extreme (PinHeight.chamber S H') x)
    (hc : ∀ x ∈ Δ, (x,c x) ∈ R)
    (hp : ∀ x ∈ Δ, PinFlag.FullPair T w x (c x) (p x) (U x) (V x))
    (hq : ∀ x ∈ Δ, PinFlag.FullPair S d x (c x) (q x) (Y x) (Z x))
    (hk : fiber (J w d Δ U V Y Z) = ⊥)
    (rules : Rules (pairedT G F w d) (pairCurves Δ U Y) (pairCurves Δ V Z)) :
    SingleRead Δ U Y ∧ SingleRead Δ V Z := by

  have hrts := matched (PinLines.geom hg) hreg (fun a => (he a).mpr) hp hq
  have sys := PinPair.system_of_pairs hg ht hreg (fun x => (he x).mp) hc hp
  let s := PinPair.heightVec H
  have pos (a) (ha : a ∈ Δ) : 0 < PinCheck.dot a s := by
    rw [show s = PinPair.heightVec H from rfl, PinPair.dot_height]
    exact ((he a).mp ha).1.2
  have neg (x) (hx : x ∈ Δ) : 0 < PinCheck.dot (-x) (-s) := by
    simpa only [PinCheck.dot,Pi.neg_apply,neg_mul_neg] using pos x hx
  constructor
  · refine read_one hg ht s hrts hk ?_ rules.invU ?_
    · exact fun i a => Subgroup.subset_closure (Or.inr (Or.inl ⟨i,a,rfl⟩))
    · exact fun i a => (sys.pos _ i.property).lower hg s (pos _ i.property) a
  · refine read_one hg ht (-s) hrts hk ?_ rules.invV ?_
    · exact fun i a => Subgroup.subset_closure (Or.inr (Or.inr ⟨i,a,rfl⟩))
    · exact fun i a => (sys.neg _ i.property).lower hg (-s) (neg _ i.property) a

end
end IsoPair
