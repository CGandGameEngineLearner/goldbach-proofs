import Mathlib

open Module LinearMap Submodule
namespace SDOrbit
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

private theorem dimO (a : B.IsAlt) (d : B.Nondegenerate) (P : Submodule K V) :
    finrank K P + finrank K (B.orthogonal P) = finrank K V := by
  have e : B.orthogonal ⊤ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact show x = 0 from d.1 x (fun y => a.isRefl y x (BilinForm.mem_orthogonal_iff.mp hx y trivial))
  rw [BilinForm.finrank_add_finrank_orthogonal a.isRefl P,e,inf_bot_eq,finrank_bot,add_zero]

private theorem grow (a : B.IsAlt) (P : Submodule K V) (h : P ≤ B.orthogonal P)
    {v : V} (hv : v ∈ B.orthogonal P) :
    P ⊔ K ∙ v ≤ B.orthogonal (P ⊔ K ∙ v) := by
  have t : P ⊔ K ∙ v ≤ B.orthogonal P := sup_le h (span_le.mpr (Set.singleton_subset_iff.mpr hv))
  intro x hx
  apply BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_sup.mp hy
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
  have e : B v x = 0 := by
    obtain ⟨z,hz,w,hw,rfl⟩ := mem_sup.mp hx
    obtain ⟨b,rfl⟩ := mem_span_singleton.mp hw
    simp [a.self_eq_zero, show B v z = 0 from a.isRefl z v (BilinForm.mem_orthogonal_iff.mp hv z hz)]
  simp [e, BilinForm.mem_orthogonal_iff.mp (t hx) u hu]

private abbrev X (P : Submodule K (V × V)) := P.map (LinearMap.fst K V V)
private abbrev Y (P : Submodule K (V × V)) := P.map (LinearMap.snd K V V)
private abbrev A (P : Submodule K (V × V)) := P.comap (inl K V V)
private abbrev C (P : Submodule K (V × V)) := P.comap (inr K V V)
private abbrev D (B : LinearMap.BilinForm K V) : LinearMap.BilinForm K (V × V) :=
  B.comp (LinearMap.fst K V V) (LinearMap.fst K V V) -
  B.comp (LinearMap.snd K V V) (LinearMap.snd K V V)

private theorem da (a : B.IsAlt) : (D B).IsAlt := by
  intro p
  change B p.1 p.1 - B p.2 p.2 = 0
  rw [a.self_eq_zero, a.self_eq_zero, sub_zero]

private theorem dd (d : B.Nondegenerate) : (D B).Nondegenerate := by
  have aux (x : V × V) (h : ∀ y, D B x y = 0) : x = 0 := by
    apply Prod.ext
    · apply d.1
      intro y
      simpa [D] using h (y,0)
    · apply d.1
      intro y
      simpa [D] using h (0,y)
  constructor
  · exact aux
  · intro x h
    apply Prod.ext
    · apply d.2
      intro y
      simpa [D] using h (y,0)
    · apply d.2
      intro y
      simpa [D] using h (0,y)

private theorem axes (B : LinearMap.BilinForm K V) (P : Submodule K (V × V)) :
    A ((D B).orthogonal P) = B.orthogonal (X P) ∧
    C ((D B).orthogonal P) = B.orthogonal (Y P) := by
  constructor
  · ext x
    simp [A, X, mem_comap, BilinForm.mem_orthogonal_iff, mem_map, D]
  · ext x
    simp [C, Y, mem_comap, BilinForm.mem_orthogonal_iff, mem_map, D]
    exact ⟨fun h x y => h y x,fun h x y => h y x⟩

private theorem dims (P : Submodule K (V × V)) :
    finrank K (X P) + finrank K (C P) = finrank K P ∧
    finrank K (Y P) + finrank K (A P) = finrank K P := by
  have aux (f : V × V →ₗ[K] V) (g : V →ₗ[K] V × V) (hg : Function.Injective g)
      (he : range g = ker f) : finrank K (P.map f) + finrank K (P.comap g) = finrank K P := by
    let k := f.domRestrict P
    have m (Q : Submodule K V) : finrank K (Q.map g) = finrank K Q := by
      rw [← range_domRestrict]
      exact (LinearEquiv.ofInjective _ (hg.comp Q.subtype_injective) : Q ≃ₗ[K] range (g.domRestrict Q)).finrank_eq.symm
    have e : (ker k).map P.subtype = (P.comap g).map g := by
      rw [map_comap_eq, he]
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨hz,z.property⟩
      · rintro ⟨hx,hp⟩
        exact ⟨⟨x,hp⟩,hx,rfl⟩
    have t : finrank K (ker k) = finrank K (P.comap g) := by
      rw [← m, ← e, ← range_domRestrict]
      exact (LinearEquiv.ofInjective (P.subtype.domRestrict (ker k))
        (P.subtype_injective.comp (ker k).subtype_injective)).finrank_eq
    rw [← t, ← range_domRestrict]
    exact k.finrank_range_add_finrank_ker
  exact ⟨aux _ _ inr_injective (ker_fst K V V).symm, aux _ _ inl_injective (ker_snd K V V).symm⟩

private def Good (P : Submodule K (V × V)) :=
  (∀ x : V, (x,0) ∈ P → x = 0) ∧ (∀ y : V, (0,y) ∈ P → y = 0)

private theorem outside {P R : Submodule K (V × V)} (hx : finrank K (X P) < finrank K (X R))
    (hy : finrank K (Y P) < finrank K (Y R)) : ∃ p ∈ R, p.1 ∉ X P ∧ p.2 ∉ Y P := by
  have u : ¬ X R ≤ X P := fun h => hx.not_ge (finrank_mono h)
  have v : ¬ Y R ≤ Y P := fun h => hy.not_ge (finrank_mono h)
  obtain ⟨p,hp,h₁⟩ : ∃ p ∈ R, p.1 ∉ X P := by
    by_contra! h
    exact u (by rintro _ ⟨p,hp,rfl⟩; exact h p hp)
  obtain ⟨q,hq,h₂⟩ : ∃ q ∈ R, q.2 ∉ Y P := by
    by_contra! h
    exact v (by rintro _ ⟨q,hq,rfl⟩; exact h q hq)
  by_cases b : p.2 ∈ Y P
  · by_cases c : q.1 ∈ X P
    · refine ⟨p+q,R.add_mem hp hq,fun h => h₁ ?_,fun h => h₂ ?_⟩
      · simpa using (X P).sub_mem (show p.1 + q.1 ∈ X P from h) c
      · simpa using (Y P).sub_mem (show p.2 + q.2 ∈ Y P from h) b
    exact ⟨q,hq,c,h₂⟩
  exact ⟨p,hp,h₁,b⟩

private theorem stepG {P : Submodule K (V × V)} (g : Good P) {p : V × V}
    (hx : p.1 ∉ X P) (hy : p.2 ∉ Y P) : Good (P ⊔ K ∙ p) := by
  have aux (Q : Submodule K V) (x y : V) (c : K) (h : x ∈ Q) (n : y ∉ Q)
      (e : x + c • y = 0) : c = 0 := by
    by_contra hc
    apply n
    have t : c • y ∈ Q := (eq_neg_of_add_eq_zero_right e).symm ▸ Q.neg_mem h
    simpa [hc] using Q.smul_mem c⁻¹ t
  constructor
  · intro x h
    obtain ⟨q,hq,w,hw,e⟩ := mem_sup.mp h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    have hc := aux (Y P) q.2 p.2 c ⟨q,hq,rfl⟩ hy (congrArg Prod.snd e)
    apply g.1
    rw [← e,hc,zero_smul,add_zero]; exact hq
  · intro x h
    obtain ⟨q,hq,w,hw,e⟩ := mem_sup.mp h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    have hc := aux (X P) q.1 p.1 c ⟨q,hq,rfl⟩ hx (congrArg Prod.fst e)
    apply g.2
    rw [← e,hc,zero_smul,add_zero]; exact hq

private theorem gd {P : Submodule K (V × V)} (g : Good P) :
    finrank K (X P) = finrank K P ∧ finrank K (Y P) = finrank K P := by
  have u : A P = ⊥ := eq_bot_iff.mpr fun x h => show x = 0 from g.1 x h
  have v : C P = ⊥ := eq_bot_iff.mpr fun x h => show x = 0 from g.2 x h
  have t := dims P
  rw [u,v,finrank_bot,add_zero,add_zero] at t
  exact t

private theorem fill (a : B.IsAlt) (P R : Submodule K (V × V)) (g : Good P)
    (i : P ≤ (D B).orthogonal P) (l : P ≤ R) (r : R ≤ (D B).orthogonal P)
    (m : ℕ) (h : finrank K P + m ≤ finrank K V)
    (hr : R ≤ (D B).orthogonal R ∧ finrank K P + m ≤ finrank K (X R) ∧
      finrank K P + m ≤ finrank K (Y R) ∨ R = (D B).orthogonal P ∧ B.Nondegenerate) :
    ∃ Q, P ≤ Q ∧ Good Q ∧ Q ≤ (D B).orthogonal Q ∧ finrank K Q = finrank K P + m ∧
      (R ≤ (D B).orthogonal R → Q ≤ R) := by
  induction m generalizing P R with
  | zero => exact ⟨P,le_rfl,g,i,rfl,fun _ => l⟩
  | succ m ih =>
    have full (d : B.Nondegenerate) (e : R = (D B).orthogonal P) :
        finrank K (X R) = finrank K V ∧ finrank K (Y R) = finrank K V := by
      have t := axes B R
      rw [e, BilinForm.orthogonal_orthogonal (dd d) (da a).isRefl] at t
      subst R
      have u : A P = ⊥ := eq_bot_iff.mpr fun x h => show x = 0 from g.1 x h
      have v : C P = ⊥ := eq_bot_iff.mpr fun x h => show x = 0 from g.2 x h
      constructor
      · have k := dimO a d (X ((D B).orthogonal P))
        rw [← t.1,u,finrank_bot,add_zero] at k
        exact k
      · have k := dimO a d (Y ((D B).orthogonal P))
        rw [← t.2,v,finrank_bot,add_zero] at k
        exact k
    have lt : finrank K (X P) < finrank K (X R) ∧ finrank K (Y P) < finrank K (Y R) := by
      rw [(gd g).1,(gd g).2]
      rcases hr with ⟨_,b,c⟩|⟨e,d⟩
      · omega
      · obtain ⟨b,c⟩ := full d e; omega
    obtain ⟨p,hp,hx,hy⟩ := outside lt.1 lt.2
    let S := P ⊔ K ∙ p
    have hs : finrank K S = finrank K P + 1 := finrank_sup_span_singleton (fun hp => hx ⟨p,hp,rfl⟩)
    have gs := stepG g hx hy
    have si := grow (da a) P i (r hp)
    have sl : S ≤ R := sup_le l (span_le.mpr (Set.singleton_subset_iff.mpr hp))
    by_cases b : R ≤ (D B).orthogonal R
    · have z : finrank K S + m ≤ finrank K (X R) ∧ finrank K S + m ≤ finrank K (Y R) := by
        rcases hr with ⟨_,u,v⟩|⟨e,d⟩
        · omega
        · obtain ⟨u,v⟩ := full d e; omega
      obtain ⟨Q,t,w,j,k,o⟩ := ih S R gs si sl (fun x hx => BilinForm.mem_orthogonal_iff.mpr
        fun y hy => BilinForm.mem_orthogonal_iff.mp (b hx) y (sl hy)) (by omega) (.inl ⟨b,z⟩)
      exact ⟨Q,le_sup_left.trans t,w,j,by omega,o⟩
    · have d := (hr.resolve_left (fun z => b z.1)).2
      obtain ⟨Q,t,w,j,k,_⟩ := ih S _ gs si si le_rfl (by omega) (.inr ⟨rfl,d⟩)
      exact ⟨Q,le_sup_left.trans t,w,j,by omega,fun h => (b h).elim⟩

private theorem extendG (a : B.IsAlt) (d : B.Nondegenerate) (P : Submodule K (V × V))
    (g : Good P) (i : P ≤ (D B).orthogonal P) :
    ∃ f : V ≃ₗ[K] V, (∀ x y, B (f x) (f y) = B x y) ∧ ∀ p ∈ P, f p.1 = p.2 := by
  have h : finrank K P ≤ finrank K V := (gd g).1 ▸ (X P).finrank_le
  obtain ⟨Q,l,w,j,k,_⟩ := fill a P _ g i i le_rfl (finrank K V - finrank K P)
    (by omega) (.inr ⟨rfl,d⟩)
  let u := (LinearMap.fst K V V).domRestrict Q
  have hu : Function.Bijective u := by
    constructor
    · intro x y e
      have t := Q.sub_mem x.property y.property
      change x.val.1 = y.val.1 at e
      have z : (0,x.val.2 - y.val.2) ∈ Q := by
        change (x.val.1 - y.val.1,x.val.2 - y.val.2) ∈ Q at t
        rwa [e,sub_self] at t
      exact Subtype.ext (Prod.ext e (sub_eq_zero.mp (w.2 _ z)))
    · apply range_eq_top.mp
      rw [show range u = X Q from range_domRestrict _ _]
      exact eq_top_of_finrank_eq ((gd w).1.trans (by omega))
  let e := LinearEquiv.ofBijective u hu
  let f := ((LinearMap.snd K V V).domRestrict Q).comp e.symm.toLinearMap
  have m (x : V) : (x,f x) ∈ Q := by
    have t : (e.symm x).val.1 = x := e.apply_symm_apply x
    change (x,(e.symm x).val.2) ∈ Q
    exact (Prod.ext t rfl : (e.symm x).val = (x,(e.symm x).val.2)) ▸ (e.symm x).property
  have b (x y : V) : B (f x) (f y) = B x y :=
    (sub_eq_zero.mp (show B x y - B (f x) (f y) = 0 from
      BilinForm.mem_orthogonal_iff.mp (j (m y)) _ (m x))).symm
  have inj : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply d.1
    intro z
    rw [← b,map_sub,hxy,sub_self,map_zero]
    rfl
  refine ⟨LinearEquiv.ofBijective f ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,b,?_⟩
  intro p hp
  change (e.symm (e ⟨p,l hp⟩)).val.2 = p.2
  rw [e.symm_apply_apply]

private theorem normal (a : B.IsAlt) (d : B.Nondegenerate) (L : Submodule K (V × V))
    (i : L ≤ (D B).orthogonal L) (k : finrank K L = finrank K V) :
    ∃ f : V ≃ₗ[K] V, (∀ x y, B (f x) (f y) = B x y) ∧ ∀ x y, (x,y) ∈ L ↔
      (∀ z ∈ A L, B x z = 0) ∧ f.symm y - x ∈ A L := by
  have t := dimO (da a) (dd d) L
  rw [Module.finrank_prod] at t
  have e := eq_of_le_of_finrank_le i (by omega)
  have r := axes B L
  rw [← e] at r
  have s : B.orthogonal (A L) = X L := by
    rw [r.1,BilinForm.orthogonal_orthogonal d a.isRefl]
  have v := dimO a d (A L)
  rw [s] at v
  have yx : finrank K (Y L) = finrank K (X L) := by have z := (dims L).2; omega
  have g : Good (⊥ : Submodule K (V × V)) := by
    constructor
    · intro x h; exact congrArg Prod.fst (show (x,(0 : V)) = 0 from h)
    · intro x h; exact congrArg Prod.snd (show ((0 : V),x) = 0 from h)
  obtain ⟨Q,_,w,j,q,o⟩ := fill a ⊥ L g bot_le bot_le (i.trans (by
    intro x hx; exact BilinForm.mem_orthogonal_iff.mpr fun z hz =>
      BilinForm.mem_orthogonal_iff.mp hx z ((show ⊥ ≤ L from bot_le) hz))) (finrank K (X L))
      (by rw [finrank_bot,zero_add]; exact (X L).finrank_le)
      (.inl ⟨i,by rw [finrank_bot,zero_add],by rw [finrank_bot,zero_add,yx]⟩)
  rw [finrank_bot,zero_add] at q
  have l := o i
  have eqx : X Q = X L := eq_of_le_of_finrank_le (map_mono l) ((gd w).1.trans q).ge
  have eqy : Y Q = Y L := eq_of_le_of_finrank_le (map_mono l) (((gd w).2.trans q).trans yx.symm).ge
  obtain ⟨f,b,u⟩ := extendG a d Q w j
  refine ⟨f,b,?_⟩
  intro x y
  constructor
  · intro h
    have hy : y ∈ Y Q := eqy.ge ⟨(x,y),h,rfl⟩
    obtain ⟨p,hp,ep⟩ := hy
    change p.2 = y at ep
    refine ⟨fun z hz => a.isRefl z x (BilinForm.mem_orthogonal_iff.mp
      (s.ge (show x ∈ X L from ⟨(x,y),h,rfl⟩)) z hz),?_⟩
    rw [← ep,← u p hp,f.symm_apply_apply]
    change (p.1 - x,0) ∈ L
    have h' : (p.1 - x,p.2 - y) ∈ L := L.sub_mem (l hp) h
    rwa [ep,sub_self] at h'
  · rintro ⟨hz,hm⟩
    have hx : x ∈ X Q := eqx.ge (s.le (BilinForm.mem_orthogonal_iff.mpr fun z h => a.isRefl x z (hz z h)))
    have hu : f.symm y ∈ X Q := by
      have h' : f.symm y - x ∈ X Q := eqx.ge ⟨(_,0),hm,rfl⟩
      simpa using (X Q).add_mem h' hx
    obtain ⟨p,hp,ep⟩ := hu
    change p.1 = f.symm y at ep
    have ey := u p hp
    rw [ep,f.apply_symm_apply] at ey
    have h' : (p.1 - (f.symm y - x),p.2 - 0) ∈ L := L.sub_mem (l hp) (show (f.symm y - x,0) ∈ L from hm)
    simpa [ep,← ey] using h'

private theorem moveIso (a : B.IsAlt) (d : B.Nondegenerate) (P R : Submodule K V)
    (i : P ≤ B.orthogonal P) (j : R ≤ B.orthogonal R) (k : finrank K P = finrank K R) :
    ∃ f : V ≃ₗ[K] V, (∀ x y, B (f x) (f y) = B x y) ∧ ∀ x, x ∈ P ↔ f x ∈ R := by
  let e := LinearEquiv.ofFinrankEq P R k
  let u := P.subtype.prod (R.subtype.comp e.toLinearMap)
  have g : Good (range u) := by
    constructor
    · rintro x ⟨z,hz⟩
      have t : e z = 0 := Subtype.ext (congrArg Prod.snd hz)
      have h : z = 0 := e.injective (t.trans (map_zero e).symm)
      subst z
      simpa using (congrArg Prod.fst hz).symm
    · rintro y ⟨z,hz⟩
      have h : z = 0 := Subtype.ext (congrArg Prod.fst hz)
      subst z
      simpa using (congrArg Prod.snd hz).symm
  have s : range u ≤ (D B).orthogonal (range u) := by
    rintro _ ⟨x,rfl⟩
    apply BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨y,rfl⟩
    change B y.val x.val - B (e y).val (e x).val = 0
    rw [BilinForm.mem_orthogonal_iff.mp (i x.property) _ y.property,
      BilinForm.mem_orthogonal_iff.mp (j (e x).property) _ (e y).property, sub_zero]
  obtain ⟨f,b,t⟩ := extendG a d _ g s
  have m (x : P) : f x = (e x).val := t _ ⟨x,rfl⟩
  refine ⟨f,b,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · exact (m ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property
  · obtain ⟨z,hz⟩ := e.surjective ⟨f x,hx⟩
    have h : z.val = x := f.injective ((m z).trans (congrArg Subtype.val hz))
    exact h ▸ z.property

private theorem realize (a : B.IsAlt) (d : B.Nondegenerate) (P : Submodule K V)
    (i : P ≤ B.orthogonal P) : ∃ L : Submodule K (V × V), finrank K L = finrank K V ∧
      (∀ x ∈ L, ∀ y ∈ L, B x.1 y.1 = B x.2 y.2) ∧ A L = P := by
  let L := (B.orthogonal P).comap (LinearMap.snd K V V) ⊓
    P.comap (LinearMap.fst K V V - LinearMap.snd K V V)
  have u : A L = P := by
    ext x
    change (0 ∈ B.orthogonal P ∧ x - 0 ∈ P) ↔ x ∈ P
    simp
  have v : Y L = B.orthogonal P := by
    apply le_antisymm
    · rintro _ ⟨p,hp,rfl⟩; exact hp.1
    · intro x hx
      exact ⟨(x,x),⟨hx,show x - x ∈ P by simp⟩,rfl⟩
  refine ⟨L,?_,?_,u⟩
  · have t := (dims L).2
    rw [u,v,add_comm,dimO a d] at t
    exact t.symm
  · intro x hx y hy
    have mx : x.1 - x.2 ∈ P := hx.2
    have my : y.1 - y.2 ∈ P := hy.2
    have yr : y.1 ∈ B.orthogonal P := by
      simpa using (B.orthogonal P).add_mem (i my) (show y.2 ∈ B.orthogonal P from hy.1)
    have t := BilinForm.mem_orthogonal_iff.mp yr _ mx
    have s := a.isRefl _ _ (BilinForm.mem_orthogonal_iff.mp (show x.2 ∈ B.orthogonal P from hx.1) _ my)
    rw [map_sub,LinearMap.sub_apply] at t
    rw [map_sub] at s
    exact (sub_eq_zero.mp t).trans (sub_eq_zero.mp s)

end SDOrbit
open SDOrbit

theorem Conjectures.Liuxiv.V1SymplecticDoublingOrbits : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (n : ℕ),
  B.IsAlt → B.Nondegenerate → Module.finrank K V = 2 * n →
  let Sp := fun g : V ≃ₗ[K] V => ∀ x y, B (g x) (g y) = B x y
  let Lag := fun L : Submodule K (V × V) =>
    Module.finrank K L = 2 * n ∧ ∀ x ∈ L, ∀ y ∈ L, B x.1 y.1 = B x.2 y.2
  let U := fun L : Submodule K (V × V) => L.comap (LinearMap.inl K V V)
  let idx := fun L => Module.finrank K (U L)
  let orbit := fun L M : Submodule K (V × V) =>
    ∃ g h, Sp g ∧ Sp h ∧ ∀ x y, (x,y) ∈ L ↔ (g x,h y) ∈ M
  (∀ i : ℕ, (∃ L, Lag L ∧ idx L = i) ↔ i ≤ n) ∧
  ∀ L, Lag L →
    (∃ a, Sp a ∧ ∀ x y, (x,y) ∈ L ↔
      (∀ z ∈ U L, B x z = 0) ∧ a.symm y - x ∈ U L) ∧
    ∀ M, Lag M → (orbit L M ↔ idx L = idx M)) := by
  intro K V _ _ _ _ B n a d dim Sp Lag U idx orbit
  have iso (L) (h : Lag L) : U L ≤ B.orthogonal (U L) := by
    intro x hx
    apply BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    exact (h.2 (y,0) hy (x,0) hx).trans (map_zero (B 0))
  have nf (L) (h : Lag L) := normal a d L (by
    intro x hx
    exact BilinForm.mem_orthogonal_iff.mpr fun y hy => sub_eq_zero.mpr (h.2 y hy x hx))
    (h.1.trans dim.symm)
  constructor
  · intro i
    constructor
    · rintro ⟨L,h,rfl⟩
      have u := dimO a d (U L)
      have v := finrank_mono (iso L h)
      unfold idx
      omega
    · intro hi
      have ex : ∃ P : Submodule K V, P ≤ B.orthogonal P ∧ finrank K P = i := by
        induction i with
        | zero => exact ⟨⊥,bot_le,finrank_bot _ _⟩
        | succ i ih =>
          obtain ⟨P,j,k⟩ := ih (by omega)
          have z := dimO a d P
          obtain ⟨v,hv,hn⟩ : ∃ v ∈ B.orthogonal P, v ∉ P := by
            by_contra! H
            have t := finrank_mono (show B.orthogonal P ≤ P from fun x hx => H x hx)
            omega
          exact ⟨_,grow a P j hv,(finrank_sup_span_singleton hn).trans (congrArg Nat.succ k)⟩
      obtain ⟨P,j,k⟩ := ex
      obtain ⟨L,t,u,v⟩ := realize a d P j
      refine ⟨L,⟨t.trans dim,u⟩,?_⟩
      change finrank K (A L) = i
      rw [v,k]
  intro L hl
  obtain ⟨f,b,t⟩ := nf L hl
  refine ⟨⟨f,b,t⟩,?_⟩
  intro M hm
  constructor
  · rintro ⟨g,h,_,_,s⟩
    have m (x) : x ∈ U L ↔ g x ∈ U M := by
      have e := s x 0
      rw [map_zero] at e
      exact e
    have e : range (g.toLinearMap.domRestrict (U L)) = U M := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩; exact (m x).mp x.property
      · intro y hy
        obtain ⟨x,rfl⟩ := g.surjective y
        exact ⟨⟨x,(m x).mpr hy⟩,rfl⟩
    have z := (LinearEquiv.ofInjective (g.toLinearMap.domRestrict (U L))
      (g.injective.comp (U L).subtype_injective)).finrank_eq
    rw [e] at z
    exact z
  · intro eq
    obtain ⟨r,c,u⟩ := nf M hm
    obtain ⟨g,hg,m⟩ := moveIso a d _ _ (iso L hl) (iso M hm) eq
    refine ⟨g,(f.symm.trans g).trans r,hg,?_,?_⟩
    · intro x y
      change B (r (g (f.symm x))) (r (g (f.symm y))) = B x y
      rw [c,hg,← b (f.symm x) (f.symm y),f.apply_symm_apply,f.apply_symm_apply]
    · intro x y
      change (x,y) ∈ L ↔ (g x,r (g (f.symm y))) ∈ M
      rw [t,u,r.symm_apply_apply,← map_sub]
      refine and_congr ?_ (m _)
      constructor
      · intro H z hz
        obtain ⟨w,rfl⟩ := g.surjective z
        rw [hg]
        exact H w ((m w).mpr hz)
      · intro H z hz
        exact (hg x z).symm.trans (H _ ((m z).mp hz))
