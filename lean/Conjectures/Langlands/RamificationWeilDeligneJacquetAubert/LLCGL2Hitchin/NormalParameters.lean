
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.WDIsomorphism
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCGL2Bijection



/-! Read normalized parameters from simultaneous normal forms. No coordinates
are chosen on the underlying plane, and no normal form is part of the input. -/


noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

open DepthZero
namespace WD.Datum

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {q : ℕ}

inductive Realizes (D : Datum K V q) (b : Scale q K) : Parameter q K → Prop
  | split (x y : Tame q K)
    (h : D.Principal x.2.val.val x.1.val y.2.val.val y.1.val) : Realizes D b (.split s(x,y))
  | special (x : Tame q K) (h : D.Jordan x.2.val.val (x.1.val * b.t.val)) :
    Realizes D b (.special x)
  | induced (r a : Kˣ) (ha : (a ^ q) ^ q = a) (hr : a ^ q ≠ a)
    (h : D.Induction a.val r.val) :
    Realizes D b (.induced (r, DepthZero.orbit a ha hr))

variable {D : Datum K V q} {E : Datum K W q} {b : Scale q K}
  {p p' : Parameter q K}

def fixedUnit (a : K) (ha : a ≠ 0) (he : a ^ q = a) : DepthZero.inertia q K :=
  ⟨Units.mk0 a ha, by
    change (Units.mk0 a ha) ^ q = _
    exact Units.ext ((Units.val_pow_eq_pow_val _ _).trans he)⟩

theorem realizes_some [CharZero K] (D : Datum K V q) (b : Scale q K) :
    ∃ p, D.Realizes b p := by
  rcases D.classification with hs | hs | hs
  · obtain ⟨hn, v, w, a, c, r, s, hi, hv, hw, fv, fw, ha, hc⟩ := hs
    let x : Tame q K := (Units.mk0 r (D.eigen_ne (hi.ne_zero 0) fv),
      fixedUnit a (inertia_ne (hi.ne_zero 0) hv) ha)
    let y : Tame q K := (Units.mk0 s (D.eigen_ne (hi.ne_zero 1) fw),
      fixedUnit c (inertia_ne (hi.ne_zero 1) hw) hc)
    exact ⟨_, .split x y ⟨hn, v, w, hi, hv, fv, hw, fw⟩⟩
  · obtain ⟨v, a, r, hi, ht, hf, _, ha⟩ := hs
    let u := Units.mk0 r (D.eigen_ne (hi.ne_zero 0) hf)
    let x : Tame q K := (u * b.t⁻¹, fixedUnit a (inertia_ne (hi.ne_zero 0) (ht v)) ha)
    refine ⟨_, .special x ⟨v, hi, ht v, ?_⟩⟩
    rw [← Units.val_mul, show x.1 * b.t = u by exact inv_mul_cancel_right u b.t]
    exact hf
  · obtain ⟨hn, v, a, r, hi, ht, _, hf, hr, ha⟩ := hs
    have nr : r ≠ 0 := by
      rintro rfl
      exact D.frob_ne (D.frob_ne (hi.ne_zero 0)) (hf.trans (zero_smul K v))
    let u := Units.mk0 a (inertia_ne (hi.ne_zero 0) ht)
    have hu : (u ^ q) ^ q = u := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact ha
    have hne : u ^ q ≠ u := fun e =>
      hr ((Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val e))
    exact ⟨_, .induced (Units.mk0 r nr) u hu hne ⟨hn, v, hi, ht, hf⟩⟩

theorem Realizes.det (h : D.Realizes b p) :
    LinearMap.det D.T = (determinant p).2.val.val ∧
    LinearMap.det D.F = (determinant p).1.val := by
  cases h with
  | split x y h =>
    obtain ⟨_, v, w, hi, hv, fv, hw, fw⟩ := h
    exact D.split_det hi hv hw fv fw
  | special x h =>
    obtain ⟨v, hi, hv, fv⟩ := h
    have e := D.special_det b.sq_eq b.t.ne_zero hi hv fv
    rw [sq, sq] at e
    rw [determinant, sq]
    exact e
  | induced r a ha hr h =>
    obtain ⟨_, v, hi, hv, fv⟩ := h
    obtain ⟨et, ef⟩ := D.induced_det hi hv fv
    rw [pow_succ', ← Units.val_pow_eq_pow_val] at et
    exact ⟨et, ef⟩

theorem Realizes.central {π : Label b} (h : D.Realizes b (correspond π)) :
    LinearMap.det D.T = (DepthZero.central π).2.val.val ∧
    LinearMap.det D.F = (DepthZero.central π).1.val := by
  rw [← determinant_central]
  exact h.det

theorem Realizes.transport (h : D.Realizes b p) (e : D.Isomorphic E) : E.Realizes b p := by
  obtain ⟨f, ft, ff, fn⟩ := e
  have zero (hn : D.N = 0) : E.N = 0 := by
    ext x
    obtain ⟨v, rfl⟩ := f.surjective x
    simp [← fn, hn]
  cases h with
  | split x y h =>
    obtain ⟨hn, v, w, hi, hv, fv, hw, fw⟩ := h
    exact .split x y ⟨zero hn, f v, f w, transport_independence f hi,
      map_eigen ft hv, map_eigen ff fv, map_eigen ft hw, map_eigen ff fw⟩
  | special x h =>
    obtain ⟨v, hi, hv, fv⟩ := h
    exact .special x ⟨f v, by rw [← fn]; exact transport_independence f hi,
      map_eigen ft hv, map_eigen ff fv⟩
  | induced r a ha hr h =>
    obtain ⟨hn, v, hi, hv, fv⟩ := h
    exact .induced r a ha hr ⟨zero hn, f v, by rw [← ff]; exact transport_independence f hi,
      map_eigen ft hv, by rw [← ff, ← ff, fv, map_smul]⟩

lemma tame_ext {x y : Tame q K} (ht : x.2.val.val = y.2.val.val)
    (hf : x.1.val = y.1.val) : x = y :=
  Prod.ext (Units.ext hf) (Subtype.ext (Units.ext ht))

lemma jordan_ne {a r : K} (h : D.Jordan a r) : D.N ≠ 0 := by
  obtain ⟨v, hi, _⟩ := h
  exact fun en => hi.ne_zero 1 (show D.N v = 0 by simp [en])

lemma not_both {a r c s t u : K} (h : D.Principal a r c s)
    (k : D.Induction t u) (hne : t ^ q ≠ t) : False := by
  obtain ⟨hn, v, hi, hv, fv⟩ := k
  obtain ⟨_, x, y, hk, ht, hf, _⟩ := h
  exact D.reducible_of_eigenvector (hk.ne_zero 0) ht hf
    ((D.induction_criterion hn hi hv fv).mpr hne)

lemma power_ne {a : Kˣ} (h : a ^ q ≠ a) : a.val ^ q ≠ a.val :=
  fun he => h (Units.ext ((Units.val_pow_eq_pow_val _ _).trans he))

theorem Realizes.unique (h : D.Realizes b p) (k : D.Realizes b p') : p = p' := by
  have e : D.Isomorphic D := ⟨LinearEquiv.refl _ _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  cases h with
  | split x y h =>
    cases k with
    | split u v k =>
      apply congrArg Parameter.split
      rw [eq_comm, Sym2.eq_iff]
      rcases (principal_iff h k).mp e with ⟨a,r,c,s⟩ | ⟨a,r,c,s⟩
      · exact .inl ⟨tame_ext a r, tame_ext c s⟩
      · exact .inr ⟨tame_ext a r, tame_ext c s⟩
    | special _ k => exact (jordan_ne k h.1).elim
    | induced _ _ _ hn k => exact (not_both h k (power_ne hn)).elim
  | special x h =>
    cases k with
    | split _ _ k => exact (jordan_ne h k.1).elim
    | special y k =>
      obtain ⟨ht, hf⟩ := (jordan_iff h k).mp e
      exact congrArg Parameter.special (tame_ext ht (mul_right_cancel₀ b.t.ne_zero hf)).symm
    | induced _ _ _ _ k => exact (jordan_ne h k.1).elim
  | induced r a ha hr h =>
    cases k with
    | split _ _ k => exact (not_both k h (power_ne hr)).elim
    | special _ k => exact (jordan_ne k h.1).elim
    | induced s c hc hs k =>
      obtain ⟨hf, ht⟩ := (induction_iff h k).mp e
      symm
      apply congrArg Parameter.induced
      refine Prod.ext (Units.ext hf) ((orbit_eq_iff c a hc ha hs hr).mpr ?_)
      rw [← Units.val_pow_eq_pow_val] at ht
      exact ht.imp Units.ext Units.ext

theorem Realizes.iso (h : D.Realizes b p) (k : E.Realizes b p') (eq : p = p') :
    D.Isomorphic E := by
  cases h <;> cases k <;> simp only [Parameter.split.injEq, Parameter.special.injEq,
    Parameter.induced.injEq, Prod.mk.injEq, reduceCtorEq] at eq
  · rename_i x y h u v k
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.identify k
    · exact h.swap.identify k
  · rename_i x h y k
    subst y
    exact h.identify k
  · rename_i r a ha hr h s c hc hs k
    obtain ⟨rfl, he⟩ := eq
    apply (induction_iff h k).mpr
    refine ⟨rfl, ?_⟩
    rw [← Units.val_pow_eq_pow_val]
    exact ((orbit_eq_iff c a hc ha hs hr).mp he.symm).imp
      (congrArg Units.val) (congrArg Units.val)

theorem Realizes.iso_iff (h : D.Realizes b p) (k : E.Realizes b p') :
    D.Isomorphic E ↔ p = p' := ⟨fun e => (h.transport e).unique k, h.iso k⟩

def readParameter [CharZero K] (b : Scale q K) (D : Datum K V q) : Parameter q K :=
  (D.realizes_some b).choose

theorem read_spec [CharZero K] (b : Scale q K) (D : Datum K V q) :
    D.Realizes b (D.readParameter b) := (D.realizes_some b).choose_spec

theorem isomorphic_iff [CharZero K] (b : Scale q K) :
    D.Isomorphic E ↔ D.readParameter b = E.readParameter b :=
  (D.read_spec b).iso_iff (E.read_spec b)

end WD.Datum
end LanglandsGaloisGeo.LLCGL2Hitchin

