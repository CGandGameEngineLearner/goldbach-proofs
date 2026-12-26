import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.ApproxGroup

namespace PRank
noncomputable section
open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain

namespace Approx
open Filter Topology Polynomial

variable {K A D : Type} [Field K] [CommRing A] [IsDomain A] [NormedField D]
    [Algebra K D] [Algebra K A] {s : Sample A D}

def send (E : WeierstrassCurve K) {F : Type} [Field F] [Algebra K F]
    (i : F →ₐ[K] D) := Affine.Point.map (W':=E.toAffine) i

lemma fixed (h : s.Good K) (E : WeierstrassCurve K) :
    Fixed s (E.toAffine.baseChange D) :=
  ⟨h.const (isAlgebraic_algebraMap E.a₁),h.const (isAlgebraic_algebraMap E.a₂),
    h.const (isAlgebraic_algebraMap E.a₃),h.const (isAlgebraic_algebraMap E.a₄),
    h.const (isAlgebraic_algebraMap E.a₆)⟩

variable {E : WeierstrassCurve K} {ι : L K →ₐ[K] D}

lemma eventual_translate (h : s.Good K) (R : B E) {f g a b : ℕ → D} {x y v w : D}
    (hf : s.Near f x) (hg : s.Near g y) (ha : s.Near a v) (hb : s.Near b w)
    {p : (E.toAffine.baseChange D).Nonsingular x y} {q : (E.toAffine.baseChange D).Nonsingular v w}
    (he : send E ι R + Affine.Point.some x y p = Affine.Point.some v w q) :
    ∀ᶠ n in u, ∀ (p' : (E.toAffine.baseChange D).Nonsingular (f n) (g n))
        (q' : (E.toAffine.baseChange D).Nonsingular (a n) (b n)),
      send E ι R + Affine.Point.some _ _ p' = Affine.Point.some _ _ q' := by
  cases R with
  | zero =>
    rw [← Affine.Point.zero_def,map_zero,zero_add,Affine.Point.some.injEq] at he
    filter_upwards [hf.equ (he.1.symm ▸ ha),hg.equ (he.2.symm ▸ hb)] with n hx hy
    intro p' q'
    rw [← Affine.Point.zero_def,map_zero,zero_add,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩
  | some t r hR =>
    unfold send at he ⊢
    simp only [Affine.Point.map_some] at he ⊢
    have hsum := eventually_sum (fixed h E)
      (h.const ((Algebra.IsAlgebraic.isAlgebraic t).algHom ι))
      (h.const ((Algebra.IsAlgebraic.isAlgebraic r).algHom ι)) hf hg ha hb he
    exact hsum.mono fun _ hh => hh ((E.toAffine.baseChange_nonsingular ι.injective t r).mpr hR)

omit [NormedField D] in
lemma concentrate {T : Type} (f : T → D) (t : ℕ → T)
    (h : (Set.range f).Finite) : ∃ r, ∀ᶠ n in u, f (t n) = r := by
  have : Finite (Set.range f) := h.to_subtype
  have a : ∀ᶠ n in u, ∃ x : Set.range f, f (t n) = x.val :=
    Eventually.of_forall fun n => ⟨⟨_,_,rfl⟩,rfl⟩
  obtain ⟨r,hr⟩ := (Ultrafilter.eventually_exists_iff (f:=U)
    (P:=fun x : Set.range f => fun n => f (t n) = x.val)).mp a
  exact ⟨r,hr⟩

lemma transfer [IsAlgClosed D] [E.IsElliptic] (h : s.Good K)
    {T : Type} (τ : T → D →ₐ[K] D) (hi : ∀ t, Isometry (τ t))
    (hfin : ∀ x : D, (Set.range (fun t => τ t x)).Finite)
    (z : T → B E) (P : (E.toAffine.baseChange D).Point)
    (hp : ∀ t, send E ι (z t) + P = send E (τ t) P) :
    ∃ Q : B E, ∀ t, send E ι (z t) + send E ι Q = send E (τ t) (send E ι Q) := by
  cases P with
  | zero =>
    refine ⟨0,fun t => ?_⟩
    rw [map_zero]
    exact hp t
  | some x y hP =>
    have : (E.toAffine.baseChange D).IsElliptic := by
      change (E.map (algebraMap K D)).IsElliptic;infer_instance
    obtain ⟨f,hf⟩ := h.choose ι x
    obtain ⟨g,hg⟩ := h.choose ι y
    have hn : ∀ᶠ n in u, (E.toAffine.baseChange (L K)).Nonsingular (f n) (g n) :=
      (hf.eqns hg (fixed h E) hP).mono fun n he =>
        (E.toAffine.baseChange_nonsingular ι.injective _ _).mp he
    by_contra! no
    let Q (n : ℕ) : B E :=
      if a : (E.toAffine.baseChange (L K)).Nonsingular (f n) (g n) then
        .some _ _ a else 0
    choose t ht using fun n => no (Q n)
    obtain ⟨v,hv⟩ := concentrate _ t (hfin x)
    obtain ⟨w,hw⟩ := concentrate _ t (hfin y)
    obtain ⟨n₀,hv₀,hw₀⟩ := (hv.and hw).exists
    let k := t n₀
    have hv' : ∀ᶠ n in u, τ (t n) x = τ k x := hv.mono fun _ he => he.trans hv₀.symm
    have hw' : ∀ᶠ n in u, τ (t n) y = τ k y := hw.mono fun _ he => he.trans hw₀.symm
    have hf' := hf.transform h (fun n => τ (t n)) (fun n => hi _) hv'
    have hg' := hg.transform h (fun n => τ (t n)) (fun n => hi _) hw'
    have hpk := hp k
    rw [send,send,Affine.Point.map_some] at hpk
    have ht' := eventual_translate h (z k) (ι:=ι) hf hg hf' hg' hpk
    obtain ⟨n,h1,h2,h3,h4⟩ := (hn.and (hv'.and (hw'.and ht'))).exists
    have hz : send E ι (z (t n)) = send E ι (z k) := by
      refine add_right_cancel ((hp (t n)).trans (Eq.trans ?_ (hp k).symm))
      simp only [send,Affine.Point.map_some,Affine.Point.some.injEq]
      exact ⟨h2,h3⟩
    apply ht n
    rw [hz,show Q n = Affine.Point.some _ _ h1 by simp only [Q,dite_eq_left h1]]
    simp only [send,Affine.Point.map_some]
    exact h4 _ _

end Approx

end
end PRank
