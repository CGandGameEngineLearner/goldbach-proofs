import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Patch

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

variable {D : Type*} [CommRing D] [Algebra ℚ D]

lemma cop (D : Type*) [CommRing D] [Algebra ℚ D] (i j : Fin S.G.n) (h : i ≠ j) :
    IsCoprime (baseP D (S.G.fZ i)) (baseP D (S.G.fZ j)) := by
  have he := (S.ok.cop i j h).map (liftRat (baseP D))
  unfold fQ at he
  rwa [liftZ,liftZ] at he

lemma extPts (t e x y : D)
    (h : ∀ i, atP t (S.G.fZ i) ∣ S.check P (atP t) i e x y) :
    ∃ u v : D[X], u.eval t = x ∧ v.eval t = y ∧
      ∀ i, baseP D (S.G.fZ i) ∣ S.check P (baseP D) i (C e) u v := by
  choose a b ha hb hd using fun i => S.localPoint P t e x y i (h i)
  obtain ⟨u,hu,hu'⟩ := crt_restore t x _ a ha (S.cop D)
  obtain ⟨v,hv,hv'⟩ := crt_restore t y _ b hb (S.cop D)
  refine ⟨u,v,hu,hv,fun i => ?_⟩
  let c := fun j => liftRat (baseP D) (S.cfs P i j)
  convert dvd_add (dvd_add (hd i) (dvd_mul_of_dvd_left (hv' i) (c 3)))
    (dvd_mul_of_dvd_left (hu' i) (c 2 + c 4*(u+a i))) using 1
  unfold check checkAt c; ring

lemma Fprod (D : Type*) [CommRing D] : baseP D S.G.F = ∏ i, baseP D (S.G.fZ i) := by
  rw [S.ok.F_eq,map_prod]

lemma patchPow (t c : D) (m : ℕ) (g : Fin S.G.n → D[X]) (h : ∀ i, (g i).eval t = c) :
    ∃ p : D[X], p.eval t = c ∧ ∀ i, baseP D (S.G.fZ i)^m ∣ p-g i :=
  crt_restore t c _ g h (fun i j hij => (S.cop D i j hij).pow)

lemma Fpow (m : ℕ) (p : D[X]) (h : ∀ i, baseP D (S.G.fZ i)^m ∣ p) :
    baseP D S.G.F ^ m ∣ p := by
  rw [S.Fprod,← Finset.prod_pow]
  exact Finset.prod_dvd_of_coprime (fun i _ j _ hij => (S.cop D i j hij).pow) (fun i _ => h i)

lemma extRem [IsDomain D] (t e x y : D) (hn : atP t S.G.F ≠ 0)
    (h : atP t S.G.H ∣ S.remQ P (atP t) e x y) :
    ∃ u v : D[X], u.eval t = x ∧ v.eval t = y ∧
      baseP D S.G.H ∣ S.remQ P (baseP D) (C e) u v := by
  have hF : baseP D S.G.F ≠ 0 := fun he => hn (by
    change (baseP D S.G.F).eval t = 0; rw [he,eval_zero])
  obtain ⟨u,v,hu,hv,hh⟩ := S.extPts P t e x y ((S.places P _ hn e x y).mp h)
  exact ⟨u,v,hu,hv,(S.places P _ hF _ _ _).mpr hh⟩

end Chart

end
end SFP
