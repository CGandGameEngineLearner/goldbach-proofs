import Conjectures.Bsd.ClosureC05CouplingInputTheory.SmallArc
import Conjectures.Bsd.ClosureC05CouplingInputTheory.Supported

/-!
Adapted from OpenAI math (Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2):
OAI/NumberTheory/BSD/RADCOM/EC/Jet/{WidthAPI,Walls}.lean.
Axis directions, wall cutting, and WidthKernel provider.
-/

noncomputable section

namespace Conjectures.Bsd.C05Coupling.Kernel

open CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space
open scoped Classical

class WidthKernel : Prop where
  bpf {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {I : OptI A} {ι : Type} {c : ι → Color} {s : Finset ι}
    {T L M : HMat ι}
    (hT : T.Standard I.isSome c) (hL : L.Standard I.isSome c) (hM : M.Standard I.isSome c)
    (hTs : T.On s) (hLs : L.On s) (hMs : M.On s) (hpos : (T - L - M).PosDefOn s)
    {u v x : (E.powX A c).Fn}
    (hu : u ∈ (E.width I c L).sects) (hv : v ∈ (E.width I c M).sects)
    (hb : Bpf u v) (hx : x ∈ (E.width I c T).sects) :
    ∃ a ∈ (E.width I c (T - L)).sects, ∃ b ∈ (E.width I c (T - M)).sects, x = u * a + v * b
  triangle {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    {I : OptI A} {ι : Type} {c : ι → Color} {s : Finset ι}
    {T L M : HMat ι}
    (hT : T.Standard I.isSome c) (hL : L.Standard I.isSome c) (hM : M.Standard I.isSome c)
    (hTs : T.On s) (hLs : L.On s) (hMs : M.On s) (hpos : (T - L - M).PosDefOn s)
    (hL0 : 0 ≤ L) (hM0 : 0 ≤ M)
    {u v x : (E.powX A c).Fn}
    (hu : u ∈ (E.width I c L).sects) (hv : v ∈ (E.width I c M).sects)
    (hx : x ∈ (E.width I c T).sects)
    {d : Color} {i j : ι} (hij : i ≠ j) (his : i ∈ s) (hjs : j ∈ s)
    (hi : c i = d) (hj : c j = d)
    {P Q : (d.curve E).Proj A} {r t k : ℕ} (hk : r + t ≤ k)
    (hur : Associated u ((E.axisAt A d c i).comap ((d.curve E).zAt P) ^ r))
    (hvt : Associated v ((E.axisAt A d c j).comap ((d.curve E).zAt Q) ^ t))
    (hxk : (E.axisAt A d c i + E.axisAt A d c j).comap ((d.curve E).zAt (P + Q)) ^ k ∣ x) :
    ∃ a ∈ (E.width I c (T - L)).sects, ∃ b ∈ (E.width I c (T - M)).sects, x = u * a + v * b

variable {ι : Type} (E : Curve) (A : Type) [CommRing A] [E.Smooth A]
  (a : Color) (c : ι → Color)

def dir (i : ι) : (a.curve E).X A ⟶ E.powX A c :=
  Hom.pi fun j => if j = i then E.colorId A (c j) a else 0

theorem dir_additive (i : ι) : (dir E A a c i).Additive :=
  .pi fun j => by split; exact E.colorId_additive ..; exact .zero

variable {E A a c} {b : Color} {i j : ι}

theorem dir_axis :
    dir E A a c i ≫ E.axis A c j = if j = i then E.colorId A (c j) a else 0 := rfl

theorem dir_axisAt (hi : c i = a) :
    dir E A a c i ≫ E.axisAt A a c i = 𝟙 _ := by
  subst a
  rw [Curve.axisAt_self, dir_axis, ite_eq_left rfl, Curve.colorId_self]

theorem dir_axisAt_ne (h : j ≠ i) :
    dir E A a c i ≫ E.axisAt A b c j = 0 := by
  rw [Curve.axisAt, ← Category.assoc, dir_axis, ite_eq_right h]
  exact (E.colorId_additive ..).zero_comp

variable {E' : Curve} [E'.Smooth A] {X : Space A} [Space.Group (X := X)]

theorem Two.direction {d : E.X A ⟶ X} (hd : d.Additive) {u} (hu : Moved d u)
    {d' : E'.X A ⟶ X} (hd' : d'.Additive) {v} (hv : Moved d' v)
    (h : Held d' u) : Two u v :=
  Two.intro (CanCut.direction hd hu (by simp))
    (CanCut.direction hd' hv (by simpa [pair] using h))

section Coordinate
variable [IsLocalRing A]
variable {u : (E.powX A c).Fn} {r : ℕ} {P : (a.curve E).Proj A}

theorem moved_axis (hi : c i = a)
    (hu : Associated u ((E.axisAt A a c i).comap ((a.curve E).zAt P) ^ r)) :
    Moved (dir E A a c i) u :=
  .of_associated hu (.pow (.zAt_id (E.axisAt_additive ..) (dir_axisAt hi) _) _)

theorem held_axis (h : i ≠ j)
    (hu : Associated u ((E.axisAt A a c i).comap ((a.curve E).zAt P) ^ r)) :
    Held (dir E A b c j) u :=
  .of_associated hu (.pow (.comap (E.axisAt_additive ..) (dir_axisAt_ne h) (Curve.zAt_mem ..)) _)

theorem Two.axis {v : (E.powX A c).Fn} {s : ℕ} {Q : (b.curve E).Proj A}
    (hij : i ≠ j) (hi : c i = a) (hj : c j = b)
    (hu : Associated u ((E.axisAt A a c i).comap ((a.curve E).zAt P) ^ r))
    (hv : Associated v ((E.axisAt A b c j).comap ((b.curve E).zAt Q) ^ s)) :
    Two u v :=
  .direction (dir_additive ..) (moved_axis hi hu)
    (dir_additive ..) (moved_axis hj hv) (held_axis hij hu)

end Coordinate

omit [Space.Group (X := X)] in
theorem thick_zAt [IsLocalRing A] {f g h : X ⟶ E.X A} {P Q R : E.Proj A}
    {u v w : X.Fn} {r s k : ℕ}
    (hu : Associated u (f.comap (E.zAt P) ^ r))
    (hv : Associated v (g.comap (E.zAt Q) ^ s))
    (hw : h.comap (E.zAt R) ^ k ∣ w)
    (hk : r + s ≤ k)
    (hz : ∀ ⦃S⦄ (x : X S), f x = P.map (algebraMap A S) →
      g x = Q.map (algebraMap A S) → h x = R.map (algebraMap A S))
    {S} (x : X S) (hx : u x = 0) (hx' : v x = 0) :
    w x = 0 := by
  refine zero_pow_dvd hw (thick_two
    (Line.comap_mem _ f (E.zAt_mem P)) (Line.comap_mem _ g (E.zAt_mem Q))
    (Line.comap_mem _ h (E.zAt_mem R)) ?_ hk (nil_of_wall hu hx) (nil_of_wall hv hx'))
  intro S x
  simpa only [Hom.comap_apply, Curve.zAt_eq_zero] using hz x

theorem widthKernel [Curve.RR] [CubeLaw] [DivLES] : WidthKernel where
  bpf := by
    intro E A _ _ I _ _ _ T L M hT hL hM hs hLs hMs hpos u v x hu hv hb hx
    rw [E.width_sub I hL, E.width_sub I hM]
    exact Supported.bpf (.standard hT hs) (.standard hL hLs) (.standard hM hMs)
      hpos hu hv hb hx
  triangle := by
    intro E A _ _ _ I ι c s T L M hT hL hM hs hLs hMs hpos hLn hMn
      u v x hu hv hx d i j hij _ _ hi hj P Q r t k hk hur hvt hxk
    refine (Two.axis hij hi hj hur hvt).width hT hs hL hLs hM hMs hpos hLn hMn hu hv hx ?_
    intro S
    exact thick_zAt hur hvt hxk hk (fun _ _ h h' => by
      rw [Hom.add_apply, h, h', Curve.Proj.map_add])

end Conjectures.Bsd.C05Coupling.Kernel
