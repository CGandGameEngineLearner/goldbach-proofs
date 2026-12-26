import Conjectures.Bsd.Stage3AxisRectangleL2.Univariate
import Conjectures.Bsd.Stage3AxisRectangleL2.Axes

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.RectProof

open CategoryTheory Filter
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space
open Conjectures.Bsd.MegaC14C15.Mix Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.C05Coupling.Kernel

variable {E : Curve} {a : ℕ}

def divisor (i : Fin a) (P : E.Point KB) (r : ℕ) : (Ec.world E).Fn :=
  ((pointAxis E i).comap (E.zAt P.toProj)) ^ r

theorem divisor_mem (i : Fin a) (P : E.Point KB) (r : ℕ) :
    divisor i P r ∈ (wallL i P r).sects :=
  Line.pow_mem (Line.comap_mem _ _ (E.zAt_mem _)) _

theorem cutAll (P : Fin a → E.Point KB) (r : Fin a → ℕ) :
    Cuts (fun i => divisor i (P i) (r i)) Finset.univ := by
  intro i _ t _ hi _ _
  refine CanCut.direction (dir_additive E KB .E color (z i))
    (moved_axis (E := E) (A := KB) (a := .E) (P := (P i).toProj) (r := r i) (colorZ i) (Associated.refl _)) ?_
  intro j hj
  have hji : z j ≠ z i := fun h => hi (distinct h ▸ hj)
  exact held_axis (E := E) (A := KB) (a := .E) (b := .E) (c := color) (P := (P j).toProj) (r := r j)
    hji (Associated.refl _)

theorem thick_on (P : Fin a → E.Point KB) (n : Fin a → ℕ) (hn : ∀ i, n i ≤ 2) (D : ℕ)
    {R : LR KB} (w : Ec.world E R)
    (h : ∀ i ∈ Finset.univ, divisor i (P i) (n i * (2 * D ^ 2)) w = 0) :
    Thick z P D w := by
  intro i
  have hi := h i (Finset.mem_univ _)
  rw [divisor, Fn.pow_apply, Hom.comap_apply, Curve.zAt_apply] at hi
  have he := Nat.mul_le_mul_right (2 * D ^ 2) (hn i)
  exact pow_eq_zero_of_le (show n i * (2 * D ^ 2) ≤ 4 * D ^ 2 by omega) hi

theorem coord_sum {G : Type*} [AddCommMonoid G] (f : Coord → G) :
    ∑ c : Coord, f c = f .X + f .Y := by
  change (∑ c ∈ ({Coord.X,Coord.Y} : Finset Coord), f c) = _
  rw [Finset.sum_pair (show Coord.X ≠ Coord.Y by decide)]

variable {gs : GaugeSpec E} {x : Coord → Option KB} {P : E.Point KB}

def rem (b : Factor gs x P) (D : ℕ) (i : Fin a) (c : Coord) : (Ec.world E).Fn :=
  ((pointAxis E i).comap (b.q c)) ^ (2 * D ^ 2)

theorem rem_mem (b : Factor gs x P) (D : ℕ) (i : Fin a) (c : Coord) :
    rem b D i c ∈ (testL E D i c - wallL i P (b.n * (2 * D ^ 2))).sects := by
  have h := Line.pow_mem (Line.comap_mem _ (pointAxis E i) (b.mem c)) (2 * D ^ 2)
  rw [residualLine, Line.pull_sub, Line.pull_nsmul, Line.pull_nsmul, smul_sub,
    smul_smul (2 * D ^ 2) b.n, mul_comm (2 * D ^ 2) b.n] at h
  rw [test_eq]
  exact h

theorem sh_eq (b : Factor gs x P) {D : ℕ} (hd : k 2 D = 2 * D ^ 2)
    (i : Fin a) (c : Coord) :
    c.ell E gs (z i) (x c) 2 D =
      divisor i P (b.n * (2 * D ^ 2)) * rem b D i c := by
  change ((pointAxis E i).comap (c.un E gs (x c))) ^ k 2 D = _
  rw [hd, b.eq c, map_mul, map_pow, mul_pow, ← pow_mul] <;> rfl

theorem residual_eq (m : Fin a → ℕ) (D : ℕ) (i : Fin a) (c : Coord) (s : Line (Ec.world E)) :
    E.width kbI color (mt m D) - s - (testL E D i c - s) =
      Ec.dLine E D (diagonal z m - dec z (i, c)) := by
  rw [sub_sub_sub_cancel_right]
  change _ = E.width kbI color (D ^ 2 • (diagonal z m - dec z (i, c)))
  rw [smul_sub]
  change _ = E.width kbI color (mt m D - wtest D i c)
  rw [E.width_sub kbI (wtest_std D i c)] <;> rfl

variable [CubeLaw] [Curve.RR] [DivLES]

set_option maxHeartbeats 2500000 in
theorem back (b : Factor gs x P) {D : ℕ} (hd : 0 < D) (hk : k 2 D = 2 * D ^ 2)
    (m : Fin a → ℕ) (hm : ∀ i, 10 < m i) (i : Fin a) {f : (Ec.world E).Fn}
    (hf : f ∈ (E.width kbI color (mt m D) - wallL i P (b.n * (2 * D ^ 2))).sects) :
    ∃ g : Coord → (Ec.world E).Fn,
      (∀ c, g c ∈ (Ec.dLine E D (diagonal z m - dec z (i,c))).sects) ∧
      divisor i P (b.n * (2 * D ^ 2)) * f =
        ∑ c : Coord, c.ell E gs (z i) (x c) 2 D * g c := by
  have hw := support_wall i P (b.n * (2 * D ^ 2))
  have hbp : Bpf (rem b D i .X) (rem b D i .Y) :=
    (b.bpf.comap (pointAxis E i)).pow _ _
  obtain ⟨u, hu, v, hv, h⟩ :=
    ((support_mt E m D).sub hw).bpf
      ((support_test E D i .X).sub hw) ((support_test E D i .Y).sub hw)
      (pos_pair m hd hm i b.n) (rem_mem b D i .X) (rem_mem b D i .Y) hbp hf
  rw [residual_eq] at hu hv
  let g : Coord → (Ec.world E).Fn := fun c => match c with | .X => u | .Y => v
  refine ⟨g, fun c => ?_, ?_⟩
  · cases c
    · exact hu
    · exact hv
  · rw [coord_sum, sh_eq b hk i .X, sh_eq b hk i .Y, h, mul_add,
        ← mul_assoc _ (rem b D i .X) u, ← mul_assoc _ (rem b D i .Y) v] <;> rfl

variable [Unary] [JetDivision]

set_option maxHeartbeats 3500000 in
theorem rect (T : Tower) (gs : GaugeSpec T.E) : RectangleAt (T := T) a gs := by
  classical
  intro m x P hm site
  let b := fun i => (factor gs (x i) (P i) (site i)).some
  let n := fun i => (b i).n
  have hn : ∀ i, n i ≤ 2 := fun i => (b i).le
  refine ⟨2, by decide, fun D hD hdiv => ?_⟩
  have hk : k 2 D = 2 * D ^ 2 := by
    obtain ⟨d, rfl⟩ := hdiv
    unfold k Conjectures.Bsd.RadcomC14C15A.usize
    rw [show ((2 : ℚ) : ℝ) * ((↑(2*d : ℕ)) : ℝ)^2 / 8 = (↑(d^2 : ℕ) : ℝ) by
      push_cast
      ring, Nat.floor_natCast]
    ring
  intro f hf vanish
  let r := fun i => n i * (2 * D ^ 2)
  have su : ∀ i ∈ Finset.univ,
      Conjectures.Bsd.C05Coupling.Kernel.Supported (E := T.E) (c := color) kbI (axesSet a) (wallL i (P i) (r i)) (wt D i (n i)) :=
    fun i _ => support_wall _ _ _
  have hu : ∀ i ∈ Finset.univ, divisor i (P i) (r i) ∈ (wallL i (P i) (r i)).sects :=
    fun i _ => divisor_mem _ _ _
  obtain ⟨u, hu', eq⟩ :=
    (support_mt T.E m D).cuts su (pos_cut m n hD hm hn)
      (fun i _ => nsmul_nonneg (slot_nonneg i) (r i)) (cutAll P r) hu hf
      (fun ⦃R⦄ w h => vanish (R := R) w (thick_on P n hn D w h))
  choose g hg he using fun i => back (b i) hD hk m hm i (hu' i (Finset.mem_univ _))
  refine ⟨fun p => g p.1 p.2, fun p => hg p.1 p.2, ?_⟩
  rw [eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => he i

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.RectProof
end
