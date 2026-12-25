import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Finset

namespace VeluStrip

section Definitions

variable {K : Type*} [Field K]

/-- Short Weierstrass curve `y^2 = x^3 + A * x + B` over `K`. -/
def shortCurve (A B : K) : WeierstrassCurve K where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := A
  a₆ := B

/-- Discriminant `-16 * (4 * A^3 + 27 * B^2)` of the short Weierstrass curve. -/
def shortDisc (A B : K) : K := -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- Affine equation `y^2 = x^3 + A * x + B` of the short Weierstrass curve. -/
def shortEq (A B x y : K) : Prop := y ^ 2 = x ^ 3 + A * x + B

lemma shortCurve_Δ (A B : K) : (shortCurve A B).Δ = shortDisc A B := by
  simp only [shortCurve, shortDisc, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

lemma shortCurve_equation_iff (A B x y : K) :
    (shortCurve A B).toAffine.Equation x y ↔ shortEq A B x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [shortCurve, shortEq]
  constructor <;> intro h <;> linear_combination h

lemma shortCurve_negY (A B x y : K) : (shortCurve A B).toAffine.negY x y = -y := by
  simp only [WeierstrassCurve.Affine.negY, shortCurve]; ring

lemma shortCurve_nonsingular_of_y_ne [CharZero K] {A B x y : K}
    (heq : shortEq A B x y) (hy : y ≠ 0) :
    (shortCurve A B).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', shortCurve_equation_iff]
  exact ⟨heq, Or.inr (by simp only [shortCurve, zero_mul, add_zero]; exact mul_ne_zero two_ne_zero hy)⟩

lemma shortCurve_nonsingular_of_disc_ne {A B x y : K}
    (hΔ : shortDisc A B ≠ 0) (heq : shortEq A B x y) :
    (shortCurve A B).toAffine.Nonsingular x y :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (by rwa [shortCurve_Δ])).mp ((shortCurve_equation_iff A B x y).mpr heq)

def veluGx (A x : K) : K := 3 * x ^ 2 + A
def veluGy (y : K) : K := -2 * y
def veluV (A : K) (Q : K × K) : K := 2 * veluGx A Q.1
def veluU (Q : K × K) : K := (veluGy Q.2) ^ 2
def veluW (A : K) (Q : K × K) : K := veluU Q + Q.1 * veluV A Q
def veluA (A : K) (Fpos : Finset (K × K)) : K := A - 5 * Fpos.sum (veluV A)
def veluB (A B : K) (Fpos : Finset (K × K)) : K := B - 7 * Fpos.sum (veluW A)

def veluX (A : K) (Fpos : Finset (K × K)) (x : K) : K :=
  x + Fpos.sum (fun Q => veluV A Q / (x - Q.1) + veluU Q / (x - Q.1) ^ 2)

def veluRy (A : K) (Fpos : Finset (K × K)) (x : K) : K :=
  1 - Fpos.sum (fun Q => veluV A Q / (x - Q.1) ^ 2 + 2 * veluU Q / (x - Q.1) ^ 3)

def veluY (A : K) (Fpos : Finset (K × K)) (x y : K) : K := y * veluRy A Fpos x

lemma veluU_eq_four_sq (Q : K × K) : veluU Q = 4 * Q.2 ^ 2 := by
  simp only [veluU, veluGy]; ring

lemma veluU_eq_cubic {A B : K} {Q : K × K} (h : shortEq A B Q.1 Q.2) :
    veluU Q = 4 * (Q.1 ^ 3 + A * Q.1 + B) := by rw [veluU_eq_four_sq, h]

def ptX {W : WeierstrassCurve.Affine K} : W.Point → K
  | .zero => 0
  | .some x _ _ => x

def ptY {W : WeierstrassCurve.Affine K} : W.Point → K
  | .zero => 0
  | .some _ y _ => y

/-- Finite odd-order subgroup of `shortCurve A B` with one representative per `{Q, -Q}` pair. -/
structure VeluKernel (A B : K) [DecidableEq K] where
  grp : AddSubgroup (shortCurve A B).toAffine.Point
  pts : Finset (shortCurve A B).toAffine.Point
  mem_pts : ∀ P, P ∈ pts ↔ P ∈ grp
  pos : Finset (K × K)
  pos_ns : ∀ Q ∈ pos, (shortCurve A B).toAffine.Nonsingular Q.1 Q.2
  pos_y_ne : ∀ Q ∈ pos, Q.2 ≠ 0
  pos_x_inj : ∀ Q₁ ∈ pos, ∀ Q₂ ∈ pos, Q₁.1 = Q₂.1 → Q₁ = Q₂
  pos_mem_grp : ∀ Q (hQ : Q ∈ pos),
    WeierstrassCurve.Affine.Point.some Q.1 Q.2 (pos_ns Q hQ) ∈ grp
  grp_cover : ∀ P ∈ grp, P = 0 ∨
    ∃ Q ∈ pos, ∃ h : (shortCurve A B).toAffine.Nonsingular Q.1 Q.2,
      P = WeierstrassCurve.Affine.Point.some Q.1 Q.2 h ∨
      P = -WeierstrassCurve.Affine.Point.some Q.1 Q.2 h

lemma VeluKernel.pos_on [DecidableEq K] {A B : K} (G : VeluKernel A B) {Q : K × K} (hQ : Q ∈ G.pos) :
    shortEq A B Q.1 Q.2 :=
  (shortCurve_equation_iff A B Q.1 Q.2).mp (G.pos_ns Q hQ).left

lemma y_ne_zero_of_no_two_torsion [DecidableEq K] {A B x y : K}
    {h : (shortCurve A B).toAffine.Nonsingular x y}
    {grp : AddSubgroup (shortCurve A B).toAffine.Point}
    (hmem : WeierstrassCurve.Affine.Point.some x y h ∈ grp)
    (hnt : ∀ P ∈ grp, P + P = 0 → P = 0) : y ≠ 0 := by
  intro hy
  exact WeierstrassCurve.Affine.Point.some_ne_zero _
    (hnt _ hmem (WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      (by rw [shortCurve_negY, hy, neg_zero])))

/-- Build a `VeluKernel` from any finite subgroup without `2`-torsion. -/
noncomputable def VeluKernel.ofNoTwoTorsion [DecidableEq K] {A B : K}
    (grp : AddSubgroup (shortCurve A B).toAffine.Point)
    (pts : Finset (shortCurve A B).toAffine.Point)
    (hpts : ∀ P, P ∈ pts ↔ P ∈ grp)
    (hnt : ∀ P ∈ grp, P + P = 0 → P = 0) : VeluKernel A B := by
  classical
  let xs : Finset K := (pts.erase 0).image ptX
  let hasY : ∀ x ∈ xs, ∃ y : K, ∃ h : (shortCurve A B).toAffine.Nonsingular x y,
      WeierstrassCurve.Affine.Point.some x y h ∈ grp := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
    cases P with
    | zero => exact False.elim ((Finset.mem_erase.mp hP).1 rfl)
    | some _ y' h' => exact ⟨y', h', (hpts _).mp (Finset.mem_erase.mp hP).2⟩
  let pos : Finset (K × K) := xs.attach.image (fun ⟨x, hx⟩ => (x, (hasY x hx).choose))
  exact
    { grp := grp, pts := pts, mem_pts := hpts, pos := pos
      pos_ns := fun Q hQ => by
        rcases Finset.mem_image.mp hQ with ⟨⟨x, hx⟩, _, rfl⟩; exact (hasY x hx).choose_spec.choose
      pos_y_ne := fun Q hQ => by
        rcases Finset.mem_image.mp hQ with ⟨⟨x, hx⟩, _, rfl⟩
        exact y_ne_zero_of_no_two_torsion (hasY x hx).choose_spec.choose_spec hnt
      pos_x_inj := fun Q₁ hQ₁ Q₂ hQ₂ hx => by
        rcases Finset.mem_image.mp hQ₁ with ⟨⟨_, _⟩, _, rfl⟩
        rcases Finset.mem_image.mp hQ₂ with ⟨⟨_, _⟩, _, rfl⟩
        dsimp only at hx; subst hx; rfl
      pos_mem_grp := fun Q hQ => by
        rcases Finset.mem_image.mp hQ with ⟨⟨x, hx⟩, _, rfl⟩
        exact (hasY x hx).choose_spec.choose_spec
      grp_cover := fun P hP => by
        by_cases h0 : P = 0
        · exact Or.inl h0
        · right; cases P with
          | zero => exact False.elim (h0 rfl)
          | some x y h =>
            have hx : x ∈ xs := Finset.mem_image.mpr
              ⟨_, Finset.mem_erase.mpr ⟨h0, (hpts _).mpr hP⟩, rfl⟩
            exact ⟨(x, (hasY x hx).choose),
              Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩,
              (hasY x hx).choose_spec.choose,
              WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep rfl⟩ }

/-- Build a `VeluKernel` from a torsion point `P` with `Odd p` and `p • P = 0`. -/
noncomputable def VeluKernel.ofCyclic [DecidableEq K] {A B : K}
    (P : (shortCurve A B).toAffine.Point) (p : ℕ) (hp : Odd p) (hpP : p • P = 0) :
    VeluKernel A B :=
  VeluKernel.ofNoTwoTorsion (AddSubgroup.zmultiples P)
    ((Finset.range p).image (fun k : ℕ => k • P))
    (fun Q => ⟨fun hQ => by
        rcases Finset.mem_image.mp hQ with ⟨k, _, rfl⟩
        exact ⟨(k : ℤ), by simp [natCast_zsmul]⟩,
      fun ⟨m, hm⟩ => by
        subst hm; have hppos : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
        have hdiv : (p : ℤ) * (m / (p : ℤ)) + m % (p : ℤ) = m := Int.mul_ediv_add_emod m p
        have hnn : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (by omega)
        have hlt : (m % (p : ℤ)).toNat < p := by
          have := Int.emod_lt_of_pos m (show (0 : ℤ) < p by omega); omega
        refine Finset.mem_image.mpr ⟨(m % (p : ℤ)).toNat, Finset.mem_range.mpr hlt, ?_⟩
        dsimp only
        calc (m % (p : ℤ)).toNat • P
            = (m % (p : ℤ)) • P := by rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
          _ = (m % (p : ℤ)) • P + (m / (p : ℤ)) • (p • P) := by rw [hpP, smul_zero, add_zero]
          _ = ((p : ℤ) * (m / (p : ℤ)) + m % (p : ℤ)) • P := by
              rw [← natCast_zsmul, ← mul_zsmul, add_comm, add_zsmul, mul_comm]
          _ = m • P := by rw [hdiv]⟩)
    (fun _ ⟨m, hm⟩ h2 => by
      subst hm; dsimp only at h2 ⊢; rcases hp with ⟨k, rfl⟩
      have h2m : (2 : ℕ) • (m • P) = 0 := by rw [two_nsmul]; exact h2
      have hpm : (2 * k + 1) • (m • P) = 0 := by
        rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hpP, smul_zero]
      have hrec : m • P = (2 * k + 1) • (m • P) - k • ((2 : ℕ) • (m • P)) := by
        rw [← mul_nsmul, add_nsmul, one_nsmul, add_sub_cancel_left]
      rw [hrec, hpm, h2m, smul_zero, sub_self])

private lemma velu_kernel_sum_erase [DecidableEq K] [CharZero K] {A B : K} (G : VeluKernel A B)
    (f : (shortCurve A B).toAffine.Point → K) :
    (G.pts.erase 0).sum f = G.pos.attach.sum (fun Q =>
      f (WeierstrassCurve.Affine.Point.some Q.1.1 Q.1.2 (G.pos_ns Q.1 Q.2)) +
      f (-WeierstrassCurve.Affine.Point.some Q.1.1 Q.1.2 (G.pos_ns Q.1 Q.2))) := by
  let fPos : G.pos → (shortCurve A B).toAffine.Point :=
    fun Q => WeierstrassCurve.Affine.Point.some Q.1.1 Q.1.2 (G.pos_ns Q.1 Q.2)
  have hdisj : Disjoint (G.pos.attach.image fPos) (G.pos.attach.image (fun Q => -fPos Q)) := by
    rw [Finset.disjoint_left]; intro R h1 h2
    rcases Finset.mem_image.mp h1 with ⟨Q₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨Q₂, _, heq⟩
    simp only [fPos, WeierstrassCurve.Affine.Point.neg_some, shortCurve_negY,
      WeierstrassCurve.Affine.Point.some.injEq] at heq
    have hQeq := G.pos_x_inj Q₁.1 Q₁.2 Q₂.1 Q₂.2 heq.1.symm
    have hy : Q₁.1.2 = -Q₁.1.2 := by rw [← hQeq] at heq; exact heq.2.symm
    exact G.pos_y_ne Q₁.1 Q₁.2 ((mul_eq_zero.mp (show (2 : K) * Q₁.1.2 = 0 by
      linear_combination hy)).resolve_left two_ne_zero)
  have hdecomp : G.pts.erase 0 =
      G.pos.attach.image fPos ∪ G.pos.attach.image (fun Q => -fPos Q) := by
    ext R; constructor
    · intro hR
      rcases G.grp_cover R ((G.mem_pts R).mp (Finset.mem_erase.mp hR).2) with
        rfl | ⟨Q, hQ, _, rfl | rfl⟩
      · exact False.elim ((Finset.mem_erase.mp hR).1 rfl)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨Q, hQ⟩, Finset.mem_attach _ _, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨Q, hQ⟩, Finset.mem_attach _ _, rfl⟩)
    · intro hR
      refine Finset.mem_erase.mpr ⟨?_, (G.mem_pts R).mpr ?_⟩
      · intro h0; subst h0
        rcases Finset.mem_union.mp hR with h | h <;>
        · rcases Finset.mem_image.mp h with ⟨Q, _, hQ⟩
          simp only [fPos, WeierstrassCurve.Affine.Point.neg_some] at hQ
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hQ
      · rcases Finset.mem_union.mp hR with h | h
        · rcases Finset.mem_image.mp h with ⟨Q, _, rfl⟩; exact G.pos_mem_grp Q.1 Q.2
        · rcases Finset.mem_image.mp h with ⟨Q, _, rfl⟩; exact G.grp.neg_mem (G.pos_mem_grp Q.1 Q.2)
  have hinj1 : Function.Injective fPos := fun Q₁ Q₂ h => by
    simp only [fPos, WeierstrassCurve.Affine.Point.some.injEq] at h
    exact Subtype.ext (G.pos_x_inj Q₁.1 Q₁.2 Q₂.1 Q₂.2 h.1)
  have hinj2 : Function.Injective (fun Q => -fPos Q) := fun Q₁ Q₂ h => by
    simp only [fPos, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq] at h
    exact Subtype.ext (G.pos_x_inj Q₁.1 Q₁.2 Q₂.1 Q₂.2 h.1)
  rw [hdecomp, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ => hinj1.eq_iff.mp),
    Finset.sum_image (fun _ _ _ _ => hinj2.eq_iff.mp), ← Finset.sum_add_distrib]

/-- Exact cardinality relation `pts.card = 2 * pos.card + 1`. -/
lemma VeluKernel.pts_card_eq [DecidableEq K] [CharZero K] {A B : K} (G : VeluKernel A B) :
    G.pts.card = 2 * G.pos.card + 1 := by
  have h1 := velu_kernel_sum_erase G (fun _ => (1 : K))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_attach] at h1
  have h2 : ((G.pts.erase 0).card : K) = ((2 * G.pos.card : ℕ) : K) := by
    push_cast; linear_combination h1
  have h3 : (G.pts.erase 0).card = 2 * G.pos.card := Nat.cast_injective h2
  have h0 : (0 : (shortCurve A B).toAffine.Point) ∈ G.pts := (G.mem_pts 0).mpr G.grp.zero_mem
  have := Finset.card_erase_add_one h0
  omega

/-- Kernel `x`-coordinate count bound: `(pos.image Prod.fst).card ≤ pts.card - 1`. -/
theorem velu_kernel_card_le [DecidableEq K] [CharZero K] {A B : K} (G : VeluKernel A B) :
    (G.pos.image Prod.fst).card ≤ G.pts.card - 1 := by
  have := G.pts_card_eq; have := Finset.card_image_le (s := G.pos) (f := Prod.fst); omega

end Definitions

section Invariance

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

omit [CharZero K] in
private lemma velu_addX_add_sub {A B x y xQ yQ : K}
    (hP : shortEq A B x y) (hQ : shortEq A B xQ yQ) (hx : x ≠ xQ) :
    let W := (shortCurve A B).toAffine
    W.addX x xQ (W.slope x xQ y yQ) + W.addX x xQ (W.slope x xQ y (-yQ)) - 2 * xQ =
      veluV A (xQ, yQ) / (x - xQ) + veluU (xQ, yQ) / (x - xQ) ^ 2 := by
  dsimp only; have hne := sub_ne_zero.mpr hx
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx,
    shortCurve, veluV, veluGx, veluU, veluGy]
  field_simp [hne]; unfold shortEq at hP hQ
  linear_combination 2 * hP - 2 * hQ

omit [CharZero K] in
private lemma velu_addY_add_sub {A B x y xQ yQ : K}
    (hP : shortEq A B x y) (hQ : shortEq A B xQ yQ) (hx : x ≠ xQ) :
    let W := (shortCurve A B).toAffine
    W.addY x xQ y (W.slope x xQ y yQ) + W.addY x xQ y (W.slope x xQ y (-yQ)) =
      y * (-(veluV A (xQ, yQ) / (x - xQ) ^ 2 + 2 * veluU (xQ, yQ) / (x - xQ) ^ 3)) := by
  dsimp only; have hne := sub_ne_zero.mpr hx
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope_of_X_ne hx, shortCurve, veluV, veluGx, veluU, veluGy]
  field_simp [hne]; unfold shortEq at hP hQ
  linear_combination -2 * y * hP + 2 * y * hQ

private lemma velu_sum_ptX_add {A B x y : K} (G : VeluKernel A B)
    (hP : (shortCurve A B).toAffine.Nonsingular x y) (hx : ∀ Q ∈ G.pos, x ≠ Q.1) :
    veluX A G.pos x =
      G.pts.sum (fun R => ptX (WeierstrassCurve.Affine.Point.some x y hP + R)) -
      (G.pts.erase 0).sum ptX := by
  have h0 : (0 : (shortCurve A B).toAffine.Point) ∈ G.pts := (G.mem_pts 0).mpr G.grp.zero_mem
  rw [← Finset.add_sum_erase _ _ h0, add_zero, velu_kernel_sum_erase G, velu_kernel_sum_erase G]
  have h2 : G.pos.attach.sum (fun Q =>
        ptX (WeierstrassCurve.Affine.Point.some Q.1.1 Q.1.2 (G.pos_ns Q.1 Q.2)) +
        ptX (-WeierstrassCurve.Affine.Point.some Q.1.1 Q.1.2 (G.pos_ns Q.1 Q.2))) =
      G.pos.attach.sum (fun Q => 2 * Q.1.1) :=
    Finset.sum_congr rfl fun Q _ => by
      simp only [WeierstrassCurve.Affine.Point.neg_some, ptX]; ring
  rw [h2, add_sub_assoc, ← Finset.sum_sub_distrib, veluX, ← Finset.sum_attach G.pos]
  congr 1; refine Finset.sum_congr rfl fun Q _ => ?_
  have hne := hx Q.1 Q.2
  simp only [WeierstrassCurve.Affine.Point.neg_some, shortCurve_negY,
    WeierstrassCurve.Affine.Point.add_of_X_ne hne, ptX]
  exact (velu_addX_add_sub ((shortCurve_equation_iff _ _ _ _).mp hP.left) (G.pos_on Q.2) hne).symm

private lemma velu_sum_ptY_add {A B x y : K} (G : VeluKernel A B)
    (hP : (shortCurve A B).toAffine.Nonsingular x y) (hx : ∀ Q ∈ G.pos, x ≠ Q.1) :
    veluY A G.pos x y =
      G.pts.sum (fun R => ptY (WeierstrassCurve.Affine.Point.some x y hP + R)) := by
  have h0 : (0 : (shortCurve A B).toAffine.Point) ∈ G.pts := (G.mem_pts 0).mpr G.grp.zero_mem
  rw [← Finset.add_sum_erase _ _ h0, add_zero, velu_kernel_sum_erase G,
    veluY, veluRy, mul_sub, mul_one, ← Finset.sum_attach G.pos, Finset.mul_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun Q _ => ?_
  have hne := hx Q.1 Q.2
  simp only [WeierstrassCurve.Affine.Point.neg_some, shortCurve_negY,
    WeierstrassCurve.Affine.Point.add_of_X_ne hne, ptY]
  rw [velu_addY_add_sub ((shortCurve_equation_iff _ _ _ _).mp hP.left) (G.pos_on Q.2) hne]; ring

omit [CharZero K] in
private lemma velu_sum_reindex {A B : K} (G : VeluKernel A B)
    (S : (shortCurve A B).toAffine.Point) (hS : S ∈ G.grp)
    (f : (shortCurve A B).toAffine.Point → K) :
    G.pts.sum (fun R => f (S + R)) = G.pts.sum f :=
  Finset.sum_bij (fun R _ => S + R)
    (fun R hR => (G.mem_pts _).mpr (G.grp.add_mem hS ((G.mem_pts R).mp hR)))
    (fun _ _ _ _ h => add_left_cancel h)
    (fun R hR => ⟨-S + R, (G.mem_pts _).mpr (G.grp.add_mem (G.grp.neg_mem hS)
      ((G.mem_pts R).mp hR)), by abel⟩)
    (fun _ _ => rfl)

theorem veluX_add_mem {A B x y x' y' : K} (G : VeluKernel A B)
    {hP : (shortCurve A B).toAffine.Nonsingular x y}
    {hP' : (shortCurve A B).toAffine.Nonsingular x' y'}
    {S : (shortCurve A B).toAffine.Point} (hS : S ∈ G.grp)
    (heq : WeierstrassCurve.Affine.Point.some x y hP + S =
      WeierstrassCurve.Affine.Point.some x' y' hP')
    (hx : ∀ Q ∈ G.pos, x ≠ Q.1) (hx' : ∀ Q ∈ G.pos, x' ≠ Q.1) :
    veluX A G.pos x' = veluX A G.pos x := by
  rw [velu_sum_ptX_add G hP' hx', velu_sum_ptX_add G hP hx]; congr 1; rw [← heq]
  simpa only [add_assoc] using
    velu_sum_reindex G S hS (fun R => ptX (WeierstrassCurve.Affine.Point.some x y hP + R))

theorem veluY_add_mem {A B x y x' y' : K} (G : VeluKernel A B)
    {hP : (shortCurve A B).toAffine.Nonsingular x y}
    {hP' : (shortCurve A B).toAffine.Nonsingular x' y'}
    {S : (shortCurve A B).toAffine.Point} (hS : S ∈ G.grp)
    (heq : WeierstrassCurve.Affine.Point.some x y hP + S =
      WeierstrassCurve.Affine.Point.some x' y' hP')
    (hx : ∀ Q ∈ G.pos, x ≠ Q.1) (hx' : ∀ Q ∈ G.pos, x' ≠ Q.1) :
    veluY A G.pos x' y' = veluY A G.pos x y := by
  rw [velu_sum_ptY_add G hP' hx', velu_sum_ptY_add G hP hx, ← heq]
  simpa only [add_assoc] using
    velu_sum_reindex G S hS (fun R => ptY (WeierstrassCurve.Affine.Point.some x y hP + R))

end Invariance

end VeluStrip
