import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureP03TowerExistence
import Conjectures.Bsd.ClosureC05CouplingInputTheory.Shift

/-!
Adapted from OpenAI math (Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2):
OAI/NumberTheory/BSD/RADCOM/C05/Coupling/Sites.lean and
OAI/NumberTheory/BSD/RADCOM/EC/Jet/LitAssociated.lean.
Even rational-times-D^2 exponents, torsion sites, direct literal wall sections,
and SeedC03/SeedEcTower vocabulary bridges.
-/

noncomputable section

namespace Conjectures.Bsd.C05Coupling

open Filter CategoryTheory
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.TowerUnified

/-! ## Even rational-times-D^2 exponents -/

def wallExp (r : ℚ) (D : ℕ) : ℕ :=
  if r ≤ 0 then 0 else 2 * ((r * (D : ℚ) ^ 2) / 2).num.toNat

@[simp] theorem wallExp_zero (D : ℕ) : wallExp 0 D = 0 := by
  simp [wallExp]

theorem even_wallExp (r : ℚ) (D : ℕ) : Even (wallExp r D) := by
  unfold wallExp
  split
  · exact Even.zero
  · exact even_two_mul _

theorem eventually_wallExp {r : ℚ} (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, (wallExp r D : ℚ) = r * (D : ℚ) ^ 2 := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · exact .of_forall fun D => by simp
  refine ⟨2 * r.den, Nat.mul_pos (by decide) r.pos, fun D _ hdvd => ?_⟩
  obtain ⟨m, rfl⟩ := hdvd
  have hz : (r * ((2 * r.den * m : ℕ) : ℚ) ^ 2) / 2 =
      ((r.num * (2 * (r.den : ℤ) * (m : ℤ) ^ 2) : ℤ) : ℚ) := by
    have hmul : r * (r.den : ℚ) = (r.num : ℚ) := r.mul_den_eq_num
    push_cast
    calc r * (2 * (r.den : ℚ) * (m : ℚ)) ^ 2 / 2
        = (r * (r.den : ℚ)) * (2 * (r.den : ℚ) * (m : ℚ) ^ 2) := by ring
      _ = (r.num : ℚ) * (2 * (r.den : ℚ) * (m : ℚ) ^ 2) := by rw [hmul]
      _ = _ := by push_cast; ring
  have hnn : 0 ≤ r.num * (2 * (r.den : ℤ) * (m : ℤ) ^ 2) :=
    mul_nonneg (Rat.num_nonneg.mpr hr) (by positivity)
  change (wallExp r (2 * r.den * m) : ℚ) = r * ((2 * r.den * m : ℕ) : ℚ) ^ 2
  unfold wallExp
  rw [ite_eq_right (not_le.mpr hpos), hz, Rat.num_intCast]
  push_cast
  have hc : (((r.num * (2 * (r.den : ℤ) * (m : ℤ) ^ 2)).toNat : ℕ) : ℚ) =
      ((r.num * (2 * (r.den : ℤ) * (m : ℤ) ^ 2) : ℤ) : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hc]
  rw [← hz]; push_cast; ring

theorem eventually_wallExp_real {r : ℚ} (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, (wallExp r D : ℝ) = (r : ℝ) * (D : ℝ) ^ 2 :=
  (eventually_wallExp hr).mono fun _ h => by exact_mod_cast h

theorem eventually_wallExp_add {r s : ℚ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∀ᶠ D in divFilter, wallExp (r + s) D = wallExp r D + wallExp s D := by
  filter_upwards [eventually_wallExp hr, eventually_wallExp hs,
    eventually_wallExp (add_nonneg hr hs)] with D h1 h2 h3
  rw [add_mul, ← h1, ← h2] at h3
  exact_mod_cast h3

theorem eventually_wallExp_mul {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    ∀ᶠ D in divFilter, wallExp (r * n) D = wallExp r D * n := by
  filter_upwards [eventually_wallExp hr,
    eventually_wallExp (mul_nonneg hr (Nat.cast_nonneg n))] with D h1 h2
  rw [mul_right_comm, ← h1] at h2
  exact_mod_cast h2

theorem eventually_dvd_wallExp {r : ℚ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ D in divFilter, n ∣ wallExp r D := by
  filter_upwards [eventually_wallExp_mul (div_nonneg hr (Nat.cast_nonneg n)) n] with D h
  rw [div_mul_cancel₀ _ (by positivity)] at h
  rw [h]
  exact dvd_mul_left ..

theorem eventually_wallExp_smul {G : Type*} [AddCommMonoid G] [Module ℚ G]
    {r : ℚ} (hr : 0 ≤ r) (x : G) :
    ∀ᶠ D in divFilter, wallExp r D • x = D ^ 2 • r • x := by
  filter_upwards [eventually_wallExp hr] with D h
  rw [← Nat.cast_smul_eq_nsmul ℚ, h, mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-! ## Torsion sites and direct literal wall sections -/

theorem exists_addOrderOf_prime_pow [UnaryCover] (E : Curve) (F : Type)
    [Field F] [IsAlgClosed F] [E.Smooth F]
    {p : ℕ} (hp : p.Prime) (h : (p : F) ≠ 0) (n : ℕ) :
    ∃ x : E.Point F, addOrderOf x = p ^ n := by
  cases n with
  | zero => exact ⟨0, by simp⟩
  | succ n =>
    let S := {x : E.Point F // p • x = 0}
    have gt : 1 < Nat.card S := by
      unfold S
      rw [E.card_nsmul_fiber F h]
      exact one_lt_pow₀ hp.one_lt (by decide)
    have : Finite S := Nat.finite_of_card_ne_zero (by omega)
    let := Fintype.ofFinite S
    have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp
      (by simpa only [Nat.card_eq_fintype_card] using gt)
    obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (⟨0, smul_zero _⟩ : S)
    obtain ⟨y, hy⟩ := E.nsmul_surjective_algClosed F (pow_ne_zero n hp.ne_zero) x
    beta_reduce at hy
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨y, addOrderOf_eq_prime_pow ?_ ?_⟩
    · rw [hy]; exact fun e => hne (Subtype.ext e)
    · rw [pow_succ', mul_smul, hy, hx]

theorem exists_sites [UnaryCover] (E : Curve) (F : Type)
    [Field F] [IsAlgClosed F] [E.Smooth F] :
    ∃ f : ℤ → E.Point F, Function.Injective f ∧ f 0 = 0 ∧ (∀ j, f (-j) = -f j) ∧
      (∀ j, IsOfFinAddOrder (f j)) := by
  have h : ((2 : ℕ) : F) ≠ 0 := by simpa using (Conjectures.Bsd.SeedEC.Curve.Smooth.two (E := E) (R := F)).ne_zero
  choose g hg using fun n => exists_addOrderOf_prime_pow E F Nat.prime_two h (2 * n)
  let f : ℤ → E.Point F := fun j => if j < 0 then -g j.natAbs else g j.natAbs
  have order (j : ℤ) : addOrderOf (f j) = 2 ^ (2 * j.natAbs) := by
    unfold f; split <;> simp [hg]
  have zero : f 0 = 0 := by simpa using order 0
  have neg (j : ℤ) : f (-j) = -f j := by
    rcases lt_trichotomy j 0 with n | rfl | p
    · simp [f, n, not_lt.mpr (le_of_lt n)]
    · rw [neg_zero, zero, neg_zero]
    · simp [f, p, not_lt.mpr (le_of_lt p)]
  refine ⟨f, ?_, zero, neg, fun j => addOrderOf_pos_iff.mp (by rw [order]; positivity)⟩
  intro j k e
  have e' := congrArg addOrderOf e
  rw [order, order] at e'
  have := pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) |>.injective e'
  by_contra ne
  have kj : k = -j := by omega
  rw [kj, neg] at e
  have low : addOrderOf (f j) ≤ 2 := by
    apply Nat.le_of_dvd (by decide)
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  have high : (2 : ℕ) ^ 2 ≤ addOrderOf (f j) := by
    rw [order]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem bpf_zAt_field (E : Curve) {K : Type} [Field K] [E.Smooth K]
    {P Q : E.Proj K} (hne : P ≠ Q) : Bpf (E.zAt P) (E.zAt Q) := by
  rw [bpf_iff_no_common_zero (E.zAt_mem _) (E.zAt_mem _)]
  intro R x h h'
  rw [E.zAt_eq_zero] at h h'
  exact hne (Curve.Proj.map_injective (algebraMap K R).injective (h.symm.trans h'))

def wallSection (E : Curve) (P : E.Point KB) (n : ℕ) : (E.X KB).Fn :=
  Deck.thetaDeck E n (-(E.points KB P)) (E.sz KB ^ n)

def rowPull (E : Curve) (a : Color) (v : QRow ℕ) (n : ℕ) :
    ((a.curve E).X KB).Fn →ₗ[KB] (E.powX KB color).Fn :=
  (n • (a.curve E).theta KB).cpull (E.row kbI a color v) (E.width kbI color (n • v.sq)) 0

def rawWall (E : Curve) (a : Color) (v : QRow ℕ) (P : (a.curve E).Point KB)
    (r : ℚ) (D : ℕ) : (E.powX KB color).Fn :=
  rowPull E a v (wallExp r D) (wallSection (a.curve E) P (wallExp r D))

lemma kill_neg (E : Curve) (P : E.Point KB) : addOrderOf P • -(E.points KB P) = 0 := by
  rw [smul_neg, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero, neg_zero]

lemma rawWall_assoc (E : Curve) (a : Color) (v : QRow ℕ) (P : (a.curve E).Point KB)
    (r : ℚ) (D : ℕ) :
    Associated (rawWall E a v P r D)
      ((E.row kbI a color v).comap ((a.curve E).zAt P.toProj) ^ wallExp r D) := by
  rw [rawWall, rowPull, Line.cpull_def, ← map_pow]
  have hz : (a.curve E).zAt P.toProj =
      (Space.translate (-((a.curve E).points KB P))).comap ((a.curve E).sz KB) := rfl
  rw [hz, ← map_pow]
  refine Associated.trans (associated_unit_mul_left _ _ (Line.canon_isUnit ..)) (Associated.map _ ?_)
  rw [wallSection, Deck.thetaDeck_def]
  exact associated_unit_mul_left _ _ (Deck.shiftFactor_isUnit ..)

lemma rawWall_zero (E : Curve) (a : Color) (v : QRow ℕ) (P : (a.curve E).Point KB) (D : ℕ) :
    rawWall E a v P 0 D = 1 := by
  simp [rawWall, rowPull, wallSection, Deck.thetaDeck_def, Deck.shiftFactor, Line.cpull_def]

lemma rawWall_mem [CubeLaw] (E : Curve) {a : Color} {v : QRow ℕ}
    {P : (a.curve E).Point KB} {r : ℚ}
    (hv : v.Integral True (fun _ => a) color) (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, rawWall E a v P r D ∈ (E.width kbI color (D ^ 2 • (r • v.sq))).sects := by
  have hn := hP.addOrderOf_pos
  filter_upwards [eventually_wallExp_smul hr v.sq,
    eventually_dvd_wallExp hr (pow_pos hn 2)] with D he hk
  rw [← he]
  exact (E.ready_row kbI hv (even_wallExp r D)).cpull_mem
    (Deck.thetaDeck_mem (a.curve E) hn (kill_neg _ P) hk (Line.pow_mem ((a.curve E).sz_mem KB) _))

lemma rawWall_add [CubeLaw] (E : Curve) {a : Color} {v : QRow ℕ}
    {P : (a.curve E).Point KB} {r s : ℚ}
    (hv : v.Integral True (fun _ => a) color) (hP : IsOfFinAddOrder P)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∀ᶠ D in divFilter,
      rawWall E a v P (r + s) D = rawWall E a v P r D * rawWall E a v P s D := by
  have hn := hP.addOrderOf_pos
  have hn' := pow_pos hn 2
  filter_upwards [eventually_wallExp_add hr hs,
    eventually_dvd_wallExp hr hn', eventually_dvd_wallExp hs hn'] with D he hk hl
  unfold rawWall rowPull wallSection
  rw [he, pow_add, Deck.thetaDeck_mul (a.curve E) hn (kill_neg _ P) hk hl, add_smul, add_smul]
  have hrw : (wallExp s D • v.sq).Standard True color := by
    obtain ⟨m, hm⟩ := even_wallExp s D
    rw [hm, ← mul_two, mul_smul]
    exact hv.sq.doubled.standard.nsmul _
  rw [E.width_add kbI hrw]
  exact (E.ready_row kbI hv (even_wallExp r D)).cpull_mul
    (E.ready_row kbI hv (even_wallExp s D)) _ _

lemma eventually_bpf_rawWall (E : Curve) {a : Color} {v : QRow ℕ}
    {P Q : (a.curve E).Point KB} {r s : ℚ} (hne : P ≠ Q) (D : ℕ) :
    Bpf (rawWall E a v P r D) (rawWall E a v Q s D) := by
  have hb : Bpf ((E.row kbI a color v).comap ((a.curve E).zAt P.toProj))
      ((E.row kbI a color v).comap ((a.curve E).zAt Q.toProj)) :=
    (bpf_zAt_field (a.curve E) (((a.curve E).project KB).injective.ne hne)).comap _
  exact (hb.pow _ _).of_dvd (rawWall_assoc E a v P r D).dvd (rawWall_assoc E a v Q s D).dvd

/-! ## Bridging SeedC03/SeedC04 walls and matrices to SeedEcTower -/

lemma det_equiv {ι : Type} [Finite ι] (A : SeedC03.HMat ι) :
    (HMatEquiv ι A).det = A.det := by
  change Real.sqrt (Real.sqrt |LinearMap.det (HMatEquiv ι A).mat.colMap|) =
    Real.sqrt (Real.sqrt |LinearMap.det (SeedC03.QMat.colMap A.mat)|)
  let e : SeedC03.QMat ι Unit ≃ₗ[ℝ] QMat ι Unit :=
    { toEquiv := QMatEquiv ι Unit
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconj : (HMatEquiv ι A).mat.colMap = e.conj (SeedC03.QMat.colMap A.mat) := by
    apply LinearMap.ext
    intro x
    apply QMat.ext
    intro i j
    rfl
  rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

lemma restr_equiv (A : SeedC03.HMat ℕ) (s : Finset ℕ) :
    (HMatEquiv ℕ A).restr s = HMatEquiv s (A.restr s) := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  rfl

lemma posDefOn_equiv (A : SeedC03.HMat ℕ) (s : Finset ℕ) :
    A.PosDefOn s → (HMatEquiv ℕ A).PosDefOn s := by
  intro h v hv hne
  let w := (QMatEquiv ℕ Unit).symm v
  have hvw : QMatEquiv ℕ Unit w = v := (QMatEquiv ℕ Unit).apply_symm_apply v
  have hq : (HMatEquiv ℕ A).quad v = A.quad w := by
    change (v.adj * (HMatEquiv ℕ A).mat * v).tr = (w.adj * A.mat * w).tr
    rw [← hvw, hmatEquiv_mat, ← qmatEquiv_adj, ← qmatEquiv_mul, ← qmatEquiv_mul]
    rfl
  rw [hq]
  exact h (x := w) hv (fun e => hne (by rw [← hvw, e]; rfl))

lemma rat_valid_allowed {s : Finset ℕ} {c : Color} {A : SeedC03.HMat ℕ}
    (hc : ∀ i ∈ s, color i = c) (ha : (SeedC04.WallDom.rat s).Valid A) :
    (HMatEquiv ℕ A).Allowed := by
  refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
  · have hi : i ∈ s := ha.1.1 (by simpa [hmatEquiv_apply] using h0)
    have hj : j ∈ s := ha.1.2 (by simpa [hmatEquiv_apply] using h0)
    exact (hc i hi).trans (hc j hj).symm
  · obtain ⟨q, hq⟩ := ha.2 i j
    exact qRat_le _ ⟨q, by simpa [hmatEquiv_apply] using hq⟩

lemma rat_valid_on {s : Finset ℕ} {A : SeedC03.HMat ℕ}
    (ha : (SeedC04.WallDom.rat s).Valid A) : (HMatEquiv ℕ A).On s :=
  (hmat_on_iff A s).mpr ha.1

lemma rat_ray_coeff {s : Finset ℕ} {c : Color} {v : SeedC03.QRow ℕ}
    (hc : ∀ i ∈ s, color i = c) (hv : (SeedC04.WallDom.rat s).Ray v) :
    (QMatEquiv Unit ℕ v).Graded Color.coeff (fun _ => c) color := by
  refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
  · have hj : j ∈ s := hv.1 (by simpa [qmatEquiv_apply] using h0)
    exact (hc j hj).symm
  · obtain ⟨q, hq⟩ := hv.2.1 i j
    exact qRat_le _ ⟨q, by simpa [qmatEquiv_apply] using hq⟩

end Conjectures.Bsd.C05Coupling
