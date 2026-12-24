import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Divisors
import Conjectures.Bsd.ClosureP03TowerExistence.Boundaries

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Jet/Basic.lean -/

section

noncomputable section

open CategoryTheory PowerSeries

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space

variable (E : Curve) {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [E.Smooth A] [E.Smooth B] (P : E.Proj A)

instance : E.Smooth A⟦X⟧ := E.smooth_map PowerSeries.C

def arcAt : E.Proj A⟦X⟧ := E.arc A + P.map PowerSeries.C

@[simp] theorem map_constantCoeff_arcAt : (E.arcAt P).map constantCoeff = P := by
  simp [arcAt, Proj.map_map]

@[simp] theorem arcAt_zero : E.arcAt (0 : E.Proj A) = E.arc A := by
  simp [arcAt]

@[simp] theorem map_map_arcAt (φ : A →+* B) :
    (E.arcAt P).map (PowerSeries.map φ) = E.arcAt (P.map φ) := by
  simp [arcAt, Proj.map_map]
  rw [show (PowerSeries.map φ).comp C = C.comp φ by ext a : 1; simp]

def minusProj : E.X A ⟶ E.X A := translate (-(ofValue P))

theorem minusProj_apply {R : LR A} (Q : E.X A R) :
    E.minusProj P Q = Q - P.map (algebraMap A R) := by
  exact (sub_eq_add_neg Q (P.map (algebraMap A R))).symm

instance : IsIso (E.minusProj P) := by unfold minusProj; infer_instance

@[simp] theorem minusProj_zero : E.minusProj (0 : E.Proj A) = 𝟙 _ := by
  simp [minusProj]

theorem base_minusProj (φ : A →+* B) :
    (E.minusProj P).base φ = E.minusProj (P.map φ) := by
  apply Hom.ext
  intro R Q
  refine (E.minusProj_apply P (R := R.restrict φ) Q).trans ?_
  refine Eq.trans ?_ (E.minusProj_apply (P.map φ) (R := R) Q).symm
  exact congrArg (fun z : E.Proj R => (show E.Proj R from Q) - z) (Proj.map_map φ (algebraMap B R) P).symm

def thetaAt : Line (E.X A) := (E.theta A).pull (E.minusProj P)

def zAt : (E.X A).Fn := (E.minusProj P).comap (E.sz A)

theorem zAt_mem : E.zAt P ∈ (E.thetaAt P).sects :=
  Line.comap_mem _ (E.minusProj P) (E.sz_mem _)

theorem zAt_apply {R : LR A} (Q : E.X A R) :
    E.zAt P Q = (Q - P.map (algebraMap A R)).z := by
  rw [← minusProj_apply]
  rfl

theorem zAt_eq_zero {R : LR A} (Q : E.X A R) :
    E.zAt P Q = 0 ↔ Q = P.map (algebraMap A R) := by
  rw [zAt_apply, Proj.z_eq_zero, sub_eq_zero]

@[simp] theorem zAt_zero : E.zAt (0 : E.Proj A) = E.sz A := by
  rw [zAt, minusProj_zero]
  rfl

@[simp] theorem thetaAt_zero : E.thetaAt (0 : E.Proj A) = E.theta A := by
  rw [thetaAt, minusProj_zero]
  rfl

theorem base_thetaAt (φ : A →+* B) :
    (E.thetaAt P).base φ = E.thetaAt (P.map φ) := by
  rw [thetaAt, thetaAt, ← base_minusProj]
  rfl

theorem extend_zAt (φ : A →+* B) :
    (E.X A).extend φ (E.zAt P) = E.zAt (P.map φ) := by
  rw [zAt, zAt, ← base_minusProj]
  rfl

def taylor : (E.X A).Fn →ₐ[A] A⟦X⟧ := Fn.eval (R := LR.of A A⟦X⟧) (E.arcAt P)

theorem taylor_apply (s : (E.X A).Fn) :
    E.taylor P s = @s (LR.of A A⟦X⟧) (E.arcAt P) := rfl

@[simp] theorem taylor_zAt : E.taylor P (E.zAt P) = PowerSeries.X := by
  rw [taylor_apply, zAt_apply]
  change (E.arc A + P.map C - P.map C).z = PowerSeries.X
  simp

@[simp] theorem taylor_zero_sz : E.taylor 0 (E.sz A) = PowerSeries.X := by
  simpa using E.taylor_zAt (0 : E.Proj A)

@[simp] theorem taylor_zero_sx : E.taylor 0 (E.sx A) = (E.arc A).x := by
  rw [taylor_apply, arcAt_zero]
  rfl

@[simp] theorem taylor_zero_sy : E.taylor 0 (E.sy A) = (E.arc A).y := by
  rw [taylor_apply, arcAt_zero]
  rfl

def jet (i : ℕ) : (E.X A).Fn →ₗ[A] A := (coeff i).comp (E.taylor P).toLinearMap

def jetSeq (r : ℕ) : (E.X A).Fn →ₗ[A] (Fin r → A) :=
  LinearMap.pi fun i => E.jet P i.val

theorem jet_def (i : ℕ) (s : (E.X A).Fn) : E.jet P i s = coeff i (E.taylor P s) := rfl

@[simp] theorem jetSeq_apply (r : ℕ) (s : (E.X A).Fn) (i : Fin r) :
    E.jetSeq P r s i = E.jet P i.val s := rfl

@[simp] theorem coeff_taylor (s : (E.X A).Fn) (i : ℕ) :
    coeff i (E.taylor P s) = E.jet P i s := rfl

@[simp] theorem constantCoeff_taylor (s : (E.X A).Fn) :
    constantCoeff (E.taylor P s) = E.jet P 0 s := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylor]

def Van (r : ℕ) (s : (E.X A).Fn) : Prop := PowerSeries.X ^ r ∣ E.taylor P s

def VanSub (r n : ℕ) : Submodule A (E.X A).Fn :=
  (n • E.theta A).sects.restrictScalars A ⊓ LinearMap.ker (E.jetSeq P r)

variable {E P} {r r' n : ℕ} {s t : (E.X A).Fn}

theorem van_iff : E.Van P r s ↔ ∀ i < r, E.jet P i s = 0 := X_pow_dvd_iff

theorem van_iff_seq : E.Van P r s ↔ E.jetSeq P r s = 0 := by
  simp [van_iff, funext_iff, Fin.forall_iff]

@[simp] theorem mem_VanSub : s ∈ E.VanSub P r n ↔ s ∈ (n • E.theta A).sects ∧ E.Van P r s := by
  rw [van_iff_seq]
  rfl

@[simp] theorem van_zero_order : E.Van P 0 s := by simp [Van]

@[simp] theorem van_one : E.Van P 1 s ↔ E.jet P 0 s = 0 := by simp [van_iff]

@[simp] theorem van_zero : E.Van P r 0 := by simp [Van]

theorem van_zAt : E.Van P 1 (E.zAt P) := by simp [Van]

theorem van_zAt_pow : E.Van P r (E.zAt P ^ r) := by simp [Van]

namespace Van

theorem mono (h : E.Van P r s) (hr : r' ≤ r) : E.Van P r' s := (pow_dvd_pow _ hr).trans h

theorem jet_zero (h : E.Van P r s) (hi : r' < r) : E.jet P r' s = 0 := van_iff.mp h _ hi

theorem succ_iff (h : E.Van P r s) : E.Van P (r+1) s ↔ E.jet P r s = 0 := by
  rw [van_iff, Nat.forall_lt_succ_right]
  exact and_iff_right (van_iff.mp h)

theorem add (hs : E.Van P r s) (ht : E.Van P r t) : E.Van P r (s+t) := by
  rw [Van, map_add]
  exact dvd_add hs ht

theorem sub (hs : E.Van P r s) (ht : E.Van P r t) : E.Van P r (s-t) := by
  rw [Van, map_sub]
  exact dvd_sub hs ht

theorem smul (hs : E.Van P r s) (a : A) : E.Van P r (a • s) := by
  simp [van_iff_seq, van_iff_seq.mp hs]

theorem mul (hs : E.Van P r s) (ht : E.Van P r' t) : E.Van P (r+r') (s*t) := by
  rw [Van, map_mul, pow_add]
  exact mul_dvd_mul hs ht

theorem mul_left (ht : E.Van P r t) (s) : E.Van P r (s*t) := by
  rw [Van, map_mul]
  exact dvd_mul_of_dvd_right ht _

theorem mul_right (hs : E.Van P r s) (t) : E.Van P r (s*t) :=
  mul_comm t s ▸ hs.mul_left t

theorem pow (hs : E.Van P r s) (n : ℕ) : E.Van P (r*n) (s^n) := by
  rw [Van, map_pow, pow_mul]
  exact pow_dvd_pow_of_dvd hs _

end Van

theorem coeff_idx_mul {R : Type*} [CommSemiring R] {a b : R⟦X⟧} {i j : ℕ}
    (ha : PowerSeries.X ^ i ∣ a) (hb : PowerSeries.X ^ j ∣ b) :
    coeff (i+j) (a*b) = coeff i a * coeff j b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have h (k : ℕ) (z : R⟦X⟧) : coeff k (PowerSeries.X ^ k * z) = constantCoeff z := by
    simpa using coeff_X_pow_mul z k 0
  rw [mul_mul_mul_comm, ← pow_add, h, h, h, map_mul]

theorem Van.jet_mul (hs : E.Van P r s) (ht : E.Van P r' t) :
    E.jet P (r+r') (s*t) = E.jet P r s * E.jet P r' t := by
  rw [jet_def, map_mul]
  exact coeff_idx_mul hs ht

theorem Van.jet_mul_left (ht : E.Van P r t) (s) :
    E.jet P r (s*t) = E.jet P 0 s * E.jet P r t := by
  simpa using (van_zero_order (s := s)).jet_mul ht

theorem Van.jet_mul_right (hs : E.Van P r s) (t) :
    E.jet P r (s*t) = E.jet P r s * E.jet P 0 t := by
  rw [mul_comm, hs.jet_mul_left, mul_comm]

theorem Van.jet_pow (hs : E.Van P r s) (n : ℕ) :
    E.jet P (r*n) (s^n) = E.jet P r s ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_zero, jet_def]; simp
  | succ n ih => rw [Nat.mul_succ, pow_succ, (hs.pow n).jet_mul hs, ih, pow_succ]

theorem jet_zAt_pow_mul (i r : ℕ) (s : (E.X A).Fn) :
    E.jet P (i+r) (E.zAt P ^ r * s) = E.jet P i s := by
  rw [jet_def, map_mul, map_pow, taylor_zAt, coeff_X_pow_mul, coeff_taylor]

theorem van_zAt_pow_mul_iff :
    E.Van P (r+r') (E.zAt P ^ r * s) ↔ E.Van P r' s := by
  refine ⟨fun h => van_iff.mpr fun i hi => ?_, fun h => van_zAt_pow.mul h⟩
  rw [← jet_zAt_pow_mul i r]
  exact h.jet_zero (by omega)

theorem van_mul_of_isUnit_left (hs : IsUnit (E.jet P 0 s)) :
    E.Van P r (s*t) ↔ E.Van P r t := by
  have : IsUnit (E.taylor P s) := by simpa [PowerSeries.isUnit_iff_constantCoeff] using hs
  rw [Van, map_mul, this.dvd_mul_left, Van]

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Jet/Linear.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open PowerSeries

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B] [IsLocalRing B]

section

variable {P Q : E.Proj A} (f : A →+* B) [IsLocalHom f]

theorem map_origin_x (h : P.map f = 0) : f P.x = 1 := by
  simp [Proj.map_x, h, Proj.factor_eq_one_of_local]

theorem map_origin_y (h : P.map f = 0) : f P.y = 1 := by
  simp [Proj.map_y, h, Proj.factor_eq_one_of_local]

omit [IsLocalHom f] in

theorem map_origin_z (h : P.map f = 0) : f P.z = 0 := by
  simp [Proj.map_z, h]

private def wt (P Q : E.Proj A) := P.y * Kum.w₁ (E.a : A) E.b P.kum Q.kum

private theorem wt_one (hP : P.map f = 0) (hQ : Q.map f = 0) :
    f (wt P Q) = 1 := by
  simp [wt, Kum.w₁, map_origin_x f hP, map_origin_y f hP, map_origin_z f hP,
    map_origin_x f hQ, map_origin_z f hQ]

variable [IsLocalRing A]

theorem z_add_linear [E.Smooth A] (hP : P.map f = 0) (hQ : Q.map f = 0) :
    ∃ u v : A, f u = 1 ∧ f v = 1 ∧ (P+Q).z = P.z * u + Q.z * v := by
  have := E.smooth_map f
  have hsum : (P+Q).map f = 0 := by simp [hP,hQ]
  obtain ⟨a, e⟩ := P.addRel Q false
  have ex : f a = 1 := by
    have h := congrArg Kum.x (P.map_col Q f false)
    simpa [e, map_origin_x f hsum, hP, hQ, Proj.factor_eq_one_of_local,
      Proj.col_zero, Proj.kum_zero, Kum.pair] using h
  let d := (P+Q).y * a^2
  have hd : f d = 1 := by simp [d, ex, map_origin_y f hsum]
  have eq : (P+Q).z * d = P.z * wt P Q + Q.z * wt Q P := by
    have h := congrArg Kum.v e.symm
    simp only [Kum.scale_v, Proj.kum_v, Proj.col, colK, Kum.col] at h
    unfold wt d
    rw [← mul_assoc, mul_comm _ (P+Q).y, h,
      mul_comm P.y, mul_comm Q.y, mul_assoc, mul_assoc]
  have hdu : IsUnit d := isUnit_of_map_unit f _ (hd.symm ▸ isUnit_one)
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hdu
  have hb' : f b = 1 := by simpa [hd] using congrArg f hb
  refine ⟨wt P Q * b, wt Q P * b, by simp [wt_one f hP hQ, hb'],
    by simp [wt_one f hQ hP, hb'], ?_⟩
  rw [← mul_assoc, ← mul_assoc Q.z, ← add_mul, ← eq, mul_assoc, hb, mul_one]

omit [IsLocalHom f] [IsLocalRing A] in

theorem z_neg_of_map_eq_zero (hP : P.map f = 0) : (-P).z = -P.z := by
  rw [Proj.toRaw_neg_of_nonunit]
  intro hu
  exact not_isUnit_zero ((map_origin_z f hP) ▸ hu.map f)

variable [E.Smooth A]

theorem z_nsmul_linear (hP : P.map f = 0) (n : ℕ) :
    ∃ u : A, f u = n ∧ (n • P).z = P.z * u := by
  have := E.smooth_map f
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨v,w,hv,hw,e⟩ := z_add_linear f (show (n • P).map f = 0 by simp [hP]) hP
    exact ⟨u*v+w, by simp [hu,hv,hw], by rw [succ_nsmul,e,h,mul_assoc,mul_add]⟩

theorem z_zsmul_linear (hP : P.map f = 0) (n : ℤ) :
    ∃ u : A, f u = n ∧ (n • P).z = P.z * u := by
  cases n with
  | ofNat n => simpa using z_nsmul_linear f hP n
  | negSucc n =>
    have := E.smooth_map f
    obtain ⟨u,hu,h⟩ := z_nsmul_linear f hP (n+1)
    refine ⟨-u, by simp [hu], ?_⟩
    rw [negSucc_zsmul, z_neg_of_map_eq_zero f (by simp [hP]), h, mul_neg]

end

variable [IsLocalRing A] [E.Smooth A]

theorem associated_z_zsmul (P : E.Proj A) (hP : ¬ IsUnit P.z)
    {n : ℤ} (hn : IsUnit (n : A)) : Associated (n • P).z P.z := by
  have h : P.map (IsLocalRing.residue A) = 0 := by
    have := P.map_z (IsLocalRing.residue A)
    have hz : IsLocalRing.residue A P.z = 0 := by
      rwa [← not_ne_iff, IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [hz, Proj.factor_eq_one_of_local] at this
    simpa using this.symm
  obtain ⟨u,hu,he⟩ := z_zsmul_linear _ h n
  have hunit : IsUnit u := isUnit_of_map_unit (IsLocalRing.residue A) u (by
    simpa [hu] using hn.map (IsLocalRing.residue A))
  exact Associated.symm ⟨hunit.unit, he.symm⟩

variable (E A)

@[simp] theorem coeff_one_arc_zsmul (n : ℤ) :
    coeff 1 (n • E.arc A).z = n := by
  obtain ⟨u,hu,he⟩ := z_zsmul_linear _ (E.map_constantCoeff_arc A) n
  rw [he, arc_z]
  simpa using hu

@[simp] theorem coeff_one_arc_nsmul (n : ℕ) :
    coeff 1 (n • E.arc A).z = n := by simpa using E.coeff_one_arc_zsmul A n

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Jet/Natural.lean -/

section

noncomputable section

open PowerSeries

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [E.Smooth A] [E.Smooth B] {L : Line (E.X A)} {s : (E.X A).Fn} (P : E.Proj A)
  {i n : ℕ}

theorem eval_arc (hs : s ∈ L.sects) {R : LR A} (f : A⟦X⟧ →ₐ[A] R)
    {Q : E.X A R} (hQ : (E.arcAt P).map f.toRingHom = Q) :
    s Q = (L.act ⟨Grid.one (R := LR.of A A⟦X⟧) f, fun _ => E.arcAt P⟩ : R) * f (E.taylor P s) := by
  subst Q
  exact Line.mem_sects.mp hs ⟨Grid.one (R := LR.of A A⟦X⟧) f, fun _ => E.arcAt P⟩

theorem associated_eval_arc (hs : s ∈ L.sects) {R : LR A} (f : A⟦X⟧ →ₐ[A] R)
    {Q : E.X A R} (hQ : (E.arcAt P).map f.toRingHom = Q) :
    Associated (f (E.taylor P s)) (s Q) := by
  rw [eval_arc P hs f hQ]
  exact ⟨_, mul_comm ..⟩

theorem eval_arc_theta (hs : s ∈ (n • E.theta A).sects)
    {R : LR A} (f : A⟦X⟧ →ₐ[A] R)
    {Q : E.X A R} (hQ : (E.arcAt P).map f.toRingHom = Q) :
    f (E.taylor P s) = ((E.arcAt P).factor f.toRingHom : R)^n * s Q := by
  rw [eval_arc P hs f hQ, Line.nsmul_act, theta_act_one,
    ← Units.val_pow_eq_pow_val, inv_pow, ← mul_assoc, Units.mul_inv, one_mul]

private def cc : A⟦X⟧ →ₐ[A] A := { constantCoeff with commutes' := constantCoeff_C }

theorem associated_jet_zero (hs : s ∈ L.sects) :
    Associated (E.jet P 0 s) (@s (LR.self A) P) := by
  rw [← constantCoeff_taylor]
  exact associated_eval_arc P hs (R := LR.self A) cc (map_constantCoeff_arcAt E P)

theorem jet_zero (hs : s ∈ (n • E.theta A).sects) : E.jet P 0 s = @s (LR.self A) P := by
  have h := eval_arc_theta P hs (R := LR.self A) cc (map_constantCoeff_arcAt E P)
  change constantCoeff _ = (((E.arcAt P).factor constantCoeff : A)^n * _) at h
  simpa [Proj.factor_eq_one_of_local] using h

theorem van_one_iff_eval (hs : s ∈ L.sects) :
    E.Van P 1 s ↔ @s (LR.self A) P = 0 :=
  van_one.trans (associated_jet_zero P hs).eq_zero_iff

private def tmap (φ : A →+* B) : A⟦X⟧ →ₐ[A] (LR.of B B⟦X⟧).restrict φ :=
  { PowerSeries.map φ with commutes' := map_C φ }

theorem associated_taylor_extend (hs : s ∈ L.sects) (φ : A →+* B) :
    Associated (PowerSeries.map φ (E.taylor P s))
      (E.taylor (P.map φ) ((E.X A).extend φ s)) :=
  associated_eval_arc P hs (tmap φ) (E.map_map_arcAt P φ)

theorem van_extend_iff (hs : s ∈ L.sects) (φ : A →+* B) :
    E.Van (P.map φ) i ((E.X A).extend φ s) ↔ ∀ j < i, φ (E.jet P j s) = 0 := by
  unfold Van
  erw [← (associated_taylor_extend P hs φ).dvd_iff_dvd_right, X_pow_dvd_iff]
  simp

theorem Van.extend {P : E.Proj A} (h : E.Van P i s) (hs : s ∈ L.sects) (φ : A →+* B) :
    E.Van (P.map φ) i ((E.X A).extend φ s) := by
  rw [van_extend_iff P hs]
  intro j hj
  rw [h.jet_zero hj, map_zero]

theorem van_extend_iff_of_injective (hs : s ∈ L.sects) {φ : A →+* B}
    (hinj : Function.Injective φ) :
    E.Van (P.map φ) i ((E.X A).extend φ s) ↔ E.Van P i s := by
  rw [van_extend_iff P hs, van_iff]
  simp [map_eq_zero_iff φ hinj]

theorem map_taylor (hs : s ∈ (n • E.theta A).sects) (φ : A →+* B) :
    PowerSeries.map φ (E.taylor P s) =
      ((E.arcAt P).factor (PowerSeries.map φ) : B⟦X⟧)^n *
        E.taylor (P.map φ) ((E.X A).extend φ s) :=
  eval_arc_theta P hs (tmap φ) (E.map_map_arcAt P φ)

theorem taylor_extend (hs : s ∈ (n • E.theta A).sects) (φ : A →+* B) [IsLocalHom φ] :
    E.taylor (P.map φ) ((E.X A).extend φ s) = PowerSeries.map φ (E.taylor P s) := by
  rw [map_taylor P hs, Proj.factor_eq_one_of_local]
  simp

theorem jet_extend (hs : s ∈ (n • E.theta A).sects) (φ : A →+* B) [IsLocalHom φ] (i : ℕ) :
    E.jet (P.map φ) i ((E.X A).extend φ s) = φ (E.jet P i s) := by
  erw [jet_def (P := P.map φ), taylor_extend P hs, coeff_map, coeff_taylor]

@[simp] theorem constantCoeff_factor_map (φ : A →+* B) :
    constantCoeff ((E.arcAt P).factor (PowerSeries.map φ) : B⟦X⟧) = (P.factor φ : B) := by
  have h := (Proj.map_comp_spec (PowerSeries.map φ) constantCoeff (E.arcAt P)).2
  have e : constantCoeff.comp (PowerSeries.map φ) = φ.comp constantCoeff := by
    ext s : 1
    simpa only [RingHom.comp_apply, coeff_zero_eq_constantCoeff] using coeff_map φ 0 s
  rw [e, (Proj.map_comp_spec _ _ _).2] at h
  simpa [Proj.factor_eq_one_of_local] using h.symm

theorem map_jet_of_van_extend (hs : s ∈ (n • E.theta A).sects) (φ : A →+* B)
    (hv : E.Van (P.map φ) i ((E.X A).extend φ s)) :
    φ (E.jet P i s) = (P.factor φ : B)^n * E.jet (P.map φ) i ((E.X A).extend φ s) := by
  have hunit : PowerSeries.X^0 ∣ ((E.arcAt P).factor (PowerSeries.map φ) : B⟦X⟧)^n := by simp
  have h := coeff_idx_mul hunit hv
  erw [← map_taylor P hs, zero_add, coeff_map, coeff_taylor, coeff_zero_eq_constantCoeff,
    map_pow, constantCoeff_factor_map, coeff_taylor] at h
  exact h

theorem Van.map_jet {P : E.Proj A} (h : E.Van P i s) (hs : s ∈ (n • E.theta A).sects)
    (φ : A →+* B) :
    φ (E.jet P i s) = (P.factor φ : B)^n * E.jet (P.map φ) i ((E.X A).extend φ s) :=
  map_jet_of_van_extend P hs φ (h.extend hs φ)

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Jet/Division.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG

variable {A : Type} [CommRing A]

namespace AG.Space

variable {X : Space A}

structure Monic (X : Space A) (s : X.Fn) : Prop where
  isSection : ∃ L : Line X, s ∈ L.sects
  eq_zero {L : Line X} {t : X.Fn} : t ∈ L.sects → s*t=0 → t=0

namespace Monic

variable {s t : X.Fn}

theorem cancel (h : X.Monic s) {L : Line X} {a b : X.Fn}
    (ha : a ∈ L.sects) (hb : b ∈ L.sects) (e : s*a = s*b) : a = b := by
  rw [← sub_eq_zero]
  apply h.eq_zero (L.sects.sub_mem ha hb)
  rw [mul_sub,e,sub_self]

theorem one : X.Monic 1 :=
  ⟨⟨_, Line.one_mem⟩, fun _ e => by simpa using e⟩

theorem mul (hs : X.Monic s) (ht : X.Monic t) : X.Monic (s*t) := by
  obtain ⟨_,hs'⟩ := hs.isSection
  obtain ⟨_,ht'⟩ := ht.isSection
  exact ⟨⟨_, Line.mul_mem hs' ht'⟩, fun hu e =>
    ht.eq_zero hu (hs.eq_zero (Line.mul_mem ht' hu) (by rwa [← mul_assoc]))⟩

theorem pow (hs : X.Monic s) (n : ℕ) : X.Monic (s^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem prod {ι : Type*} (S : Finset ι) {f : ι → X.Fn}
    (h : ∀ i ∈ S, X.Monic (f i)) : X.Monic (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

end Monic

end AG.Space

class JetDivision : Prop where
  monic : ∀ {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    (P : E.Proj A), (E.X A).Monic (E.zAt P)
  divide : ∀ {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    (P : E.Proj A) {L : Line (E.X A)} {s}, s ∈ L.sects → @s (LR.self A) P = 0 →
      ∃ t ∈ (L-E.thetaAt P).sects, s = E.zAt P * t

namespace Curve

open IsLocalRing

variable [IsLocalRing A] {E : Curve} [E.Smooth A]
  {P Q : E.Proj A} {r : ℕ} {L : Line (E.X A)} {s : (E.X A).Fn}

theorem zAt_self_apply : E.zAt P (R := LR.self A) Q = (Q-P).z := by
  rw [zAt_apply]
  change (_ - P.map (RingHom.id A)).z = _
  rw [Proj.map_id]

theorem isUnit_z_sub :
    IsUnit (Q-P).z ↔ Q.map (residue A) ≠ P.map (residue A) := by
  have := E.smooth_map (residue A)
  rw [← residue_ne_zero_iff_isUnit, Proj.map_z, Proj.factor_eq_one_of_local]
  simp [sub_eq_zero]

theorem isUnit_jet_zAt :
    IsUnit (E.jet Q 0 (E.zAt P)) ↔ Q.map (residue A) ≠ P.map (residue A) := by
  rw [(associated_jet_zero Q (E.zAt_mem P)).isUnit_iff, zAt_self_apply, isUnit_z_sub]

theorem isUnit_jet_zAt_pow (hne : Q.map (residue A) ≠ P.map (residue A)) (r : ℕ) :
    IsUnit (E.jet Q 0 (E.zAt P^r)) := by
  have h := (van_zero_order (P := Q) (s := E.zAt P)).jet_pow r
  rw [zero_mul] at h
  rw [h]
  exact (isUnit_jet_zAt.mpr hne).pow r

variable [JetDivision]

theorem monic_zAt (P : E.Proj A) : (E.X A).Monic (E.zAt P) := JetDivision.monic P

theorem Van.divide (h : E.Van P r s) (hs : s ∈ L.sects) :
    ∃ t ∈ (L - r • E.thetaAt P).sects, s = E.zAt P ^ r * t := by
  induction r generalizing s L with
  | zero => exact ⟨s, by simpa, by simp⟩
  | succ r ih =>
    obtain ⟨u,hu,rfl⟩ := JetDivision.divide P hs ((van_one_iff_eval P hs).mp (h.mono (by omega)))
    have hv : E.Van P r u := by
      apply (van_zAt_pow_mul_iff (r := 1)).mp
      simpa [add_comm 1] using h
    obtain ⟨t,ht,rfl⟩ := ih hv hu
    rw [sub_sub, add_comm] at ht
    exact ⟨t, by rwa [succ_nsmul], by rw [pow_succ',mul_assoc]⟩

theorem van_iff_dvd (hs : s ∈ L.sects) :
    E.Van P r s ↔ E.zAt P ^ r ∣ s :=
  ⟨fun h => let ⟨t,_,e⟩ := h.divide hs; ⟨t,e⟩,
   by rintro ⟨t,rfl⟩; exact van_zAt_pow.mul_right t⟩

theorem divide_many {ι : Type*} (P : ι → E.Proj A)
    (hinj : Function.Injective fun i => (P i).map (residue A))
    (r : ι → ℕ) (S : Finset ι) (hs : s ∈ L.sects)
    (h : ∀ i ∈ S, E.Van (P i) (r i) s) :
    ∃ t ∈ (L - ∑ i ∈ S, r i • E.thetaAt (P i)).sects,
      s = (∏ i ∈ S, E.zAt (P i) ^ r i) * t := by
  classical
  induction S using Finset.induction_on generalizing L s with
  | empty => exact ⟨s, by simpa, by simp⟩
  | @insert i S hi ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨u, hu, rfl⟩ := h.1.divide hs
    have hv (j) (hj : j ∈ S) : E.Van (P j) (r j) u :=
      (van_mul_of_isUnit_left (isUnit_jet_zAt_pow (hinj.ne (ne_of_mem_of_not_mem hj hi)) _)).mp
        (h.2 j hj)
    obtain ⟨t, ht, rfl⟩ := ih hu hv
    rw [sub_sub] at ht
    exact ⟨t, by rwa [Finset.sum_insert hi], by rw [Finset.prod_insert hi,mul_assoc]⟩

theorem divide_many_field {F : Type} [Field F] [E.Smooth F] {L : Line (E.X F)}
    {s : (E.X F).Fn} {ι : Type*} (P : ι → E.Proj F) (hinj : Function.Injective P)
    (r : ι → ℕ) (S : Finset ι) (hs : s ∈ L.sects)
    (h : ∀ i ∈ S, E.Van (P i) (r i) s) :
    ∃ t ∈ (L - ∑ i ∈ S, r i • E.thetaAt (P i)).sects,
      s = (∏ i ∈ S, E.zAt (P i) ^ r i) * t :=
  divide_many P ((Proj.map_injective (residue F).injective).comp hinj) r S hs h

end Curve

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Jet/DivisionProof.lean -/

section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG

private theorem cartier {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    (P : E.Proj A) : (E.X A).Cartier (E.zAt P) :=
  (E.cartier_sz A).iso (asIso (E.minusProj P))

theorem jetDivision : JetDivision where
  monic {E A} _ _ _ P :=
    ⟨⟨_, E.zAt_mem P⟩, (cartier P).cancel_line⟩
  divide {E A} _ _ _ P {L s} hs hz := by
    have hz' {R} (x : E.X A R) (hx : E.zAt P x = 0) : s x = 0 := by
      have : x = (E.X A).mapOne (R := LR.self A) (Algebra.ofId A R) P :=
        (E.zAt_eq_zero _ _).mp hx
      rw [this, L.map_sect_one hs, hz, map_zero, mul_zero]
    obtain ⟨t,ht,e⟩ := (cartier P).divide_line (E.zAt_mem P) hs hz'
    exact ⟨t,ht,e.symm⟩

end Conjectures.Bsd.SeedEcTower

end
