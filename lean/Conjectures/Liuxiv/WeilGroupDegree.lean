module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Weil degrees and constant-field extensions

Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1,
§2 (pp. 4–5) and §3 (pp. 13, 17–19).

We use the compatible residue systems model of the profinite integers. The projection
to the constants is an abstract homomorphism. No topology or surjectivity is needed.
-/

@[expose] public section

noncomputable section

namespace Liuxiv.WeilGroupDegree

/-- The inverse limit over positive moduli ordered by divisibility. -/
def profiniteIntSubring : Subring (∀ n : ℕ+, ZMod n) where
  carrier := {x | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)), ZMod.castHom h (ZMod m) (x n) = x m}
  zero_mem' := fun _ _ _ => map_zero _
  one_mem' := fun _ _ _ => map_one _
  add_mem' := by
    intro x y hx hy m n h
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx m n h) (hy m n h))
  mul_mem' := by
    intro x y hx hy m n h
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx m n h) (hy m n h))
  neg_mem' := by
    intro x hx m n h
    exact (map_neg _ _).trans (congrArg Neg.neg (hx m n h))

/-- Profinite integers as a commutative ring. -/
abbrev ProfiniteInt := ↥profiniteIntSubring

/-- Reduction to the coordinate of modulus `n`. -/
def residue (n : ℕ+) : ProfiniteInt →+* ZMod n :=
  (Pi.evalRingHom (fun m : ℕ+ => ZMod m) n).comp profiniteIntSubring.subtype

theorem intCast_injective : Function.Injective (Int.cast : ℤ → ProfiniteInt) := by
  intro x y h
  let n : ℕ+ := ⟨(y - x).natAbs + 1, Nat.succ_pos _⟩
  have he : (x : ZMod n) = (y : ZMod n) := by
    simpa only [map_intCast] using congrArg (residue n) h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y n).mp he
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (Nat.lt_succ_self _))).symm

/-- Cancel `a` at level `a * n` before descending to level `n`. -/
theorem mul_pnat_injective (a : ℕ+) :
    Function.Injective (fun z : ProfiniteInt => ((a : ℕ) : ProfiniteInt) * z) := by
  intro x y h
  have hzero : ((a : ℕ) : ProfiniteInt) * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact h
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext n
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (residue (a * n) (x - y))
  have hcast : ((((a : ℕ) : ℤ) * t : ℤ) : ZMod (a * n : ℕ+)) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast, ht]
    simpa only [map_mul, map_natCast, map_zero] using congrArg (residue (a * n)) hzero
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  rw [PNat.mul_coe, Int.natCast_mul] at hd
  have hn := Int.dvd_of_mul_dvd_mul_left (Int.ofNat_ne_zero.mpr a.ne_zero) hd
  have hn' := (ZMod.intCast_zmod_eq_zero_iff_dvd t n).mpr hn
  have hdiv : (n : ℕ) ∣ ((a * n : ℕ+) : ℕ) := dvd_mul_left _ _
  change residue n (x - y) = 0
  calc
    _ = ZMod.castHom hdiv (ZMod n) (residue (a * n) (x - y)) :=
      ((x - y).property n (a * n) hdiv).symm
    _ = 0 := by rw [← ht, map_intCast, hn']

/-- The intersection of the diagonal integers with `a` times the profinite integers. -/
theorem intCast_mem_mul_pnat_iff (a : ℕ+) (m : ℤ) :
    (∃ z : ProfiniteInt, (m : ProfiniteInt) = ((a : ℕ) : ProfiniteInt) * z) ↔
      ((a : ℕ) : ℤ) ∣ m := by
  constructor
  · rintro ⟨z, hz⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd m a).mp
    simpa only [map_intCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      using congrArg (residue a) hz
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [Int.cast_mul, Int.cast_natCast]⟩

section Weil

variable {Γ : Type*} [Group Γ] (c : Γ →* Multiplicative ProfiniteInt)

/-- The preimage of the diagonal copy of the integers. -/
def weilSubgroup : Subgroup Γ where
  carrier := {γ | ∃ m : ℤ, (c γ).toAdd = (m : ProfiniteInt)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [map_mul, toAdd_mul, hm, hn, Int.cast_add]⟩
  inv_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨-m, by rw [map_inv, toAdd_inv, hm, Int.cast_neg]⟩

/-- Integer degree, with the sign specified by the projection `c`. -/
def degInt (w : weilSubgroup c) : ℤ := w.property.choose

@[simp] theorem intCast_degInt (w : weilSubgroup c) :
    (degInt c w : ProfiniteInt) = (c w.val).toAdd :=
  w.property.choose_spec.symm

theorem degInt_unique (w : weilSubgroup c) {m : ℤ}
    (hm : (m : ProfiniteInt) = (c w.val).toAdd) : degInt c w = m :=
  intCast_injective ((intCast_degInt c w).trans hm.symm)

@[simp] theorem degInt_one : degInt c 1 = 0 := by
  apply degInt_unique
  simp

@[simp] theorem degInt_mul (u v : weilSubgroup c) : degInt c (u * v) = degInt c u + degInt c v := by
  apply degInt_unique
  simp

@[simp] theorem degInt_inv (w : weilSubgroup c) : degInt c w⁻¹ = -degInt c w := by
  apply degInt_unique
  simp

/-- Degree as a homomorphism to the multiplicative notation for the integers. -/
def degHom : weilSubgroup c →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (degInt c w)
  map_one' := by rw [degInt_one, ofAdd_zero]
  map_mul' u v := by rw [degInt_mul, ofAdd_add]

@[simp] theorem degHom_apply (w : weilSubgroup c) : (degHom c w).toAdd = degInt c w := rfl

theorem degInt_eq_zero_iff (w : weilSubgroup c) : degInt c w = 0 ↔ c w.val = 1 := by
  constructor
  · intro h
    apply Multiplicative.ext
    rw [← intCast_degInt, h, Int.cast_zero, toAdd_one]
  · intro h
    apply degInt_unique
    rw [h, toAdd_one, Int.cast_zero]

/-- After inclusion in `Γ`, the degree-zero subgroup is precisely the geometric kernel. -/
theorem ker_deg_eq_ker_proj :
    (degHom c).ker.map (weilSubgroup c).subtype = c.ker := by
  ext γ
  rw [Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (degInt_eq_zero_iff c w).mp (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hw))
  · intro h
    have hm : γ ∈ weilSubgroup c := ⟨0, by rw [h, toAdd_one, Int.cast_zero]⟩
    refine ⟨⟨γ, hm⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
    exact Multiplicative.ext ((degInt_eq_zero_iff c ⟨γ, hm⟩).mpr h)

variable (H : Subgroup Γ) (a : ℕ+)

/-- Divisibility of the projection on `H` determines the rescaled homomorphism uniquely. -/
theorem existsUnique_scaledProj
    (hd : ∀ h : H, ∃ z : ProfiniteInt, (c h.val).toAdd = ((a : ℕ) : ProfiniteInt) * z) :
    ∃! cH : H →* Multiplicative ProfiniteInt,
      ∀ h : H, ((a : ℕ) : ProfiniteInt) * (cH h).toAdd = (c h.val).toAdd := by
  let z : H → ProfiniteInt := fun h => (hd h).choose
  have hz (h : H) : ((a : ℕ) : ProfiniteInt) * z h = (c h.val).toAdd :=
    (hd h).choose_spec.symm
  let p : H →* Multiplicative ProfiniteInt := {
    toFun h := Multiplicative.ofAdd (z h)
    map_one' := by
      change z 1 = 0
      apply mul_pnat_injective a
      simp [hz]
    map_mul' u v := by
      change z (u * v) = z u + z v
      apply mul_pnat_injective a
      simp [mul_add, hz] }
  refine ⟨p, hz, ?_⟩
  intro p' hp'
  apply MonoidHom.ext
  intro h
  exact Multiplicative.ext (mul_pnat_injective a ((hp' h).trans (hz h).symm))

variable (cH : H →* Multiplicative ProfiniteInt)
  (hscale : ∀ h : H, ((a : ℕ) : ProfiniteInt) * (cH h).toAdd = (c h.val).toAdd)

include hscale in
theorem mem_weilSubgroup_restrict_iff (h : H) :
    h ∈ weilSubgroup cH ↔ h.val ∈ weilSubgroup c := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨((a : ℕ) : ℤ) * n, ?_⟩
    rw [← hscale, hn, Int.cast_mul, Int.cast_natCast]
  · rintro ⟨m, hm⟩
    have hd := (intCast_mem_mul_pnat_iff a m).mp ⟨_, hm.symm.trans (hscale h).symm⟩
    obtain ⟨n, rfl⟩ := hd
    refine ⟨n, mul_pnat_injective a ?_⟩
    rw [Int.cast_mul, Int.cast_natCast] at hm
    exact (hscale h).trans hm

include hscale in
/-- Restricting to a factor field cuts out the intersection inside the original group. -/
theorem weilSubgroup_restrict_eq : (weilSubgroup cH).map H.subtype = weilSubgroup c ⊓ H := by
  ext γ
  rw [Subgroup.mem_map, Subgroup.mem_inf]
  constructor
  · rintro ⟨h, hw, rfl⟩
    exact ⟨(mem_weilSubgroup_restrict_iff c H a cH hscale h).mp hw, h.property⟩
  · rintro ⟨hw, hH⟩
    exact ⟨⟨γ, hH⟩, (mem_weilSubgroup_restrict_iff c H a cH hscale ⟨γ, hH⟩).mpr hw, rfl⟩

include hscale in
theorem degInt_restrict (h : weilSubgroup cH) (h' : weilSubgroup c) (he : h'.val = h.val.val) :
    ((a : ℕ) : ℤ) * degInt cH h = degInt c h' ∧
    ((a : ℕ) : ℤ) ∣ degInt c h' ∧
    degInt cH h = degInt c h' / ((a : ℕ) : ℤ) := by
  have e : ((a : ℕ) : ℤ) * degInt cH h = degInt c h' := by
    apply intCast_injective
    rw [Int.cast_mul, Int.cast_natCast, intCast_degInt, hscale, intCast_degInt, he]
  exact ⟨e, ⟨_, e.symm⟩, Int.eq_ediv_of_mul_eq_right (Int.ofNat_ne_zero.mpr a.ne_zero) e⟩

/-- The Weil norm for geometric Frobenius of positive degree. -/
def weilNorm (q : ℝ) (c : Γ →* Multiplicative ProfiniteInt) (w : weilSubgroup c) : ℝ :=
  q ^ (-degInt c w)

variable {q : ℝ}

theorem weilNorm_pos (hq : 0 < q) (w : weilSubgroup c) : 0 < weilNorm q c w :=
  zpow_pos hq _

@[simp] theorem weilNorm_one (q : ℝ) : weilNorm q c 1 = 1 := by
  simp [weilNorm]

theorem weilNorm_mul (hq : 0 < q) (u v : weilSubgroup c) :
    weilNorm q c (u * v) = weilNorm q c u * weilNorm q c v := by
  simp only [weilNorm, degInt_mul, neg_add, zpow_add₀ hq.ne']

theorem weilNorm_eq_one_of_mem_ker (q : ℝ) (w : weilSubgroup c) (hw : w.val ∈ c.ker) :
    weilNorm q c w = 1 := by
  simp [weilNorm, (degInt_eq_zero_iff c w).mpr (MonoidHom.mem_ker.mp hw)]

theorem weilNorm_frob (q : ℝ) (w : weilSubgroup c) (dv : ℕ) (hd : degInt c w = (dv : ℤ)) :
    weilNorm q c w = (q ^ dv)⁻¹ := by
  rw [weilNorm, hd, zpow_neg, zpow_natCast]

include hscale in
theorem weilNorm_restrict (q : ℝ) (h : weilSubgroup cH) (h' : weilSubgroup c)
    (he : h'.val = h.val.val) :
    weilNorm (q ^ (a : ℕ)) cH h = weilNorm q c h' := by
  rw [weilNorm, weilNorm, ← (degInt_restrict c H a cH hscale h h' he).1,
    ← mul_neg, zpow_mul, zpow_natCast]

end Weil

section Twists

variable {Γ B : Type*} [Group Γ] [Group B]
  (c : Γ →* Multiplicative ProfiniteInt) (ρ : weilSubgroup c →* B)
  (s : B) (hs : ∀ w, Commute s (ρ w))

/-- Remove the degree character determined by an element centralizing the image. -/
def degreeTwist : weilSubgroup c →* B where
  toFun w := s ^ (-degInt c w) * ρ w
  map_one' := by simp
  map_mul' u v := by
    rw [degInt_mul, neg_add, zpow_add, map_mul]
    exact ((hs u).zpow_left _).mul_mul_mul_comm _ _

theorem degreeTwist_apply (w : weilSubgroup c) :
    degreeTwist c ρ s hs w = s ^ (-degInt c w) * ρ w := rfl

theorem degreeTwist_eq_on_ker (w : weilSubgroup c) (hw : c w.val = 1) :
    degreeTwist c ρ s hs w = ρ w := by
  simp [degreeTwist_apply, (degInt_eq_zero_iff c w).mpr hw]

/-- At a common positive exponent, the second factor can be removed inside the
subgroup. No quotient group or normality is involved. -/
private theorem pow_mem_mul_iff (N : Subgroup B) {x y : B} (hxy : Commute x y)
    (hy : ∃ n : ℕ, 0 < n ∧ y ^ n ∈ N) :
    (∃ m : ℕ, 0 < m ∧ (x * y) ^ m ∈ N) ↔ (∃ m : ℕ, 0 < m ∧ x ^ m ∈ N) := by
  obtain ⟨n, hn, hny⟩ := hy
  have hpow (m : ℕ) : y ^ (m * n) ∈ N := by
    rw [Nat.mul_comm, pow_mul]
    exact N.pow_mem hny m
  constructor
  · rintro ⟨m, hm, hmxy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have h : (x * y) ^ (m * n) ∈ N := by
      rw [pow_mul]
      exact N.pow_mem hmxy n
    rw [hxy.mul_pow] at h
    simpa only [mul_inv_cancel_right] using N.mul_mem h (N.inv_mem (hpow m))
  · rintro ⟨m, hm, hmx⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [hxy.mul_pow, pow_mul x]
    exact N.mul_mem (N.pow_mem hmx n) (hpow m)

/-- Passing to a nonzero signed power preserves the positive-power test. -/
private theorem pow_mem_zpow_iff (N : Subgroup B) (x : B) (d : ℤ) (hd : d ≠ 0) :
    (∃ m : ℕ, 0 < m ∧ (x ^ d) ^ m ∈ N) ↔ (∃ m : ℕ, 0 < m ∧ x ^ m ∈ N) := by
  constructor
  · rintro ⟨m, hm, hx⟩
    refine ⟨d.natAbs * m, Nat.mul_pos (Int.natAbs_pos.mpr hd) hm, ?_⟩
    rw [pow_mul, ← zpow_natCast x, Int.natCast_natAbs]
    rcases abs_choice d with he | he
    · rwa [he]
    · rw [he, zpow_neg, inv_pow]
      exact N.inv_mem hx
  · rintro ⟨m, hm, hx⟩
    refine ⟨m, hm, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
    exact N.zpow_mem hx d

/-- Compare two normalizations at any nonzero degree. The ratio may be tested
by positive powers in an arbitrary subgroup, even for negative degrees. -/
theorem degreeTwist_finite_order_mod_iff
    (N : Subgroup B) (s₁ s₂ : B) (hs₁ : ∀ w, Commute s₁ (ρ w))
    (hs₂ : ∀ w, Commute s₂ (ρ w)) (h12 : Commute s₁ s₂)
    (w₀ : weilSubgroup c) (hd0 : degInt c w₀ ≠ 0)
    (h₁ : ∃ m₁ : ℕ, 0 < m₁ ∧ (degreeTwist c ρ s₁ hs₁ w₀) ^ m₁ ∈ N) :
    (∃ m₂ : ℕ, 0 < m₂ ∧ (degreeTwist c ρ s₂ hs₂ w₀) ^ m₂ ∈ N) ↔
      (∃ m : ℕ, 0 < m ∧ (s₂ * s₁⁻¹) ^ m ∈ N) := by
  let d := -degInt c w₀
  have e : degreeTwist c ρ s₂ hs₂ w₀ =
      (s₂ * s₁⁻¹) ^ d * degreeTwist c ρ s₁ hs₁ w₀ := by
    rw [degreeTwist_apply, degreeTwist_apply, h12.symm.inv_right.mul_zpow, inv_zpow,
      mul_assoc, inv_mul_cancel_left]
  have hc : Commute ((s₂ * s₁⁻¹) ^ d) (degreeTwist c ρ s₁ hs₁ w₀) := by
    apply Commute.zpow_left
    exact ((h12.symm.mul_left (Commute.refl s₁).inv_left).zpow_right d).mul_right
      ((hs₂ w₀).mul_left (hs₁ w₀).inv_left)
  rw [e, pow_mem_mul_iff N hc h₁, pow_mem_zpow_iff N _ d (neg_ne_zero.mpr hd0)]

end Twists

end Liuxiv.WeilGroupDegree
