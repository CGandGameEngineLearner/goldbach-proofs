import Mathlib
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.CenterChar
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Bruhat

namespace V4ELCDS
noncomputable section

open scoped BigOperators Classical
open V4WTDU

/-! ### Part 0: Self-contained orthogonal coroot/center split on `X ⊗ ℚ` -/

section OrthSplit

variable {n r : ℕ}

def prQ (a b : Fin r → ℚ) : ℚ := ∑ i, a i * b i

def toRat (e : Fin r → ℤ) : Fin r → ℚ := fun j => (e j : ℚ)

lemma toRat_injective : Function.Injective (toRat (r := r)) := fun _ _ h =>
  funext fun j => Int.cast_injective (congrFun h j)

lemma toRat_add (a b : Fin r → ℤ) : toRat (a + b) = toRat a + toRat b := by
  funext j; simp [toRat]

lemma toRat_sub (a b : Fin r → ℤ) : toRat (a - b) = toRat a - toRat b := by
  funext j; simp [toRat]

lemma toRat_zsmul (c : ℤ) (a : Fin r → ℤ) : toRat (c • a) = (c : ℚ) • toRat a := by
  funext j; simp [toRat]

lemma toRat_nsmul (c : ℕ) (a : Fin r → ℤ) : toRat (c • a) = (c : ℚ) • toRat a := by
  funext j; simp [toRat]

lemma prQ_toRat (a b : Fin r → ℤ) : prQ (toRat a) (toRat b) = (pair a b : ℚ) := by
  simp [prQ, pair, toRat]

lemma prQ_add_right (a x y : Fin r → ℚ) : prQ a (x + y) = prQ a x + prQ a y := by
  simp [prQ, mul_add, Finset.sum_add_distrib]

lemma prQ_sub_right (a x y : Fin r → ℚ) : prQ a (x - y) = prQ a x - prQ a y := by
  simp [prQ, mul_sub, Finset.sum_sub_distrib]

lemma prQ_smul_right (a : Fin r → ℚ) (c : ℚ) (x : Fin r → ℚ) :
    prQ a (c • x) = c * prQ a x := by
  simp [prQ, Finset.mul_sum]; congr 1; ext i; ring

lemma prQ_sub_left (a b x : Fin r → ℚ) : prQ (a - b) x = prQ a x - prQ b x := by
  simp [prQ, sub_mul, Finset.sum_sub_distrib]

lemma prQ_smul_left (c : ℚ) (a x : Fin r → ℚ) : prQ (c • a) x = c * prQ a x := by
  simp [prQ, Finset.mul_sum, mul_assoc]

def BForm (w : Fin n → X r) (x y : Fin r → ℚ) : ℚ :=
  ∑ i, prQ (toRat (w i)) x * prQ (toRat (w i)) y

lemma BForm_symm (w : Fin n → X r) (x y : Fin r → ℚ) : BForm w x y = BForm w y x := by
  simp only [BForm]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma BForm_add_left (w : Fin n → X r) (x₁ x₂ y : Fin r → ℚ) :
    BForm w (x₁ + x₂) y = BForm w x₁ y + BForm w x₂ y := by
  simp only [BForm, prQ_add_right, add_mul, Finset.sum_add_distrib]

lemma BForm_sub_left (w : Fin n → X r) (x₁ x₂ y : Fin r → ℚ) :
    BForm w (x₁ - x₂) y = BForm w x₁ y - BForm w x₂ y := by
  simp only [BForm, prQ_sub_right, sub_mul, Finset.sum_sub_distrib]

lemma BForm_smul_left (w : Fin n → X r) (c : ℚ) (x y : Fin r → ℚ) :
    BForm w (c • x) y = c * BForm w x y := by
  simp only [BForm, prQ_smul_right, mul_assoc, Finset.mul_sum]

lemma BForm_add_right (w : Fin n → X r) (x y₁ y₂ : Fin r → ℚ) :
    BForm w x (y₁ + y₂) = BForm w x y₁ + BForm w x y₂ := by
  rw [BForm_symm, BForm_add_left, BForm_symm, BForm_symm w y₂]

lemma BForm_smul_right (w : Fin n → X r) (c : ℚ) (x y : Fin r → ℚ) :
    BForm w x (c • y) = c * BForm w x y := by
  rw [BForm_symm, BForm_smul_left, BForm_symm]

lemma BForm_neg_right (w : Fin n → X r) (x y : Fin r → ℚ) : BForm w x (-y) = -BForm w x y := by
  simpa using BForm_smul_right w (-1) x y

lemma BForm_self_eq_zero_iff (w : Fin n → X r)
    (hw_span : ∀ a : X r, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j) (x : Fin r → ℚ) :
    BForm w x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hzero : ∀ i : Fin n, prQ (toRat (w i)) x = 0 := fun i =>
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp hx i (Finset.mem_univ i))
    funext j
    obtain ⟨c, hc⟩ := hw_span (Pi.single j 1)
    have hxj : x j = ∑ i, (c i : ℚ) * prQ (toRat (w i)) x := by
      have h1 : x j = ∑ k, ((Pi.single j (1 : ℤ) : X r) k : ℚ) * x k := by simp [Pi.single_apply]
      rw [h1]
      simp_rw [hc, Int.cast_sum, Int.cast_mul, Finset.sum_mul, prQ, toRat, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hxj]
    exact Finset.sum_eq_zero fun i _ => by rw [hzero i, mul_zero]
  · rintro rfl; simp [BForm, prQ]

def VCoroot (D : Finset (X r × X r)) : Submodule ℚ (Fin r → ℚ) :=
  Submodule.span ℚ (toRat '' ((D.image Prod.snd : Finset (X r)) : Set (X r)))

def VCenter (D : Finset (X r × X r)) : Submodule ℚ (Fin r → ℚ) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {x | ∀ d ∈ D, prQ (toRat d.1) x = 0}
        fun {x y} hx hy d hd => by rw [prQ_add_right, hx d hd, hy d hd, add_zero])
      fun d _ => by simp [prQ])
    fun c {x} hx d hd => by rw [prQ_smul_right, hx d hd, mul_zero]

private def bformDualMap (w : Fin n → X r) (V : Submodule ℚ (Fin r → ℚ)) :
    (Fin r → ℚ) →ₗ[ℚ] Module.Dual ℚ V where
  toFun x :=
    { toFun := fun y => BForm w x y.val
      map_add' := fun y₁ y₂ => BForm_add_right w x y₁.val y₂.val
      map_smul' := fun c y => by simp [BForm_smul_right] }
  map_add' x₁ x₂ := by ext y; exact BForm_add_left w x₁ x₂ y.val
  map_smul' c x := by ext y; simp [BForm_smul_left]

private lemma bformDualRes_bijective (w : Fin n → X r)
    (hw_span : ∀ a : X r, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (V : Submodule ℚ (Fin r → ℚ)) :
    Function.Bijective ((bformDualMap w V).comp V.subtype) := by
  have hinj : Function.Injective ((bformDualMap w V).comp V.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : BForm w u.val u.val = 0 := congrArg (fun f : Module.Dual ℚ V => f u) hu
    exact Subtype.ext ((BForm_self_eq_zero_iff w hw_span u.val).mp h0)
  refine ⟨hinj, ?_⟩
  have hfin : Module.finrank ℚ V = Module.finrank ℚ (Module.Dual ℚ V) :=
    Subspace.dual_finrank_eq.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj

def projCoroot (w : Fin n → X r)
    (hw_span : ∀ a : X r, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset (X r × X r)) : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  (VCoroot D).subtype.comp
    ((LinearEquiv.ofBijective _ (bformDualRes_bijective w hw_span (VCoroot D))).symm.toLinearMap.comp
      (bformDualMap w (VCoroot D)))

def projCenter (w : Fin n → X r)
    (hw_span : ∀ a : X r, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset (X r × X r)) : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
  LinearMap.id - projCoroot w hw_span D

lemma projCoroot_mem (w : Fin n → X r)
    (hw_span : ∀ a : X r, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset (X r × X r)) (x : Fin r → ℚ) :
    projCoroot w hw_span D x ∈ VCoroot D := Submodule.coe_mem _

lemma projCoroot_BForm (w : Fin n → X r)
    (hw_span : ∀ a : X r, ∃ c : Fin n → ℤ, ∀ j, a j = ∑ i, c i * w i j)
    (D : Finset (X r × X r)) (x : Fin r → ℚ) {y : Fin r → ℚ} (hy : y ∈ VCoroot D) :
    BForm w (projCoroot w hw_span D x) y = BForm w x y := by
  let B_eq := LinearEquiv.ofBijective _ (bformDualRes_bijective w hw_span (VCoroot D))
  exact congrArg (fun f : Module.Dual ℚ (VCoroot D) => f ⟨y, hy⟩)
    (B_eq.apply_symm_apply (bformDualMap w (VCoroot D) x))

lemma BForm_refl_inv {R : Type} [Field R] [Infinite R]
    {G : Subgroup (Mat n R)ˣ} {w : Fin n → X r} {D : Finset (X r × X r)}
    (hG : md R G w D) {d : X r × X r} (hd : d ∈ D) (x y : Fin r → ℚ) :
    BForm w (x - prQ (toRat d.1) x • toRat d.2) (y - prQ (toRat d.1) y • toRat d.2) =
      BForm w x y := by
  obtain ⟨_, _, g, _, hg⟩ := (hG.2.2.2.2.2.2 d.1 d.2).mp hd
  have hdet : g.val.det ≠ 0 := by
    have h1 : g.val.det * g.inv.det = 1 := by rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h1
  rw [Matrix.det_apply] at hdet
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hnz : ∀ i : Fin n, g.val (π i) i ≠ 0 := by
    intro i hi; apply hπ
    have h0 : (∏ j : Fin n, g.val (π j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h0, smul_zero]
  have hev_inj : ∀ c : X r, (∀ t : Fin r → Rˣ, ev t c = 1) → c = 0 := by
    intro c hc; funext j; by_contra hcj
    have hm : 0 < (c j).natAbs := Int.natAbs_pos.mpr hcj
    have hroot : ∀ s : Rˣ, s.val ^ (c j).natAbs = 1 := by
      intro s
      have hs := hc (Function.update 1 j s)
      have hp : ev (Function.update (1 : Fin r → Rˣ) j s) c = s ^ c j := by
        unfold ev; rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hp] at hs
      rcases Int.natAbs_eq (c j) with hpos | hneg
      · rw [hpos, zpow_natCast] at hs
        have hval := congrArg Units.val hs; rwa [Units.val_pow_eq_pow_val] at hval
      · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hs
        have hval := congrArg Units.val hs; rwa [Units.val_pow_eq_pow_val] at hval
    let poly : Polynomial R := Polynomial.X ^ (c j).natAbs - 1
    have hpoly_ne : poly ≠ 0 := by
      intro h0; have hc0 := congrArg (fun p : Polynomial R => p.coeff (c j).natAbs) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ite_eq_left rfl, ite_eq_right hm.ne', sub_zero, Polynomial.coeff_zero] at hc0
      exact one_ne_zero hc0
    have hinf : (Set.range (fun s : Rˣ => s.val)).Infinite := by
      have hcompl : ({(0 : R)}ᶜ : Set R).Infinite := by
        rw [Set.compl_eq_univ_sdiff]; exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
      let _ : Infinite ({(0 : R)}ᶜ : Set R) := hcompl.to_subtype
      have : Infinite Rˣ :=
        Infinite.of_injective (fun u : ({(0 : R)}ᶜ : Set R) => Units.mk0 u.val u.property)
          (fun _ _ h => Subtype.ext (congrArg Units.val h))
      exact Set.infinite_range_of_injective Units.val_injective
    exact hinf ((Finset.finite_toSet poly.roots.toFinset).subset (by
      rintro _ ⟨s, rfl⟩; simp [poly, Polynomial.mem_roots hpoly_ne, hroot s]))
  have hwt : ∀ i : Fin n, w i = w (π i) - pair (w (π i)) d.2 • d.1 := by
    intro i; apply sub_eq_zero.mp; apply hev_inj; intro t
    have hmul : g.val * T w t = T w (fun l => t l / ev t d.1 ^ d.2 l) * g.val := by
      calc g.val * T w t = (g.val * T w t * g.inv) * g.val := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, g.inv_val, Matrix.mul_one]
        _ = _ := by rw [hg t]
    have hent := congrArg (fun M : Mat n R => M (π i) i) hmul
    simp only [T, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
    have heq_u : ev t (w i) = ev (fun l => t l / ev t d.1 ^ d.2 l) (w (π i)) :=
      Units.ext (mul_left_cancel₀ (hnz i) (hent.trans (mul_comm _ _)))
    have hrhs : ev (fun l => t l / ev t d.1 ^ d.2 l) (w (π i)) =
        ev t (w (π i) - pair (w (π i)) d.2 • d.1) := by
      unfold ev
      have h1 : ∀ l, (t l / (∏ a, t a ^ d.1 a) ^ d.2 l) ^ w (π i) l =
          t l ^ w (π i) l * ((∏ a, t a ^ d.1 a) ^ (-(w (π i) l * d.2 l))) := by
        intro l; rw [div_eq_mul_inv, mul_zpow, inv_zpow, ← zpow_neg, ← zpow_mul]; congr 2; ring
      simp_rw [h1, Finset.prod_mul_distrib]
      rw [TcV.powers]
      have hsum : (∑ l, -(w (π i) l * d.2 l)) = -(pair (w (π i)) d.2) := by
        simp [pair, Finset.sum_neg_distrib]
      rw [hsum, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_mul, ← zpow_add]
      congr 1; change w (π i) l + d.1 l * -pair (w (π i)) d.2 = w (π i) l - pair (w (π i)) d.2 * d.1 l; ring
    rw [hrhs] at heq_u
    have hev_sub' : ∀ a b : X r, ev t (a - b) = ev t a / ev t b := fun a b => by
      simp [ev, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [hev_sub', heq_u, div_self']
  have hpair : ∀ (i : Fin n) (z : Fin r → ℚ),
      prQ (toRat (w (π i))) (z - prQ (toRat d.1) z • toRat d.2) = prQ (toRat (w i)) z := by
    intro i z
    rw [prQ_sub_right, prQ_smul_right, prQ_toRat, hwt i, toRat_sub, toRat_zsmul,
      prQ_sub_left, prQ_smul_left]; ring
  unfold BForm
  rw [← Equiv.sum_comp π]
  exact Finset.sum_congr rfl fun i _ => by rw [hpair i x, hpair i y]

lemma projCenter_mem_center {R : Type} [Field R] [Infinite R]
    {G : Subgroup (Mat n R)ˣ} {w : Fin n → X r} {D : Finset (X r × X r)}
    (hG : md R G w D) (x : Fin r → ℚ) :
    projCenter w hG.2.2.2.1 D x ∈ VCenter D := by
  intro d hd
  have h2 : prQ (toRat d.1) (toRat d.2) = 2 := by
    rw [prQ_toRat]; exact_mod_cast ((hG.2.2.2.2.2.2 d.1 d.2).mp hd).2.1
  have hd2_ne : toRat d.2 ≠ 0 := fun h0 => by rw [h0] at h2; simp [prQ] at h2
  have hBpos : 0 < BForm w (toRat d.2) (toRat d.2) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (Ne.symm (mt (BForm_self_eq_zero_iff w hG.2.2.2.1 _).mp hd2_ne))
  have hprop : ∀ z : Fin r → ℚ, 2 * BForm w z (toRat d.2) =
      prQ (toRat d.1) z * BForm w (toRat d.2) (toRat d.2) := by
    intro z
    have hinv := BForm_refl_inv hG hd z (toRat d.2)
    have hsd2 : toRat d.2 - prQ (toRat d.1) (toRat d.2) • toRat d.2 = -toRat d.2 := by
      rw [h2]; funext j; simp; ring
    rw [hsd2, BForm_neg_right, BForm_sub_left, BForm_smul_left] at hinv; linarith
  have horth : BForm w (projCenter w hG.2.2.2.1 D x) (toRat d.2) = 0 := by
    change BForm w (x - projCoroot w hG.2.2.2.1 D x) (toRat d.2) = 0
    have hmem : toRat d.2 ∈ VCoroot D :=
      Submodule.subset_span ⟨d.2, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd), rfl⟩
    rw [BForm_sub_left, projCoroot_BForm w hG.2.2.2.1 D x hmem, sub_self]
  have hp := hprop (projCenter w hG.2.2.2.1 D x)
  rw [horth, mul_zero] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_right (ne_of_gt hBpos)

/-- Bounded-denominator integral split `M • e = e_c + e_z` into coroot and central parts. -/
theorem orth_split_coroot_center_simple {R : Type} [Field R] [Infinite R]
    {G : Subgroup (Mat n R)ˣ} {w : Fin n → X r} {D : Finset (X r × X r)}
    (hG : md R G w D) :
    ∃ M : ℕ, 0 < M ∧ ∀ e : X r, ∃ (e_c e_z : X r),
      M • e = e_c + e_z ∧
      (∀ d ∈ D, pair d.1 e_z = 0) ∧
      toRat e_c ∈ VCoroot D := by
  let P := projCenter w hG.2.2.2.1 D
  let M : ℕ := ∏ j : Fin r, ∏ k : Fin r, (P (Pi.single j (1 : ℚ)) k).den
  have hM_pos : 0 < M := Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => Rat.den_pos _
  refine ⟨M, hM_pos, fun e => ?_⟩
  have hdvd : ∀ j k : Fin r, (P (Pi.single j (1 : ℚ)) k).den ∣ M := fun j k =>
    dvd_trans (Finset.dvd_prod_of_mem (fun k' : Fin r => (P (Pi.single j (1 : ℚ)) k').den) (Finset.mem_univ k))
      (Finset.dvd_prod_of_mem (fun j' : Fin r => ∏ k' : Fin r, (P (Pi.single j' (1 : ℚ)) k').den) (Finset.mem_univ j))
  let e_z : X r := fun k =>
    ∑ j : Fin r, e j * (((M / (P (Pi.single j (1 : ℚ)) k).den : ℕ) : ℤ) * (P (Pi.single j (1 : ℚ)) k).num)
  have hez_rat : toRat e_z = (M : ℚ) • P (toRat e) := by
    have hdecomp : toRat e = ∑ j : Fin r, (e j : ℚ) • Pi.single j (1 : ℚ) := by
      funext m; simp [toRat, Finset.sum_apply, Pi.single_apply]
    funext k
    change (e_z k : ℚ) = (M : ℚ) * (P (toRat e) k)
    rw [hdecomp, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, e_z,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun j _ => ?_
    set q := P (Pi.single j (1 : ℚ)) k
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos q).ne'
    have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
      symm; calc q * (q.den : ℚ) = (q.num : ℚ) / (q.den : ℚ) * (q.den : ℚ) := by rw [Rat.num_div_den]
        _ = (q.num : ℚ) := div_mul_cancel₀ _ hden_ne
    have hmul_den : ((M / q.den : ℕ) : ℚ) * (q.num : ℚ) = (M : ℚ) * q := by
      rw [hq]
      calc ((M / q.den : ℕ) : ℚ) * (q * (q.den : ℚ))
          = q * (((M / q.den) * q.den : ℕ) : ℚ) := by rw [Nat.cast_mul]; ring
        _ = (M : ℚ) * q := by rw [Nat.div_mul_cancel (hdvd j k)]; ring
    rw [hmul_den]; ring
  let e_c : X r := M • e - e_z
  refine ⟨e_c, e_z, (sub_add_cancel _ _).symm, ?_, ?_⟩
  · intro d hd
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, ← prQ_toRat, hez_rat, prQ_smul_right,
      projCenter_mem_center hG (toRat e) d hd, mul_zero]
  · have hec_rat : toRat e_c = (M : ℚ) • projCoroot w hG.2.2.2.1 D (toRat e) := by
      rw [show e_c = M • e - e_z from rfl, toRat_sub, toRat_nsmul, hez_rat, ← smul_sub]
      simp [P, projCenter]
    rw [hec_rat]
    exact Submodule.smul_mem _ _ (projCoroot_mem w hG.2.2.2.1 D (toRat e))

end OrthSplit

/-! ### Part 1: Block-determinant characters on a reductive matrix group `L₀` -/

section BlockDet

variable {n r : ℕ} {k : Type} [Field k]

/-- Two indices lie in the same central-torus weight block if every vector orthogonal
to all roots `d.2` (`d ∈ D₀`) pairs identically with `u i` and `u j`. -/
def blockRel (u : Fin n → X r) (D₀ : Finset (X r × X r)) (i j : Fin n) : Prop :=
  ∀ e : X r, (∀ d ∈ D₀, pair d.2 e = 0) → pair (u i) e = pair (u j) e

lemma blockRel_refl (u : Fin n → X r) (D₀ : Finset (X r × X r)) (i : Fin n) :
    blockRel u D₀ i i := fun _ _ => rfl

lemma blockRel_symm {u : Fin n → X r} {D₀ : Finset (X r × X r)} {i j : Fin n}
    (h : blockRel u D₀ i j) : blockRel u D₀ j i := fun e he => (h e he).symm

lemma blockRel_trans {u : Fin n → X r} {D₀ : Finset (X r × X r)} {i j l : Fin n}
    (h1 : blockRel u D₀ i j) (h2 : blockRel u D₀ j l) : blockRel u D₀ i l :=
  fun e he => (h1 e he).trans (h2 e he)

def blockSet (u : Fin n → X r) (D₀ : Finset (X r × X r)) (i₀ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (blockRel u D₀ i₀)

lemma mem_blockSet_self (u : Fin n → X r) (D₀ : Finset (X r × X r)) (i₀ : Fin n) :
    i₀ ∈ blockSet u D₀ i₀ := by
  simp [blockSet, blockRel_refl]

def blockSum (u : Fin n → X r) (D₀ : Finset (X r × X r)) (i₀ : Fin n) : X r :=
  ∑ i ∈ blockSet u D₀ i₀, u i

lemma pair_blockSum_of_orth (u : Fin n → X r) (D₀ : Finset (X r × X r)) (i₀ : Fin n)
    {e : X r} (he : ∀ d ∈ D₀, pair d.2 e = 0) :
    pair (blockSum u D₀ i₀) e = ((blockSet u D₀ i₀).card : ℤ) * pair (u i₀) e := by
  unfold blockSum pair
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ i ∈ blockSet u D₀ i₀, (∑ j, u i j * e j) = pair (u i₀) e := by
    intro i hi
    have hrel : blockRel u D₀ i₀ i := (Finset.mem_filter.mp hi).2
    exact (hrel e he).symm
  calc ∑ i ∈ blockSet u D₀ i₀, ∑ j, u i j * e j
      = ∑ _i ∈ blockSet u D₀ i₀, pair (u i₀) e := Finset.sum_congr rfl h1
    _ = ((blockSet u D₀ i₀).card : ℤ) * pair (u i₀) e := by simp [pair]

lemma block_entry_zero [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap))
    {x : (Mat n k)ˣ} (hx : x ∈ L₀) {i j : Fin n} (hne : ¬ blockRel u D₀ i j) :
    x.val i j = 0 := by
  unfold blockRel at hne
  push Not at hne
  obtain ⟨e, he, hpair⟩ := hne
  have he' : ∀ d ∈ D₀.image Prod.swap, pair d.1 e = 0 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨d', hd', rfl⟩
    exact he d' hd'
  exact central_of_orth_roots_entries n r k L₀ u (D₀.image Prod.swap) hL₀ e he' x hx i j hpair

lemma submatrix_mul_of_block [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap)) (i₀ : Fin n)
    (x y : L₀) :
    ((x * y).val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
      (fun a : blockSet u D₀ i₀ => a.val)) =
    (x.val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
      (fun a : blockSet u D₀ i₀ => a.val)) *
    (y.val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
      (fun a : blockSet u D₀ i₀ => a.val)) := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Subgroup.coe_mul, Units.val_mul]
  have hcoe : (∑ j : blockSet u D₀ i₀, x.val.val a.val j.val * y.val.val j.val b.val) =
      ∑ l ∈ blockSet u D₀ i₀, x.val.val a.val l * y.val.val l b.val :=
    Finset.sum_coe_sort (blockSet u D₀ i₀) (fun l => x.val.val a.val l * y.val.val l b.val)
  rw [hcoe]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro l _ hl
  have hne : ¬ blockRel u D₀ a.val l := by
    intro hrel
    apply hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,
      blockRel_trans (Finset.mem_filter.mp a.property).2 hrel⟩
  rw [block_entry_zero hL₀ x.property hne, zero_mul]

/-- The block-determinant character `detBlock i₀ : L₀ →* kˣ`. -/
def detBlock [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap)) (i₀ : Fin n) : L₀ →* kˣ where
  toFun x :=
    { val := (x.val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
        (fun a : blockSet u D₀ i₀ => a.val)).det
      inv := (x⁻¹.val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
        (fun a : blockSet u D₀ i₀ => a.val)).det
      val_inv := by
        rw [← Matrix.det_mul, ← submatrix_mul_of_block hL₀ i₀ x x⁻¹, mul_inv_cancel]
        have h1 : ((1 : L₀).val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
            (fun a : blockSet u D₀ i₀ => a.val)) = 1 := by
          ext a b
          simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one, Matrix.one_apply,
            Subtype.ext_iff]
        rw [h1, Matrix.det_one]
      inv_val := by
        rw [← Matrix.det_mul, ← submatrix_mul_of_block hL₀ i₀ x⁻¹ x, inv_mul_cancel]
        have h1 : ((1 : L₀).val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
            (fun a : blockSet u D₀ i₀ => a.val)) = 1 := by
          ext a b
          simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one, Matrix.one_apply,
            Subtype.ext_iff]
        rw [h1, Matrix.det_one] }
  map_one' := by
    apply Units.ext
    change ((1 : L₀).val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
      (fun a : blockSet u D₀ i₀ => a.val)).det = 1
    have h1 : ((1 : L₀).val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
        (fun a : blockSet u D₀ i₀ => a.val)) = 1 := by
      ext a b
      simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one, Matrix.one_apply,
        Subtype.ext_iff]
    rw [h1, Matrix.det_one]
  map_mul' x y := by
    apply Units.ext
    change ((x * y).val.val.submatrix _ _).det = _ * _
    rw [submatrix_mul_of_block hL₀ i₀ x y, Matrix.det_mul]

lemma detBlock_val [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap)) (i₀ : Fin n) (x : L₀) :
    (detBlock hL₀ i₀ x).val =
      (x.val.val.submatrix (fun a : blockSet u D₀ i₀ => a.val)
        (fun a : blockSet u D₀ i₀ => a.val)).det := rfl

lemma detBlock_torus [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap)) (i₀ : Fin n)
    (t : Fin r → kˣ) (g : L₀) (hg : g.val.val = T u t) :
    detBlock hL₀ i₀ g = ev t (blockSum u D₀ i₀) := by
  apply Units.ext
  rw [detBlock_val, hg]
  have hdiag : (T u t).submatrix (fun a : blockSet u D₀ i₀ => a.val)
      (fun a : blockSet u D₀ i₀ => a.val) =
      Matrix.diagonal (fun a : blockSet u D₀ i₀ => (ev t (u a.val)).val) := by
    ext a b
    simp only [Matrix.submatrix_apply, T, Matrix.diagonal_apply, Subtype.ext_iff]
  rw [hdiag, Matrix.det_diagonal]
  have hcoe : (∏ a : blockSet u D₀ i₀, (ev t (u a.val)).val) =
      ∏ i ∈ blockSet u D₀ i₀, (ev t (u i)).val :=
    Finset.prod_coe_sort (blockSet u D₀ i₀) (fun i => (ev t (u i)).val)
  rw [hcoe]
  unfold blockSum ev
  rw [Units.coe_prod]
  simp_rw [Units.coe_prod, Units.val_zpow_eq_zpow_val]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.sum_apply, ← Units.val_zpow_eq_zpow_val]
  have hp : (∏ i ∈ blockSet u D₀ i₀, (t j).val ^ u i j) =
      ((∏ i ∈ blockSet u D₀ i₀, t j ^ u i j) : kˣ).val := by
    rw [Units.coe_prod]
    exact Finset.prod_congr rfl fun i _ => (Units.val_zpow_eq_zpow_val (t j) (u i j)).symm
  rw [hp]
  congr 1
  generalize blockSet u D₀ i₀ = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

lemma detBlock_continuousOn {k' : Type} [NormedField k'] [IsAlgClosed k']
    {L₀ : Subgroup (Mat n k')ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k' L₀ u (D₀.image Prod.swap)) (i₀ : Fin n)
    {Γ : Type*} [TopologicalSpace Γ] {S : Set Γ} {ρ : Γ → L₀}
    (hcont : ∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) S) :
    ContinuousOn (fun g => (detBlock hL₀ i₀ (ρ g)).val) S := by
  have heq : (fun g => (detBlock hL₀ i₀ (ρ g)).val) =
      fun g => ∑ σ : Equiv.Perm (blockSet u D₀ i₀),
        ((Equiv.Perm.sign σ : ℤ) : k') * ∏ a : blockSet u D₀ i₀, (ρ g).val.val (σ a).val a.val := by
    funext g
    rw [detBlock_val, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [heq]
  have hsum_cont : ∀ (s : Finset (Equiv.Perm (blockSet u D₀ i₀))),
      ContinuousOn (fun g => ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : k') *
        ∏ a : blockSet u D₀ i₀, (ρ g).val.val (σ a).val a.val) S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert σ s hσ ih =>
      simp_rw [Finset.sum_insert hσ]
      refine ContinuousOn.add (continuousOn_const.mul ?_) ih
      have hprod_cont : ∀ (t : Finset (blockSet u D₀ i₀)),
          ContinuousOn (fun g => ∏ a ∈ t, (ρ g).val.val (σ a).val a.val) S := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert a t ha iht =>
          simp_rw [Finset.prod_insert ha]
          exact (hcont (σ a).val a.val).mul iht
      exact hprod_cont Finset.univ
  exact hsum_cont Finset.univ

lemma blockSum_orth_coroots [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap)) (i₀ : Fin n)
    {d : X r × X r} (hd : d ∈ D₀) :
    pair (blockSum u D₀ i₀) d.1 = 0 := by
  have hd_swap : (d.2, d.1) ∈ D₀.image Prod.swap :=
    Finset.mem_image.mpr ⟨d, hd, rfl⟩
  obtain ⟨⟨hd2_ne, _⟩, _, g, _, hg⟩ := (hL₀.2.2.2.2.2.2 d.2 d.1).mp hd_swap
  have hdet : g.val.det ≠ 0 := by
    have h1 : g.val.det * g.inv.det = 1 := by rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h1
  rw [Matrix.det_apply] at hdet
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hnz : ∀ i : Fin n, g.val (π i) i ≠ 0 := by
    intro i hi; apply hπ
    have h0 : (∏ j : Fin n, g.val (π j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h0, smul_zero]
  have hev_inj : ∀ c : X r, (∀ t : Fin r → kˣ, ev t c = 1) → c = 0 := by
    intro c hc; funext j; by_contra hcj
    have hm : 0 < (c j).natAbs := Int.natAbs_pos.mpr hcj
    have hroot : ∀ s : kˣ, s.val ^ (c j).natAbs = 1 := by
      intro s
      have hs := hc (Function.update 1 j s)
      have hp : ev (Function.update (1 : Fin r → kˣ) j s) c = s ^ c j := by
        unfold ev; rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hp] at hs
      rcases Int.natAbs_eq (c j) with hpos | hneg
      · rw [hpos, zpow_natCast] at hs
        have hval := congrArg Units.val hs; rwa [Units.val_pow_eq_pow_val] at hval
      · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hs
        have hval := congrArg Units.val hs; rwa [Units.val_pow_eq_pow_val] at hval
    let poly : Polynomial k := Polynomial.X ^ (c j).natAbs - 1
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : Polynomial k => p.coeff (c j).natAbs) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ite_eq_left rfl, ite_eq_right hm.ne', sub_zero, Polynomial.coeff_zero] at hc0
      exact one_ne_zero hc0
    have hinf : (Set.range (fun s : kˣ => s.val)).Infinite := by
      have hcompl : ({(0 : k)}ᶜ : Set k).Infinite := by
        rw [Set.compl_eq_univ_sdiff]; exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
      let _ : Infinite ({(0 : k)}ᶜ : Set k) := hcompl.to_subtype
      have : Infinite kˣ :=
        Infinite.of_injective (fun u : ({(0 : k)}ᶜ : Set k) => Units.mk0 u.val u.property)
          (fun _ _ h => Subtype.ext (congrArg Units.val h))
      exact Set.infinite_range_of_injective Units.val_injective
    have hsub : Set.range (fun s : kˣ => s.val) ⊆ (poly.roots.toFinset : Set k) := by
      rintro _ ⟨s, rfl⟩
      simp [poly, Polynomial.mem_roots hpoly_ne, hroot s]
    exact hinf ((Finset.finite_toSet _).subset hsub)
  have hwt : ∀ i : Fin n, u i = u (π i) - pair (u (π i)) d.1 • d.2 := by
    intro i; apply sub_eq_zero.mp; apply hev_inj; intro t
    have hmul : g.val * T u t = T u (fun l => t l / ev t d.2 ^ d.1 l) * g.val := by
      calc g.val * T u t = (g.val * T u t * g.inv) * g.val := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, g.inv_val, Matrix.mul_one]
        _ = _ := by rw [hg t]
    have hent := congrArg (fun M : Mat n k => M (π i) i) hmul
    simp only [T, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
    have heq_u : ev t (u i) = ev (fun l => t l / ev t d.2 ^ d.1 l) (u (π i)) :=
      Units.ext (mul_left_cancel₀ (hnz i) (hent.trans (mul_comm _ _)))
    have hrhs : ev (fun l => t l / ev t d.2 ^ d.1 l) (u (π i)) =
        ev t (u (π i) - pair (u (π i)) d.1 • d.2) := by
      unfold ev
      have h1 : ∀ l, (t l / (∏ a, t a ^ d.2 a) ^ d.1 l) ^ u (π i) l =
          t l ^ u (π i) l * ((∏ a, t a ^ d.2 a) ^ (-(u (π i) l * d.1 l))) := by
        intro l; rw [div_eq_mul_inv, mul_zpow, inv_zpow, ← zpow_neg, ← zpow_mul]; congr 2; ring
      simp_rw [h1, Finset.prod_mul_distrib]
      rw [TcV.powers]
      have hsum : (∑ l, -(u (π i) l * d.1 l)) = -(pair (u (π i)) d.1) := by
        simp [pair, Finset.sum_neg_distrib]
      rw [hsum, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_mul, ← zpow_add]
      congr 1; change u (π i) l + d.2 l * -pair (u (π i)) d.1 = u (π i) l - pair (u (π i)) d.1 * d.2 l
      ring
    rw [hrhs] at heq_u
    have hev_sub' : ∀ a b : X r, ev t (a - b) = ev t a / ev t b := fun a b => by
      simp [ev, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [hev_sub', heq_u, div_self']
  have hπ_mem : ∀ i, i ∈ blockSet u D₀ i₀ ↔ π i ∈ blockSet u D₀ i₀ := by
    intro i
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hrel : blockRel u D₀ i (π i) := by
      intro e he
      rw [hwt i]
      unfold pair
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      have h0 : ∑ l, d.2 l * e l = 0 := he d hd
      rw [h0, mul_zero, sub_zero]
    exact ⟨fun h => blockRel_trans h hrel, fun h => blockRel_trans h (blockRel_symm hrel)⟩
  have hsum_eq : blockSum u D₀ i₀ =
      blockSum u D₀ i₀ - pair (blockSum u D₀ i₀) d.1 • d.2 := by
    have hbij : ∑ i ∈ blockSet u D₀ i₀, u (π i) = blockSum u D₀ i₀ := by
      unfold blockSum
      refine Finset.sum_bij (fun i _ => π i) (fun i hi => (hπ_mem i).mp hi)
        (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, (hπ_mem (π.symm j)).mpr (by simpa using hj), by simp⟩)
        (fun _ _ => rfl)
    have hbij2 : ∑ i ∈ blockSet u D₀ i₀, pair (u (π i)) d.1 = pair (blockSum u D₀ i₀) d.1 := by
      have h1 : ∑ i ∈ blockSet u D₀ i₀, pair (u (π i)) d.1 =
          ∑ j ∈ blockSet u D₀ i₀, pair (u j) d.1 :=
        Finset.sum_bij (fun i _ => π i) (fun i hi => (hπ_mem i).mp hi)
          (fun _ _ _ _ h => π.injective h)
          (fun j hj => ⟨π.symm j, (hπ_mem (π.symm j)).mpr (by simpa using hj), by simp⟩)
          (fun _ _ => rfl)
      rw [h1]
      unfold blockSum pair
      simp_rw [Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    calc blockSum u D₀ i₀
        = ∑ i ∈ blockSet u D₀ i₀, (u (π i) - pair (u (π i)) d.1 • d.2) :=
          Finset.sum_congr rfl fun i _ => hwt i
      _ = (∑ i ∈ blockSet u D₀ i₀, u (π i)) -
          (∑ i ∈ blockSet u D₀ i₀, pair (u (π i)) d.1) • d.2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_smul]
      _ = blockSum u D₀ i₀ - pair (blockSum u D₀ i₀) d.1 • d.2 := by rw [hbij, hbij2]
  have hzero : pair (blockSum u D₀ i₀) d.1 • d.2 = 0 := by
    have h1 : blockSum u D₀ i₀ - (blockSum u D₀ i₀ - pair (blockSum u D₀ i₀) d.1 • d.2) = 0 := by
      rw [← hsum_eq, sub_self]
    simpa only [sub_sub_cancel] using h1
  by_contra hne
  apply hd2_ne
  funext j
  have hj := congrFun hzero j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_left hne

end BlockDet

/-! ### Part 2: `L₀ / (Z(L₀)° · [L₀, L₀])` is finite & block determinants detect finiteness mod `[L₀, L₀]` -/

section CommutatorFiniteness

variable {n r : ℕ} {k : Type} [Field k]

/-- Bridge from `V4WTDU.md` to `LiuWeyl` axioms for Bruhat decomposition. -/
def ptsOf (L₀ : Subgroup (Mat n k)ˣ) : Set (Mat n k) := {x | ∃ g ∈ L₀, g.val = x}

lemma model_groupData (L₀ : Subgroup (Mat n k)ˣ) : LiuWeyl.WY.GroupData (ptsOf L₀) :=
  TcV.gd L₀

lemma model_irred {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md k L₀ u D') : LiuWeyl.WG.irred (ptsOf L₀) := by
  intro f g hv
  have hh := (TcV.van_up (G := L₀) _).mpr hv
  rw [map_mul] at hh
  exact (h.1 _ _ hh).imp (TcV.van_up (G := L₀) _).mp (TcV.van_up (G := L₀) _).mp

lemma model_closed {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md k L₀ u D') : LiuWeyl.WG.closed (ptsOf L₀) := by
  intro x hx hp
  refine ⟨hx.unit, h.2.1 _ ?_, rfl⟩
  intro f hf
  have he := TcV.vanPair hp hx f hf
  rw [TcV.pairEv, MvPolynomial.aeval_eq_eval, ← hx.unit_spec, TcV.un_inv] at he
  exact he

lemma model_maxT {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md k L₀ u D') : LiuWeyl.WG.maxT (ptsOf L₀) := by
  rintro _ ⟨g, hg, rfl⟩ hf
  obtain ⟨t, e⟩ := h.2.2.2.2.2.1 g hg (fun a => hf _ ⟨h.2.2.2.2.1 a,
    fun i j l => Matrix.diagonal_apply_ne _ l⟩)
  exact ⟨⟨g, hg, rfl⟩, by rw [e]; exact fun i j l => Matrix.diagonal_apply_ne _ l⟩

lemma model_torusParam {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md k L₀ u D') : LiuWeyl.WG.torusParam (ptsOf L₀) := by
  have is_co (s : Fin r) : LiuWeyl.WY.co (ptsOf L₀) (fun i => u i s) := by
    intro c
    let t (j : Fin r) := if j = s then c else 1
    have he : T u t = LiuWeyl.WY.pt (fun i => u i s) c := by simp [T, ev, t, LiuWeyl.WY.pt, ite_pow]
    rw [← he]; exact h.2.2.2.2.1 t
  intro x hx
  obtain ⟨⟨g, hg, rfl⟩, hd⟩ := hx
  obtain ⟨t, ht⟩ := h.2.2.2.2.2.1 g hg (fun a => by
    rw [LiuWeyl.WY.diag_eq hd, T]; change _ * _ = _ * _
    simp only [Matrix.diagonal_mul_diagonal, mul_comm])
  refine ⟨r, t, fun j i => u i j, is_co, fun i => ?_⟩
  rw [ht, T, Matrix.diagonal_apply_eq]
  exact map_prod (Units.coeHom k) (fun j => t j ^ u i j) Finset.univ

lemma model_reductive {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md k L₀ u D') : LiuWeyl.WC.Reductive (ptsOf L₀) := by
  intro N hN
  let M : Subgroup L₀ :=
    { carrier := {x | x.val.val ∈ N}
      one_mem' := N.one_mem
      mul_mem' := fun ha hb => N.mul_mem ha hb
      inv_mem' := fun {a} ha => by
        change a.val.inv ∈ N; rw [← TcV.un_inv]; exact (hN _ ha).2.1 }
  have hn : M.Normal := ⟨fun x hx y => by
    change y.val.val * x.val.val * y.val.inv ∈ N
    rw [← TcV.un_inv]; exact (hN _ hx).2.2.2 _ ⟨y.val, y.property, rfl⟩⟩
  have he := h.2.2.1 M hn (fun x hx => (hN _ hx).2.2.1)
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (hN _ hx).1
  have hmem : (⟨g, hg⟩ : L₀) ∈ M := hx
  rw [he, Subgroup.mem_bot] at hmem
  exact congrArg (fun y : L₀ => y.val.val) hmem

/-- Every strictly upper-triangular unipotent element of `L₀` lies in `commutator L₀`
(in characteristic 0 over an algebraically closed field, via `c ^ m = 2`). -/
theorem unipotent_mem_commutator [CharZero k] [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {v : Fin n → ℤ}
    (hv : ∀ c : kˣ, ∃ t : L₀, t.val.val = LiuWeyl.WY.pt v c) :
    ∀ g : L₀, LiuWeyl.WN.High v 1 (g.val.val - 1) → g ∈ commutator L₀ := by
  have step : ∀ (m : ℕ), 1 ≤ m → ∀ g : L₀,
      LiuWeyl.WN.High v (m : ℤ) (g.val.val - 1) →
      ∃ h : L₀, h ∈ commutator L₀ ∧
        LiuWeyl.WN.High v ((m + 1 : ℕ) : ℤ) ((g * h⁻¹).val.val - 1) := by
    intro m hm g hg
    obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) hm
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0; rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp hm)] at hc₀
      exact (by norm_num : (2 : k) ≠ 0) hc₀.symm
    let c : kˣ := Units.mk0 c₀ hc₀_ne
    have hcm : (c ^ (m : ℤ)).val = (2 : k) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact hc₀
    obtain ⟨t, ht⟩ := hv c
    let w : L₀ := t * g * t⁻¹ * g⁻¹
    have hw_comm : w ∈ commutator L₀ := Subgroup.commutator_mem_commutator
      (Subgroup.mem_top t) (Subgroup.mem_top g)
    have hdiag_g : ∀ i, g.val.val i i = 1 := by
      intro i
      have h0 := hg i i (by omega)
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h0
      exact h0
    have hoff_g : ∀ i j, v i - v j < (m : ℤ) → i ≠ j → g.val.val i j = 0 := by
      intro i j hlt hne
      have h0 := hg i j hlt
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h0
      exact h0
    have hg_inv_high : LiuWeyl.WN.High v (m : ℤ) (g⁻¹.val.val - 1) := by
      -- Prove by strong induction on `v i - v j` that `g⁻¹` is also in `U_m`.
      have hhi0 : LiuWeyl.WN.High v 0 g.val.val := by
        intro i j hlt
        exact hoff_g i j (by omega) (fun h => by subst h; omega)
      have hinv0 : LiuWeyl.WN.High v 0 g⁻¹.val.val := by
        change LiuWeyl.WN.High v 0 g.val.inv
        rw [← TcV.un_inv]
        exact hhi0.inv g.val.isUnit
      intro i j hlt
      by_cases hlt0 : v i - v j < 0
      · have hne : i ≠ j := fun h => by subst h; omega
        rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, hinv0 i j hlt0]
      · have hle : 0 ≤ v i - v j := not_lt.mp hlt0
        -- Strong induction on `(v i - v j).toNat`
        have aux : ∀ d : ℕ, ∀ i j : Fin n, v i - v j = (d : ℤ) → (d : ℤ) < (m : ℤ) →
            (g⁻¹.val.val - 1) i j = 0 := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ih =>
            intro i j hdiff hdm
            have hmul : (g.val.val * g⁻¹.val.val) i j = (1 : Mat n k) i j := by
              change (g.val.val * g.val.inv) i j = _; rw [g.val.val_inv]
            rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
            · rw [hdiag_g i, one_mul] at hmul
              rw [Matrix.sub_apply, hmul, sub_self]
            · intro l _ hli
              by_cases hil : v i - v l < (m : ℤ)
              · rw [hoff_g i l hil hli.symm, zero_mul]
              · have hlj : v l - v j < 0 := by omega
                rw [hinv0 l j hlj, mul_zero]
            · intro h; exact (h (Finset.mem_univ i)).elim
        exact aux (v i - v j).toNat i j (Int.toNat_of_nonneg hle).symm (by omega)
    have hmul_Um : ∀ (A B : Mat n k),
        LiuWeyl.WN.High v (m : ℤ) (A - 1) → LiuWeyl.WN.High v (m : ℤ) (B - 1) →
        LiuWeyl.WN.High v (m : ℤ) (A * B - 1) ∧
        ∀ i j, v i - v j = (m : ℤ) → (A * B) i j = A i j + B i j := by
      intro A B hA hB
      have hAd : ∀ i, A i i = 1 := fun i => sub_eq_zero.mp (by simpa using hA i i (by omega))
      have hBd : ∀ i, B i i = 1 := fun i => sub_eq_zero.mp (by simpa using hB i i (by omega))
      have hAo : ∀ i j, v i - v j < (m : ℤ) → i ≠ j → A i j = 0 := fun i j hlt hne => by
        simpa [Matrix.one_apply_ne hne] using hA i j hlt
      have hBo : ∀ i j, v i - v j < (m : ℤ) → i ≠ j → B i j = 0 := fun i j hlt hne => by
        simpa [Matrix.one_apply_ne hne] using hB i j hlt
      constructor
      · intro i j hlt
        rw [Matrix.sub_apply, Matrix.mul_apply]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · rw [hAd i, hBd i, mul_one, Matrix.one_apply_eq, sub_self]
          · intro l _ hli
            by_cases hil : v i - v l < (m : ℤ)
            · rw [hAo i l hil hli.symm, zero_mul]
            · rw [hBo l i (by omega) hli, mul_zero]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · rw [Matrix.one_apply_ne hij, sub_zero]
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hli : l = i
          · rw [hli, hBo i j hlt hij, mul_zero]
          · by_cases hlj : l = j
            · rw [hlj, hAo i j hlt hij, zero_mul]
            · by_cases hil : v i - v l < (m : ℤ)
              · rw [hAo i l hil (Ne.symm hli), zero_mul]
              · rw [hBo l j (by omega) hlj, mul_zero]
      · intro i j hdiff
        have hij : i ≠ j := fun h => by rw [h, sub_self] at hdiff; omega
        rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ (fun l => A i l * B l j) (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) (fun l => A i l * B l j)
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        rw [hAd i, one_mul, hBd j, mul_one]
        have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, A i l * B l j = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          by_cases hil : v i - v l < (m : ℤ)
          · rw [hAo i l hil hli.symm, zero_mul]
          · rw [hBo l j (by omega) hlj, mul_zero]
        rw [hrest, add_zero, add_comm]
    have ht_inv : t⁻¹.val.val = LiuWeyl.WY.pt v c⁻¹ := by
      have h1 : LiuWeyl.WY.pt v c * LiuWeyl.WY.pt v c⁻¹ = 1 := by
        ext i j
        simp only [LiuWeyl.WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h
        · rw [← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]
        · rfl
      have h2 : t.val.val * t⁻¹.val.val = 1 := t.val.val_inv
      rw [ht] at h2
      have hdet : IsUnit (LiuWeyl.WY.pt v c) := by rw [← ht]; exact t.val.isUnit
      exact hdet.mul_left_cancel (h2.trans h1.symm)
    have htgt_entry : ∀ i j, (t * g * t⁻¹).val.val i j =
        (c ^ (v i - v j)).val * g.val.val i j := by
      intro i j
      change (t.val.val * g.val.val * t⁻¹.val.val) i j = _
      rw [ht, ht_inv, LiuWeyl.WY.pt, LiuWeyl.WY.pt, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [zpow_sub, inv_zpow, Units.val_mul, Units.val_inv_eq_inv_val]
      ring
    have htgt_high : LiuWeyl.WN.High v (m : ℤ) ((t * g * t⁻¹).val.val - 1) := by
      intro i j hlt
      rw [Matrix.sub_apply, htgt_entry]
      by_cases hij : i = j
      · subst hij; simp [hdiag_g i]
      · rw [hoff_g i j hlt hij, mul_zero, Matrix.one_apply_ne hij, sub_zero]
    have hginv_top : ∀ i j, v i - v j = (m : ℤ) → g⁻¹.val.val i j = -g.val.val i j := by
      intro i j hdiff
      have h1 := (hmul_Um g.val.val g⁻¹.val.val hg hg_inv_high).2 i j hdiff
      have h2 : (g.val.val * g⁻¹.val.val) i j = 0 := by
        change (g.val.val * g.val.inv) i j = 0
        rw [g.val.val_inv, Matrix.one_apply_ne (fun h => by rw [h, sub_self] at hdiff; omega)]
      rw [h2] at h1
      exact eq_neg_of_add_eq_zero_right h1.symm
    have hw_prod := hmul_Um (t * g * t⁻¹).val.val g⁻¹.val.val htgt_high hg_inv_high
    have hw_high : LiuWeyl.WN.High v (m : ℤ) (w.val.val - 1) := hw_prod.1
    have hw_top : ∀ i j, v i - v j = (m : ℤ) → w.val.val i j = g.val.val i j := by
      intro i j hdiff
      change ((t * g * t⁻¹).val.val * g⁻¹.val.val) i j = _
      rw [hw_prod.2 i j hdiff, htgt_entry, hdiff, hcm, hginv_top i j hdiff]
      ring
    have hw_inv_high : LiuWeyl.WN.High v (m : ℤ) (w⁻¹.val.val - 1) := by
      have hhi0 : LiuWeyl.WN.High v 0 w.val.val := fun i j hlt => by
        have hne : i ≠ j := fun h => by rw [h, sub_self] at hlt; omega
        simpa [Matrix.one_apply_ne hne] using hw_high i j (by omega)
      have hinv0 : LiuWeyl.WN.High v 0 w⁻¹.val.val := by
        change LiuWeyl.WN.High v 0 w.val.inv
        rw [← TcV.un_inv]
        exact hhi0.inv w.val.isUnit
      have hdw : ∀ i, w.val.val i i = 1 := fun i => sub_eq_zero.mp (by simpa using hw_high i i (by omega))
      have how : ∀ i j, v i - v j < (m : ℤ) → i ≠ j → w.val.val i j = 0 := fun i j hlt hne => by
        simpa [Matrix.one_apply_ne hne] using hw_high i j hlt
      intro i j hlt
      by_cases hlt0 : v i - v j < 0
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (fun h => by rw [h, sub_self] at hlt0; omega), sub_zero, hinv0 i j hlt0]
      · have hle : 0 ≤ v i - v j := not_lt.mp hlt0
        have aux : ∀ d : ℕ, ∀ i j : Fin n, v i - v j = (d : ℤ) → (d : ℤ) < (m : ℤ) →
            (w⁻¹.val.val - 1) i j = 0 := by
          intro d; induction d using Nat.strong_induction_on with
          | ind d ih =>
            intro i j hdiff hdm
            have hmul : (w.val.val * w⁻¹.val.val) i j = (1 : Mat n k) i j := by
              change (w.val.val * w.val.inv) i j = _; rw [w.val.val_inv]
            rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
            · rw [hdw i, one_mul] at hmul; rw [Matrix.sub_apply, hmul, sub_self]
            · intro l _ hli
              by_cases hil : v i - v l < (m : ℤ)
              · rw [how i l hil hli.symm, zero_mul]
              · rw [hinv0 l j (by omega), mul_zero]
            · intro h; exact (h (Finset.mem_univ i)).elim
        exact aux (v i - v j).toNat i j (Int.toNat_of_nonneg hle).symm (by omega)
    have hwinv_top : ∀ i j, v i - v j = (m : ℤ) → w⁻¹.val.val i j = -g.val.val i j := by
      intro i j hdiff
      have h1 := (hmul_Um w.val.val w⁻¹.val.val hw_high hw_inv_high).2 i j hdiff
      have h2 : (w.val.val * w⁻¹.val.val) i j = 0 := by
        change (w.val.val * w.val.inv) i j = 0
        rw [w.val.val_inv, Matrix.one_apply_ne (fun h => by rw [h, sub_self] at hdiff; omega)]
      rw [h2, hw_top i j hdiff] at h1
      exact eq_neg_of_add_eq_zero_right h1.symm
    have hres := hmul_Um g.val.val w⁻¹.val.val hg hw_inv_high
    refine ⟨w, hw_comm, fun i j hlt => ?_⟩
    by_cases heq : v i - v j = (m : ℤ)
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (fun h => by rw [h, sub_self] at heq; omega), sub_zero]
      change (g.val.val * w⁻¹.val.val) i j = 0
      rw [hres.2 i j heq, hwinv_top i j heq, add_neg_cancel]
    · exact hres.1 i j (by omega)
  -- Iterate `step` past the maximum weight gap.
  let M : ℕ := (Finset.univ.sup fun p : Fin n × Fin n => (v p.1 - v p.2).natAbs) + 1
  have hbound : ∀ i j : Fin n, v i - v j < (M : ℤ) := by
    intro i j
    have hle : (v i - v j).natAbs ≤ Finset.univ.sup (fun p : Fin n × Fin n => (v p.1 - v p.2).natAbs) :=
      Finset.le_sup (f := fun p : Fin n × Fin n => (v p.1 - v p.2).natAbs) (Finset.mem_univ (i, j))
    have habs : v i - v j ≤ ((v i - v j).natAbs : ℤ) := Int.le_natAbs
    omega
  have iter : ∀ (d : ℕ) (m : ℕ), 1 ≤ m → m + d = M →
      ∀ g : L₀, LiuWeyl.WN.High v (m : ℤ) (g.val.val - 1) → g ∈ commutator L₀ := by
    intro d
    induction d with
    | zero =>
      intro m _ hm g hg
      have hg1 : g = 1 := by
        apply Subtype.ext; apply Units.ext; ext i j
        have hmM : m = M := by omega
        have h0 := hg i j (by rw [hmM]; exact hbound i j)
        exact sub_eq_zero.mp h0
      rw [hg1]; exact Subgroup.one_mem _
    | succ d ih =>
      intro m hm hmd g hg
      obtain ⟨h, hh, hg'⟩ := step m hm g hg
      have hmem := ih (m + 1) (by omega) (by omega) (g * h⁻¹) hg'
      have heq : g = (g * h⁻¹) * h := (inv_mul_cancel_right g h).symm
      rw [heq]; exact Subgroup.mul_mem _ hmem hh
  intro g hg
  by_cases hM : 1 ≤ M
  · exact iter (M - 1) 1 le_rfl (by omega) g (by simpa using hg)
  · omega

/-- Every coroot torus element `T u (fun j => s ^ d.1 j)` (`d ∈ D₀`) lies in `commutator L₀`. -/
theorem coroot_torus_mem_commutator [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap))
    {d : X r × X r} (hd : d ∈ D₀) (s : kˣ) :
    ∃ g : L₀, g ∈ commutator L₀ ∧ g.val.val = T u (fun j => s ^ d.1 j) := by
  have hd_swap : (d.2, d.1) ∈ D₀.image Prod.swap := Finset.mem_image.mpr ⟨d, hd, rfl⟩
  obtain ⟨⟨hd2_ne, _⟩, _, w_el, hw_mem, hw_conj⟩ := (hL₀.2.2.2.2.2.2 d.2 d.1).mp hd_swap
  -- Find `j₀` with `d.2 j₀ ≠ 0` and solve `t j₀ ^ d.2 j₀ = s⁻¹`.
  have hex_j : ∃ j₀ : Fin r, d.2 j₀ ≠ 0 := by
    by_contra! h0; exact hd2_ne (funext h0)
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hm : 0 < (d.2 j₀).natAbs := Int.natAbs_pos.mpr hj₀
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq s.inv hm
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow hm.ne'] at hr₀
    exact s⁻¹.ne_zero hr₀.symm
  let r_u : kˣ := Units.mk0 r₀ hr₀_ne
  let c_u : kˣ := if 0 < d.2 j₀ then r_u else r_u⁻¹
  have hpow : c_u ^ d.2 j₀ = s⁻¹ := by
    apply Units.ext
    rcases Int.natAbs_eq (d.2 j₀) with hpos | hneg
    · have hgt : 0 < d.2 j₀ := by omega
      simp only [c_u, ite_eq_left hgt]
      rw [hpos, zpow_natCast, Units.val_pow_eq_pow_val]; exact hr₀
    · have hlt : ¬ 0 < d.2 j₀ := by omega
      simp only [c_u, ite_eq_right hlt]
      rw [hneg, zpow_neg, zpow_natCast, inv_pow, inv_inv, Units.val_pow_eq_pow_val]
      exact hr₀
  let t : Fin r → kˣ := Function.update 1 j₀ c_u
  have hev_t : ev t d.2 = s⁻¹ := by
    unfold ev; rw [Finset.prod_eq_single j₀]
    · simp [t, hpow]
    · intro j _ hj; simp [t, hj]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  obtain ⟨gt, hgt_mem, hgt_val⟩ := hL₀.2.2.2.2.1 t
  let gw : L₀ := ⟨w_el, hw_mem⟩
  let gT : L₀ := ⟨gt, hgt_mem⟩
  let comm_el : L₀ := gw * gT * gw⁻¹ * gT⁻¹
  refine ⟨comm_el, Subgroup.commutator_mem_commutator (Subgroup.mem_top gw) (Subgroup.mem_top gT), ?_⟩
  change w_el.val * gt.val * w_el.inv * gt.inv = T u (fun j => s ^ d.1 j)
  rw [hgt_val, hw_conj t]
  have hgt_inv : gt.inv = T u (fun j => (t j)⁻¹) := by
    have h1 : T u t * T u (fun j => (t j)⁻¹) = 1 := by
      ext i j
      simp only [T, ev, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · rw [← Units.val_mul, ← Finset.prod_mul_distrib]
        have hp : (∏ l : Fin r, t l ^ u i l * (t l)⁻¹ ^ u i l) = 1 :=
          Finset.prod_eq_one fun l _ => by rw [← mul_zpow, mul_inv_cancel, one_zpow]
        rw [hp, Units.val_one]
      · rfl
    have h2 : gt.val * gt.inv = 1 := gt.val_inv
    rw [hgt_val] at h2
    have hu : IsUnit (T u t) := by rw [← hgt_val]; exact gt.isUnit
    exact hu.mul_left_cancel (h2.trans h1.symm)
  rw [hgt_inv, T, T, T, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [← Units.val_mul]
  congr 1
  unfold ev
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only
  change (t j / ev t d.2 ^ d.1 j) ^ u i j * (t j)⁻¹ ^ u i j = (s ^ d.1 j) ^ u i j
  rw [hev_t, inv_zpow, div_inv_eq_mul, ← mul_zpow, mul_assoc,
    mul_comm (s ^ d.1 j) (t j)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The normalizer `N_{L₀}(T)` has finite index `≤ n!` over the maximal torus `T`,
and every representative in the normalizer has a positive power lying in `T`. -/
theorem normalizer_cosets_finite
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D' : Finset (X r × X r)}
    (hL₀ : md k L₀ u D') :
    ∃ F : Finset L₀,
      (∀ a ∈ F, ∃ m : ℕ, 0 < m ∧ ∃ t : Fin r → kˣ, (a ^ m).val.val = T u t) ∧
      ∀ z : L₀, LiuWeyl.WY.normal (ptsOf L₀) z.val.val →
        ∃ a ∈ F, ∃ t : Fin r → kˣ, (a⁻¹ * z).val.val = T u t := by
  have hperm : ∀ z : L₀, LiuWeyl.WY.normal (ptsOf L₀) z.val.val →
      ∃ π : Equiv.Perm (Fin n), ∀ i, z.val.val (π i) i ≠ 0 := by
    intro z _
    have hdet : z.val.val.det ≠ 0 := by
      have h1 : z.val.val.det * z.val.inv.det = 1 := by
        rw [← Matrix.det_mul, z.val.val_inv, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one h1
    rw [Matrix.det_apply] at hdet
    obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
    refine ⟨π, fun i hi => hπ ?_⟩
    have h0 : (∏ j : Fin n, z.val.val (π j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h0, smul_zero]
  have hconj_eq : ∀ z : L₀, ∀ hz : LiuWeyl.WY.normal (ptsOf L₀) z.val.val,
      ∀ π : Equiv.Perm (Fin n), (∀ i, z.val.val (π i) i ≠ 0) →
      ∀ t : Fin r → kˣ, z.val.val * T u t * z.val.inv =
        Matrix.diagonal (fun j => (ev t (u (π.symm j))).val) := by
    intro z hz π hπ t
    have ht_mem : LiuWeyl.WY.T (ptsOf L₀) (T u t) :=
      ⟨hL₀.2.2.2.2.1 t, fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
    have hdiag : LiuWeyl.WY.diag (z.val.val * T u t * z.val.inv) := by
      have h := hz.2.1 (T u t) ht_mem
      rw [← TcV.un_inv]; exact h.2
    rw [LiuWeyl.WY.diag_eq hdiag]
    congr 1; funext j
    have hmul : (z.val.val * T u t * z.val.inv) * z.val.val = z.val.val * T u t := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, z.val.inv_val, Matrix.mul_one]
    have hent := congrArg (fun M : Mat n k => M j (π.symm j)) hmul
    conv_lhs at hent => rw [LiuWeyl.WY.diag_eq hdiag, Matrix.diagonal_mul]
    rw [T, Matrix.mul_diagonal] at hent
    have hnz : z.val.val j (π.symm j) ≠ 0 := by
      have := hπ (π.symm j); simpa using this
    exact mul_right_cancel₀ hnz (hent.trans (mul_comm _ _))
  have hpow_torus : ∀ z : L₀, LiuWeyl.WY.normal (ptsOf L₀) z.val.val →
      ∃ m : ℕ, 0 < m ∧ ∃ t : Fin r → kˣ, (z ^ m).val.val = T u t := by
    intro z hz
    obtain ⟨π, hπ⟩ := hperm z hz
    have hpow_conj : ∀ (m : ℕ) (t : Fin r → kˣ),
        (z ^ m).val.val * T u t * (z ^ m).val.inv =
          Matrix.diagonal (fun j => (ev t (u ((π ^ m).symm j))).val) ∧
        ∃ t' : Fin r → kˣ, (z ^ m).val.val * T u t * (z ^ m).val.inv = T u t' := by
      intro m
      induction m with
      | zero =>
        intro t
        refine ⟨by rw [pow_zero]; ext i j; simp [T, Matrix.diagonal_apply, Matrix.one_apply, Equiv.Perm.one_def], ⟨t, by simp⟩⟩
      | succ m ih =>
        intro t
        obtain ⟨hm_eq, t_m, ht_m⟩ := ih t
        have hev_m : ∀ j : Fin n, ev t_m (u j) = ev t (u ((π ^ m).symm j)) := by
          intro j
          apply Units.ext
          have hjj := congrArg (fun M : Mat n k => M j j) (ht_m.symm.trans hm_eq)
          simpa [T, Matrix.diagonal_apply] using hjj
        have hstep_assoc : (z ^ (m + 1)).val.val * T u t * (z ^ (m + 1)).val.inv =
            z.val.val * ((z ^ m).val.val * T u t * (z ^ m).val.inv) * z.val.inv := by
          have h1 : (z ^ (m + 1)).val.val = z.val.val * (z ^ m).val.val := by
            rw [pow_succ']; rfl
          have h2 : (z ^ (m + 1)).val.inv = (z ^ m).val.inv * z.val.inv := by
            change ((z ^ (m + 1))⁻¹).val.val = ((z ^ m)⁻¹ * z⁻¹).val.val
            rw [pow_succ', mul_inv_rev]
          rw [h1, h2]; simp only [Matrix.mul_assoc]
        rw [hstep_assoc, ht_m]
        have h1 := hconj_eq z hz π hπ t_m
        have hdiag_eq : Matrix.diagonal (fun j => (ev t_m (u (π.symm j))).val) =
            Matrix.diagonal (fun j => (ev t (u ((π ^ (m + 1)).symm j))).val) := by
          congr 1; funext j
          rw [hev_m (π.symm j)]
          congr 2
        have htm_mem : LiuWeyl.WY.T (ptsOf L₀) (T u t_m) :=
          ⟨hL₀.2.2.2.2.1 t_m, fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
        have hconj_T := hz.2.1 (T u t_m) htm_mem
        obtain ⟨gU, hgU_mem, hgU_val⟩ := hconj_T.1
        have hgU_comm : ∀ s : Fin r → kˣ, Commute gU.val (T u s) := by
          intro s
          rw [Commute, SemiconjBy, hgU_val, TcV.un_inv, h1, T]
          simp only [Matrix.diagonal_mul_diagonal, mul_comm]
        obtain ⟨t', ht'⟩ := hL₀.2.2.2.2.2.1 gU hgU_mem hgU_comm
        refine ⟨h1.trans hdiag_eq, ⟨t', ?_⟩⟩
        rw [← TcV.un_inv, ← hgU_val, ht']
    let m : ℕ := orderOf π
    have hm_pos : 0 < m := orderOf_pos π
    refine ⟨m, hm_pos, ?_⟩
    apply hL₀.2.2.2.2.2.1 (z ^ m).val (z ^ m).property
    intro t
    have hcm := (hpow_conj m t).1
    rw [pow_orderOf_eq_one π] at hcm
    have hcm' : (z ^ m).val.val * T u t * (z ^ m).val.inv = T u t := by
      ext i j
      have hij := congrArg (fun M : Mat n k => M i j) hcm
      simpa [T, Matrix.diagonal_apply, Equiv.Perm.one_def] using hij
    calc (z ^ m).val.val * T u t
        = (z ^ m).val.val * T u t * (z ^ m).val.inv * (z ^ m).val.val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, (z ^ m).val.inv_val, Matrix.mul_one]
      _ = T u t * (z ^ m).val.val := by rw [hcm']
  let S : Set (Equiv.Perm (Fin n)) :=
    {π | ∃ z : L₀, LiuWeyl.WY.normal (ptsOf L₀) z.val.val ∧ ∀ i, z.val.val (π i) i ≠ 0}
  choose rep hrep_n hrep_nz using fun π : S => π.property
  let F : Finset L₀ := (Finset.univ : Finset (Equiv.Perm (Fin n))).image
    (fun π => if hπ : π ∈ S then rep ⟨π, hπ⟩ else 1)
  refine ⟨F, ?_, fun z hz => ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨π, _, rfl⟩
    by_cases hπ : π ∈ S
    · simp only [dite_eq_left hπ]
      exact hpow_torus (rep ⟨π, hπ⟩) (hrep_n ⟨π, hπ⟩)
    · simp only [dite_eq_right hπ]
      exact ⟨1, Nat.one_pos, fun _ => 1, by simp [T, ev]⟩
  · obtain ⟨π, hπ⟩ := hperm z hz
    have hπS : π ∈ S := ⟨z, hz, hπ⟩
    let a : L₀ := rep ⟨π, hπS⟩
    refine ⟨a, Finset.mem_image.mpr ⟨π, Finset.mem_univ π, by simp [hπS, a]⟩, ?_⟩
    apply hL₀.2.2.2.2.2.1 (a⁻¹ * z).val (a⁻¹ * z).property
    intro t
    have h1 := hconj_eq z hz π hπ t
    have h2 := hconj_eq a (hrep_n ⟨π, hπS⟩) π (hrep_nz ⟨π, hπS⟩) t
    have h3 : a.val.val * T u t * a.val.inv = z.val.val * T u t * z.val.inv := h2.trans h1.symm
    change (a.val.inv * z.val.val) * T u t = T u t * (a.val.inv * z.val.val)
    calc (a.val.inv * z.val.val) * T u t
        = a.val.inv * (z.val.val * T u t * z.val.inv) * z.val.val := by
          simp only [Matrix.mul_assoc, z.val.inv_val, Matrix.mul_one]
      _ = a.val.inv * (a.val.val * T u t * a.val.inv) * z.val.val := by rw [← h3]
      _ = T u t * (a.val.inv * z.val.val) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc a.val.inv a.val.val, a.val.inv_val, Matrix.one_mul]

/-- Helper: base-`B` uniqueness separates distinct integer weight vectors. -/
private lemma exists_regular_cochar {n r : ℕ} (u : Fin n → X r) :
    ∃ e_reg : X r, ∀ i j : Fin n, u i ≠ u j → pair (u i) e_reg ≠ pair (u j) e_reg := by
  let B : ℕ := 1 + ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r, (u i l - u j l).natAbs
  have hB_pos : 0 < B := by omega
  refine ⟨fun l => (B : ℤ) ^ l.val, fun i j hne heq => hne ?_⟩
  let a : Fin r → ℤ := fun l => u i l - u j l
  have ha_bound : ∀ l : Fin r, (a l).natAbs < B := by
    intro l
    have h1 : (a l).natAbs ≤ ∑ l' : Fin r, (u i l' - u j l').natAbs :=
      Finset.single_le_sum (f := fun l' : Fin r => (u i l' - u j l').natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : (∑ l' : Fin r, (u i l' - u j l').natAbs) ≤
        ∑ j' : Fin n, ∑ l' : Fin r, (u i l' - u j' l').natAbs :=
      Finset.single_le_sum (f := fun j' : Fin n => ∑ l' : Fin r, (u i l' - u j' l').natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h3 : (∑ j' : Fin n, ∑ l' : Fin r, (u i l' - u j' l').natAbs) ≤
        ∑ i' : Fin n, ∑ j' : Fin n, ∑ l' : Fin r, (u i' l' - u j' l').natAbs :=
      Finset.single_le_sum (f := fun i' : Fin n => ∑ j' : Fin n, ∑ l' : Fin r, (u i' l' - u j' l').natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hsum0 : ∑ l : Fin r, a l * (B : ℤ) ^ l.val = 0 := by
    have hsub : pair (u i) (fun l => (B : ℤ) ^ l.val) -
        pair (u j) (fun l => (B : ℤ) ^ l.val) = 0 := sub_eq_zero.mpr heq
    rw [← hsub]
    unfold pair
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [a, sub_mul]
  have ha0 : ∀ l : Fin r, a l = 0 := by
    by_contra hnot
    push Not at hnot
    have hex : ∃ m : ℕ, ∃ hm : m < r, a ⟨m, hm⟩ ≠ 0 := by
      rcases hnot with ⟨l, hl⟩; exact ⟨l.val, l.isLt, hl⟩
    let m₀ : ℕ := Nat.find hex
    have hm₀_spec := Nat.find_spec hex
    obtain ⟨hm₀_lt, ha_m₀⟩ := hm₀_spec
    have hbelow : ∀ l : Fin r, l.val < m₀ → a l = 0 := fun l hl => by
      by_contra hne_l
      exact Nat.find_min hex hl ⟨l.isLt, hne_l⟩
    have hfac : ∑ l : Fin r, a l * (B : ℤ) ^ l.val =
        (B : ℤ) ^ m₀ * (a ⟨m₀, hm₀_lt⟩ + (B : ℤ) *
          ∑ l ∈ Finset.univ.filter (fun l : Fin r => m₀ < l.val),
            a l * (B : ℤ) ^ (l.val - m₀ - 1)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have hsplit : ∑ l : Fin r, a l * (B : ℤ) ^ l.val =
          a ⟨m₀, hm₀_lt⟩ * (B : ℤ) ^ m₀ +
          ∑ l ∈ Finset.univ.filter (fun l : Fin r => m₀ < l.val), a l * (B : ℤ) ^ l.val := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin r => m₀ < l.val)]
        rw [add_comm]
        congr 1
        rw [Finset.sum_eq_single ⟨m₀, hm₀_lt⟩]
        · intro l hl hne_l
          have hle : l.val ≤ m₀ := not_lt.mp (Finset.mem_filter.mp hl).2
          have hlt : l.val < m₀ := lt_of_le_of_ne hle (fun h => hne_l (Fin.ext h))
          rw [hbelow l hlt, zero_mul]
        · intro hnot_mem
          exfalso; apply hnot_mem; simp
      rw [hsplit]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun l hl => ?_
        have hgt : m₀ < l.val := (Finset.mem_filter.mp hl).2
        have hexp : m₀ + 1 + (l.val - m₀ - 1) = l.val := by omega
        calc a l * (B : ℤ) ^ l.val
            = a l * (B : ℤ) ^ (m₀ + 1 + (l.val - m₀ - 1)) := by rw [hexp]
          _ = (B : ℤ) ^ m₀ * ((B : ℤ) * (a l * (B : ℤ) ^ (l.val - m₀ - 1))) := by
              rw [pow_add, pow_add, pow_one]; ring
    rw [hfac] at hsum0
    have hBm_ne : ((B : ℤ) ^ m₀) ≠ 0 := pow_ne_zero m₀ (by exact_mod_cast hB_pos.ne')
    have hinner := (mul_eq_zero.mp hsum0).resolve_left hBm_ne
    have hdvdZ : (B : ℤ) ∣ a ⟨m₀, hm₀_lt⟩ := by
      refine ⟨-(∑ l ∈ Finset.univ.filter (fun l : Fin r => m₀ < l.val),
        a l * (B : ℤ) ^ (l.val - m₀ - 1)), ?_⟩
      linarith
    have hdvdN : B ∣ (a ⟨m₀, hm₀_lt⟩).natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa using h1
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha_m₀) hdvdN
    exact absurd (ha_bound ⟨m₀, hm₀_lt⟩) (not_lt_of_ge hle)
  funext l
  exact sub_eq_zero.mp (ha0 l)

/-- Factored decomposition of any element of `L₀` into a finite normalizer set, a maximal torus
element, and a commutator element. -/
theorem normalizer_torus_decomp [CharZero k] [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap)) :
    ∃ F_norm : Finset L₀,
      (∀ a ∈ F_norm, ∃ m : ℕ, 0 < m ∧ ∃ t : Fin r → kˣ, (a ^ m).val.val = T u t) ∧
      ∀ x : L₀, ∃ a ∈ F_norm, ∃ (t : Fin r → kˣ) (gT : L₀),
        gT.val.val = T u t ∧ x * (a * gT)⁻¹ ∈ commutator L₀ := by
  have hgd := model_groupData L₀
  have hirr := model_irred hL₀
  have hcl := model_closed hL₀
  have hred := model_reductive hL₀
  have htp := model_torusParam hL₀
  have hmt := model_maxT hL₀
  have hr1 := LiuWeyl.WG.rank_one_of_reductive hgd hirr hcl hred htp hmt
  have hco_e : ∀ e : X r, LiuWeyl.WY.co (ptsOf L₀) (fun i => pair (u i) e) := by
    intro e c
    have he : T u (fun j => c ^ e j) = LiuWeyl.WY.pt (fun i => pair (u i) e) c := by
      simp only [T, ev, LiuWeyl.WY.pt, pair, ← zpow_mul, TcV.powers]
      congr 1; funext i; congr 1; congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm (e l) (u i l)
    rw [← he]; exact hL₀.2.2.2.2.1 _
  obtain ⟨e_reg, he_reg⟩ := exists_regular_cochar u
  let v_reg : Fin n → ℤ := fun i => pair (u i) e_reg
  have hv_co : LiuWeyl.WY.co (ptsOf L₀) v_reg := hco_e e_reg
  have hv_lift : ∀ c : kˣ, ∃ t : L₀, t.val.val = LiuWeyl.WY.pt v_reg c := by
    intro c
    obtain ⟨g, hg, hgv⟩ := hv_co c
    exact ⟨⟨g, hg⟩, hgv⟩
  have hbruhat := LiuWeyl.WG.bruhat hgd hirr hcl htp hmt hr1 v_reg hv_co
  -- Every `p ∈ L₀` with `High v_reg 0 p` factors as `u_p * t_p` with `u_p ∈ commutator L₀` and `t_p ∈ T`.
  have hhigh_factor : ∀ p : L₀, LiuWeyl.WN.High v_reg 0 p.val.val →
      ∃ (up : L₀) (tp : Fin r → kˣ) (gp : L₀),
        up ∈ commutator L₀ ∧ gp.val.val = T u tp ∧ p = up * gp := by
    intro p hp
    have hlim : LiuWeyl.WC.ray v_reg p.val.val 0 ∈ ptsOf L₀ :=
      LiuWeyl.WC.ray_limit hgd hcl hv_co ⟨p.val, p.property, rfl⟩ hp
    obtain ⟨gd, hgd_mem, hgd_val⟩ := hlim
    have hgd_comm : ∀ t : Fin r → kˣ, Commute gd.val (T u t) := by
      intro t
      rw [Commute, SemiconjBy, hgd_val]
      ext i j
      rw [T, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases huij : u i = u j
      · rw [huij, mul_comm]
      · have hvne : v_reg i ≠ v_reg j := he_reg i j huij
        have hzero : LiuWeyl.WC.ray v_reg p.val.val 0 i j = 0 := by
          rw [LiuWeyl.WC.ray, Matrix.of_apply]
          rcases lt_or_gt_of_ne hvne with hlt | hgt
          · rw [hp i j (sub_neg.mpr hlt), zero_mul]
          · rw [zero_pow (by omega : (v_reg i - v_reg j).toNat ≠ 0), mul_zero]
        rw [hzero, zero_mul, mul_zero]
    obtain ⟨tp, htp_val⟩ := hL₀.2.2.2.2.2.1 gd hgd_mem hgd_comm
    let gp : L₀ := ⟨gd, hgd_mem⟩
    let up : L₀ := p * gp⁻¹
    have hgp_inv : gp⁻¹.val.val = Matrix.diagonal (fun i => (ev tp (u i))⁻¹.val) := by
      have h1 : T u tp * Matrix.diagonal (fun i => (ev tp (u i))⁻¹.val) = 1 := by
        simp [T, Matrix.diagonal_mul_diagonal]
      have h2 : gp.val.val * gp⁻¹.val.val = 1 := gp.val.val_inv
      change gp.val.val = T u tp at htp_val
      rw [htp_val] at h2
      have hu : IsUnit (T u tp) := by rw [← htp_val]; exact gp.val.isUnit
      exact hu.mul_left_cancel (h2.trans h1.symm)
    have hup_high : LiuWeyl.WN.High v_reg 1 (up.val.val - 1) := by
      intro i j hlt
      rw [Matrix.sub_apply]
      change (p.val.val * gp⁻¹.val.val) i j - (1 : Mat n k) i j = 0
      rw [hgp_inv, Matrix.mul_diagonal]
      by_cases hlt0 : v_reg i - v_reg j < 0
      · have hij : i ≠ j := fun h => by subst h; omega
        rw [hp i j hlt0, zero_mul, Matrix.one_apply_ne hij, sub_zero]
      · have heq_v : v_reg i = v_reg j := by omega
        have hray_ij : LiuWeyl.WC.ray v_reg p.val.val 0 i j = p.val.val i j := by
          rw [LiuWeyl.WC.ray, Matrix.of_apply, heq_v, sub_self, Int.toNat_zero, pow_zero, mul_one]
        have hpeq : p.val.val i j = T u tp i j := by
          rw [← hray_ij, ← hgd_val, htp_val]
        rw [hpeq, T, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
    exact ⟨up, tp, gp, unipotent_mem_commutator hv_lift up hup_high, htp_val, by simp only [up]; group⟩
  obtain ⟨F_norm, hF_pow, hF_norm⟩ := normalizer_cosets_finite hL₀
  refine ⟨F_norm, hF_pow, fun x => ?_⟩
  -- Step A: Every `x ∈ L₀` decomposes as `x = a * gT * c` with `a ∈ F_norm`, `gT ∈ T`, `c ∈ commutator L₀`.
  · obtain ⟨pM, qM, zM, hpM, hqM, hpH, hqH, hzN, hx_eq⟩ := hbruhat x.val.val ⟨x.val, x.property, rfl⟩
    obtain ⟨pU, hpU, hpV⟩ := hpM
    obtain ⟨qU, hqU, hqV⟩ := hqM
    obtain ⟨zU, hzU, hzV⟩ := hzN.1
    let pL : L₀ := ⟨pU, hpU⟩
    let qL : L₀ := ⟨qU, hqU⟩
    let zL : L₀ := ⟨zU, hzU⟩
    have hxL : x = pL * zL * qL := by
      apply Subtype.ext; apply Units.ext
      change x.val.val = pU.val * zU.val * qU.val
      rw [hpV, hqV, hzV]; exact hx_eq
    obtain ⟨up, tp, gp, hup, hgp, hp_eq⟩ := hhigh_factor pL (hpV ▸ hpH)
    obtain ⟨uq, tq, gq, huq, hgq, hq_eq⟩ := hhigh_factor qL (hqV ▸ hqH)
    obtain ⟨a, ha, tz, haz⟩ := hF_norm zL (hzV ▸ hzN)
    let gz : L₀ := a⁻¹ * zL
    have hz_eq : zL = a * gz := by simp only [gz]; group
    -- Since `gz.val.val = T u tz` is diagonal, `a⁻¹ * gp * a = zL⁻¹ * gp * zL` is in `T`!
    have ha_norm_T : ∃ tp' : Fin r → kˣ, (a⁻¹ * gp * a).val.val = T u tp' := by
      have hgp_T : LiuWeyl.WY.T (ptsOf L₀) gp.val.val :=
        ⟨⟨gp.val, gp.property, rfl⟩, by rw [hgp]; exact fun i j hij => Matrix.diagonal_apply_ne _ hij⟩
      have hconj_T : LiuWeyl.WY.T (ptsOf L₀) (zL.val.val⁻¹ * gp.val.val * zL.val.val) :=
        (hzV ▸ hzN).2.2 gp.val.val hgp_T
      have hconj_eq : (zL⁻¹ * gp * zL).val.val = zL.val.val⁻¹ * gp.val.val * zL.val.val := by
        change zL.val.inv * gp.val.val * zL.val.val = _
        rw [TcV.un_inv]
      have ha_eq : (a⁻¹ * gp * a).val.val = (zL⁻¹ * gp * zL).val.val := by
        have hgz_eq : gz = a⁻¹ * zL := rfl
        have hcomm_gz : gz * (zL⁻¹ * gp * zL) * gz⁻¹ = zL⁻¹ * gp * zL := by
          apply Subtype.ext; apply Units.ext
          change gz.val.val * (zL⁻¹ * gp * zL).val.val * gz.val.inv = (zL⁻¹ * gp * zL).val.val
          rw [hconj_eq, LiuWeyl.WY.diag_eq hconj_T.2, haz, T, Matrix.diagonal_mul_diagonal]
          have hswap : Matrix.diagonal (fun i => (ev tz (u i)).val * (zL.val.val⁻¹ * gp.val.val * zL.val.val) i i) =
              Matrix.diagonal (fun i => (zL.val.val⁻¹ * gp.val.val * zL.val.val) i i) * T u tz := by
            rw [T, Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact mul_comm _ _
          rw [hswap, Matrix.mul_assoc, ← haz, gz.val.val_inv, Matrix.mul_one]
        have hident : a⁻¹ * gp * a = gz * (zL⁻¹ * gp * zL) * gz⁻¹ := by
          simp only [gz]; group
        rw [hident, hcomm_gz]
      obtain ⟨tp', htp'⟩ := hL₀.2.2.2.2.2.1 (a⁻¹ * gp * a).val (a⁻¹ * gp * a).property (fun s => by
        rw [ha_eq, hconj_eq, LiuWeyl.WY.diag_eq hconj_T.2, T]
        change _ * _ = _ * _
        simp only [Matrix.diagonal_mul_diagonal, mul_comm])
      exact ⟨tp', htp'⟩
    obtain ⟨tp', htp'⟩ := ha_norm_T
    let gp' : L₀ := a⁻¹ * gp * a
    let gT : L₀ := gp' * gz * gq
    have hgT_val : gT.val.val = T u (fun j => tp' j * tz j * tq j) := by
      change gp'.val.val * gz.val.val * gq.val.val = _
      rw [htp', haz, hgq, T, T, T, T, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      unfold ev
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_zpow, mul_zpow]
    refine ⟨a, ha, fun j => tp' j * tz j * tq j, gT, hgT_val, ?_⟩
    have hnorm : (commutator L₀).Normal := Subgroup.commutator_normal _ _
    have hrel : x * (a * gT)⁻¹ =
        up * ((a * gp' * gz) * uq * (a * gp' * gz)⁻¹) := by
      rw [hxL, hp_eq, hz_eq, hq_eq]
      simp only [gT, gp']
      group
    rw [hrel]
    exact Subgroup.mul_mem _ hup (hnorm.conj_mem _ huq _)

/-- Split any maximal torus element `T u t` modulo `commutator L₀` into a central torus element
`T u tZ` (trivial on all roots `d.2`, `d ∈ D₀`) whose block determinants are exact powers. -/
theorem torus_central_split [CharZero k] [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap)) :
    ∀ (t : Fin r → kˣ) (gT : L₀), gT.val.val = T u t →
      ∃ (tZ : Fin r → kˣ) (gZ : L₀),
        gZ.val.val = T u tZ ∧
        (∀ d ∈ D₀, ev tZ d.2 = 1) ∧
        (∀ i₀ : Fin n, detBlock hL₀ i₀ gZ = (ev tZ (u i₀)) ^ (blockSet u D₀ i₀).card) ∧
        gT * gZ⁻¹ ∈ commutator L₀ := by
  let D' := D₀.image Prod.swap
  obtain ⟨M₀, hM₀_pos, hsplit₀⟩ := orth_split_coroot_center_simple hL₀
  -- Express each `e_c` for standard basis `Pi.single j 1` as an integral combination of `d.1` (`d ∈ D₀`)
  -- after clearing a uniform positive integer denominator `K₀`.
  have hcoroot_comb : ∀ j : Fin r, ∃ (K : ℕ) (m : X r × X r → ℤ) (e_z : X r),
      0 < K ∧
      (∀ d ∈ D₀, pair d.2 e_z = 0) ∧
      (K * M₀) • (Pi.single j (1 : ℤ) : X r) = (∑ d ∈ D₀, m d • d.1) + K • e_z := by
    intro j
    obtain ⟨e_c, e_z, hsum, hz_orth, hc_mem⟩ := hsplit₀ (Pi.single j 1)
    -- `toRat e_c ∈ VCoroot D' = span ℚ (toRat '' {d.2 | d ∈ D'}) = span ℚ {toRat d.1 | d ∈ D₀}`.
    have hc_span : toRat e_c ∈ Submodule.span ℚ (Set.range fun d : D₀ => toRat d.val.1) := by
      have hle : VCoroot D' ≤ Submodule.span ℚ (Set.range fun d : D₀ => toRat d.val.1) := by
        rw [VCoroot, Submodule.span_le]
        rintro _ ⟨b, hb, rfl⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb
        obtain ⟨d', hd', rfl⟩ := hb
        rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
        exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
      exact hle hc_mem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hc_span
    obtain ⟨f, hf⟩ := hc_span
    let K : ℕ := ∏ d : D₀, (f d).den
    have hK_pos : 0 < K := Finset.prod_pos fun d _ => Rat.den_pos _
    let m : X r × X r → ℤ := fun d =>
      if hd : d ∈ D₀ then (((K / (f ⟨d, hd⟩).den : ℕ) : ℤ) * (f ⟨d, hd⟩).num) else 0
    refine ⟨K, m, e_z, hK_pos, ?_, ?_⟩
    · intro d hd
      exact hz_orth (d.2, d.1) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
    · have hKe_c : K • e_c = ∑ d ∈ D₀, m d • d.1 := by
        apply toRat_injective
        rw [toRat_nsmul, ← hf]
        have hsum_rat : toRat (∑ d ∈ D₀, m d • d.1) = ∑ d ∈ D₀, (m d : ℚ) • toRat d.1 := by
          funext l
          simp [toRat, Finset.sum_apply]
        rw [hsum_rat, Finsupp.sum_fintype f (fun (i : D₀) a => a • toRat i.val.1) (fun _ => zero_smul ℚ _), Finset.smul_sum]
        have hcoe_sum : (∑ d : D₀, (m d.val : ℚ) • toRat d.val.1) =
            ∑ d ∈ D₀, (m d : ℚ) • toRat d.1 :=
          Finset.sum_coe_sort D₀ (fun d => (m d : ℚ) • toRat d.1)
        rw [← hcoe_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [smul_smul]
        congr 1
        simp only [m, dite_eq_left d.property, Int.cast_mul, Int.cast_natCast]
        have hdvd : (f d).den ∣ K := Finset.dvd_prod_of_mem _ (Finset.mem_univ d)
        have hden_ne : ((f d).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
        have hnum : ((f d).num : ℚ) = f d * ((f d).den : ℚ) := by
          symm
          calc f d * ((f d).den : ℚ) = ((f d).num : ℚ) / ((f d).den : ℚ) * ((f d).den : ℚ) := by
                rw [Rat.num_div_den]
            _ = ((f d).num : ℚ) := div_mul_cancel₀ _ hden_ne
        rw [hnum]
        calc (K : ℚ) * f d = f d * (((K / (f d).den) * (f d).den : ℕ) : ℚ) := by
              rw [Nat.div_mul_cancel hdvd]; ring
          _ = ((K / (f d).den : ℕ) : ℚ) * (f d * ((f d).den : ℚ)) := by
              rw [Nat.cast_mul]; ring
      calc (K * M₀) • (Pi.single j (1 : ℤ) : X r)
          = K • (M₀ • (Pi.single j (1 : ℤ) : X r)) := by rw [mul_smul]
        _ = K • (e_c + e_z) := by rw [hsum]
        _ = K • e_c + K • e_z := smul_add _ _ _
        _ = (∑ d ∈ D₀, m d • d.1) + K • e_z := by rw [hKe_c]
  choose K_j m_j ez_j hK_pos hez_orth hbasis_split using hcoroot_comb
  intro t gT hgT
  have hex_s : ∀ j : Fin r, ∃ s : kˣ, s ^ (K_j j * M₀) = t j := by
      intro j
      have hpos : 0 < K_j j * M₀ := Nat.mul_pos (hK_pos j) hM₀_pos
      obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq (t j).val hpos
      have hs₀_ne : s₀ ≠ 0 := by
        intro h0; rw [h0, zero_pow hpos.ne'] at hs₀; exact (t j).ne_zero hs₀.symm
      exact ⟨Units.mk0 s₀ hs₀_ne, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hs₀)⟩
  choose s hs using hex_s
  let tC : Fin r → kˣ := fun l => ∏ j : Fin r, ∏ d ∈ D₀, (s j ^ m_j j d) ^ d.1 l
  let tZ : Fin r → kˣ := fun l => ∏ j : Fin r, (s j ^ (K_j j : ℤ)) ^ ez_j j l
  have ht_eq : ∀ l : Fin r, t l = tC l * tZ l := by
      intro l
      have h1 : t l = ∏ j : Fin r, s j ^ (((K_j j * M₀) • (Pi.single j (1 : ℤ) : X r)) l) := by
        rw [Finset.prod_eq_single l]
        · simp [← zpow_natCast, ← hs l]
        · intro j _ hjl; simp [hjl]
        · intro hnot; exact (hnot (Finset.mem_univ l)).elim
      rw [h1]
      simp only [tC, tZ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hbl := congrFun (hbasis_split j) l
      rw [hbl, Pi.add_apply, zpow_add, Finset.sum_apply]
      congr 1
      · have hprod_zpow : ∀ (S_d : Finset (X r × X r)),
            s j ^ (∑ d ∈ S_d, (m_j j d • d.1) l) = ∏ d ∈ S_d, (s j ^ m_j j d) ^ d.1 l := by
          intro S_d
          induction S_d using Finset.induction_on with
          | empty => simp
          | @insert d S_d' hd ih =>
            rw [Finset.sum_insert hd, Finset.prod_insert hd, zpow_add, ih]
            simp only [Pi.smul_apply, smul_eq_mul, ← zpow_mul]
        exact hprod_zpow D₀
      · simp only [Pi.smul_apply, nsmul_eq_mul, ← zpow_mul]
  obtain ⟨gZ_u, hgZ_mem, hgZ_val⟩ := hL₀.2.2.2.2.1 tZ
  let gZ : L₀ := ⟨gZ_u, hgZ_mem⟩
  have hgC_comm : gT * gZ⁻¹ ∈ commutator L₀ := by
      -- Build `gC` as a product of `coroot_torus_mem_commutator` elements.
      have hprod_comm : ∀ (F_j : Finset (Fin r)), ∃ gC : L₀, gC ∈ commutator L₀ ∧
          gC.val.val = T u (fun l => ∏ j ∈ F_j, ∏ d ∈ D₀, (s j ^ m_j j d) ^ d.1 l) := by
        intro F_j
        induction F_j using Finset.induction_on with
        | empty =>
          refine ⟨1, Subgroup.one_mem _, ?_⟩
          ext i j; simp [T, ev, Matrix.diagonal_apply, Matrix.one_apply]
        | @insert j F_j' hj ih =>
          obtain ⟨g1, hg1c, hg1v⟩ := ih
          have hinner : ∀ (S_d : Finset (X r × X r)), S_d ⊆ D₀ → ∃ g2 : L₀, g2 ∈ commutator L₀ ∧
              g2.val.val = T u (fun l => ∏ d ∈ S_d, (s j ^ m_j j d) ^ d.1 l) := by
            intro S_d
            induction S_d using Finset.induction_on with
            | empty =>
              intro _
              refine ⟨1, Subgroup.one_mem _, ?_⟩
              ext i l; simp [T, ev, Matrix.diagonal_apply, Matrix.one_apply]
            | @insert d S_d' hd ihd =>
              intro hsub
              obtain ⟨ga, hgac, hgav⟩ := coroot_torus_mem_commutator hL₀
                (hsub (Finset.mem_insert_self d S_d')) (s j ^ m_j j d)
              obtain ⟨gb, hgbc, hgbv⟩ := ihd (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
              refine ⟨ga * gb, Subgroup.mul_mem _ hgac hgbc, ?_⟩
              change ga.val.val * gb.val.val = _
              rw [hgav, hgbv, T, T, T, Matrix.diagonal_mul_diagonal]
              congr 1; funext i
              rw [← Units.val_mul]; congr 1; unfold ev
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun l _ => ?_
              simp only [Finset.prod_insert hd, mul_zpow]
          obtain ⟨g2, hg2c, hg2v⟩ := hinner D₀ (Finset.Subset.refl D₀)
          refine ⟨g2 * g1, Subgroup.mul_mem _ hg2c hg1c, ?_⟩
          change g2.val.val * g1.val.val = _
          rw [hg2v, hg1v, T, T, T, Matrix.diagonal_mul_diagonal]
          congr 1; funext i
          rw [← Units.val_mul]; congr 1; unfold ev
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ => ?_
          simp only [Finset.prod_insert hj, mul_zpow]
      obtain ⟨gC, hgCc, hgCv⟩ := hprod_comm Finset.univ
      have heq_g : gT = gC * gZ := by
        apply Subtype.ext; apply Units.ext
        change gT.val.val = gC.val.val * gZ.val.val
        rw [hgT, hgCv, hgZ_val, T, T, T, Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        rw [← Units.val_mul]; congr 1; unfold ev
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [ht_eq l, mul_zpow]
      rw [heq_g, mul_inv_cancel_right]
      exact hgCc
  have hev_tZ : ∀ x : X r, ev tZ x = ∏ j : Fin r, (s j ^ (K_j j : ℤ)) ^ pair x (ez_j j) := by
    intro x
    simp only [ev, tZ]
    have hzp : ∀ (l : Fin r), (∏ j : Fin r, (s j ^ (K_j j : ℤ)) ^ ez_j j l) ^ x l =
        ∏ j : Fin r, ((s j ^ (K_j j : ℤ)) ^ ez_j j l) ^ x l := fun l => (Finset.prod_zpow _ _ _).symm
    simp_rw [hzp]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hprod_zpow : ∀ (S_l : Finset (Fin r)),
        (∏ l ∈ S_l, ((s j ^ (K_j j : ℤ)) ^ ez_j j l) ^ x l) =
          (s j ^ (K_j j : ℤ)) ^ ∑ l ∈ S_l, x l * ez_j j l := by
      intro S_l
      induction S_l using Finset.induction_on with
      | empty => simp
      | @insert l S_l' hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl, ih, ← zpow_mul, ← zpow_add, mul_comm (ez_j j l)]
    exact hprod_zpow Finset.univ
  refine ⟨tZ, gZ, hgZ_val, ?_, ?_, hgC_comm⟩
  · intro d hd
    rw [hev_tZ d.2]
    exact Finset.prod_eq_one fun j _ => by rw [hez_orth j d hd, zpow_zero]
  · intro i₀
    rw [detBlock_torus hL₀ i₀ tZ gZ hgZ_val, hev_tZ (blockSum u D₀ i₀), hev_tZ (u i₀), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pair_blockSum_of_orth u D₀ i₀ (hez_orth j), ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    congr 1; ring

/-- Any single element `x ∈ L₀` has a positive power whose block determinants match those of a
central torus element `T u tZ` (`ev tZ d.2 = 1` for all `d ∈ D₀`). -/
theorem exists_central_torus_pow_detBlock [CharZero k] [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap)) (x : L₀) :
    ∃ (m : ℕ) (tZ : Fin r → kˣ),
      0 < m ∧
      (∀ d ∈ D₀, ev tZ d.2 = 1) ∧
      ∀ i₀ : Fin n, ev tZ (blockSum u D₀ i₀) = (detBlock hL₀ i₀ x) ^ m := by
  obtain ⟨F_norm, hF_pow, hdecomp_T⟩ := normalizer_torus_decomp hL₀
  have htorus_split := torus_central_split hL₀
  obtain ⟨a, ha, t, gT, hgT, hxc⟩ := hdecomp_T x
  obtain ⟨m, hm_pos, t_a, hta⟩ := hF_pow a ha
  have hdet_comm : ∀ c ∈ commutator L₀, ∀ i₀ : Fin n, detBlock hL₀ i₀ c = 1 := by
    intro c hc i₀
    have hle : commutator L₀ ≤ (detBlock hL₀ i₀).ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨g1, g2, rfl⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_inv]
      rw [mul_comm (detBlock hL₀ i₀ g1), mul_inv_cancel_right, mul_inv_cancel]
    exact hle hc
  let g_tot : L₀ := a ^ m * gT ^ m
  have hg_tot_val : g_tot.val.val = T u (fun j => t_a j * t j ^ m) := by
    have hgTm_all : ∀ q : ℕ, (gT ^ q).val.val = T u (fun j => t j ^ q) := by
      intro q
      induction q with
      | zero => ext i j; simp [T, ev, Matrix.diagonal_apply, Matrix.one_apply]
      | succ m' ih =>
        change (gT ^ m' * gT).val.val = _
        change (gT ^ m').val.val * gT.val.val = _
        rw [ih, hgT, T, T, T, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; rw [← Units.val_mul]; congr 1
        unfold ev; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only; rw [pow_succ, mul_zpow]
    change (a ^ m).val.val * (gT ^ m).val.val = _
    rw [hta, hgTm_all m, T, T, T, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; rw [← Units.val_mul]; congr 1
    unfold ev; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by rw [mul_zpow]
  obtain ⟨tZ, gZ, hgZ, hZ_cent, _, hgZ_comm⟩ := htorus_split _ g_tot hg_tot_val
  refine ⟨m, tZ, hm_pos, hZ_cent, fun i₀ => ?_⟩
  rw [← detBlock_torus hL₀ i₀ tZ gZ hgZ]
  have h1 : detBlock hL₀ i₀ gZ = detBlock hL₀ i₀ g_tot := by
    have hc := hdet_comm _ hgZ_comm i₀
    rw [map_mul, map_inv] at hc
    exact (eq_of_mul_inv_eq_one hc).symm
  have h2 : detBlock hL₀ i₀ x = detBlock hL₀ i₀ a * detBlock hL₀ i₀ gT := by
    have hc := hdet_comm _ hxc i₀
    rw [map_mul, map_inv, map_mul] at hc
    exact eq_of_mul_inv_eq_one hc
  rw [h1, h2, mul_pow]
  change detBlock hL₀ i₀ (a ^ m * gT ^ m) = _
  simp only [map_mul, map_pow]

/-- Key abelianization finiteness criterion: for any subset `S ⊆ L₀`, if every block-determinant
character `detBlock i₀` takes finitely many values on `S`, then `S` maps to a finite subset of
`L₀ / commutator L₀`. -/
theorem finite_mod_commutator_of_detBlock [CharZero k] [IsAlgClosed k]
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r} {D₀ : Finset (X r × X r)}
    (hL₀ : md k L₀ u (D₀.image Prod.swap))
    (S : Set L₀)
    (hfin : ∀ i₀ : Fin n, (detBlock hL₀ i₀ '' S).Finite) :
    ∃ R : Finset L₀, ∀ x ∈ S, ∃ a ∈ R, x * a⁻¹ ∈ commutator L₀ := by
  obtain ⟨F_norm, _, hdecomp_T⟩ := normalizer_torus_decomp hL₀
  have htorus_split := torus_central_split hL₀
  -- Step C: Combine Steps A & B! On `S`, `detBlock i₀ gZ` takes finitely many values,
  -- so `ev tZ (u i₀)` takes finitely many values, so `gZ` takes finitely many values!
  have hS_factor : ∀ x : S, ∃ a ∈ F_norm, ∃ gZ : L₀,
      (∀ i₀ : Fin n, detBlock hL₀ i₀ gZ = (detBlock hL₀ i₀ a)⁻¹ * detBlock hL₀ i₀ x.val) ∧
      (∃ tZ : Fin r → kˣ, gZ.val.val = T u tZ ∧
        ∀ i₀ : Fin n, detBlock hL₀ i₀ gZ = (ev tZ (u i₀)) ^ (blockSet u D₀ i₀).card) ∧
      x.val * (a * gZ)⁻¹ ∈ commutator L₀ := by
    intro ⟨x, hx⟩
    obtain ⟨a, ha, t, gT, hgT, hxc⟩ := hdecomp_T x
    obtain ⟨tZ, gZ, hgZ, _, hdetZ, hgTc⟩ := htorus_split t gT hgT
    have hnorm : (commutator L₀).Normal := Subgroup.commutator_normal _ _
    have hcomm_x : x * (a * gZ)⁻¹ ∈ commutator L₀ := by
      have hid : x * (a * gZ)⁻¹ = (x * (a * gT)⁻¹) * (a * (gT * gZ⁻¹) * a⁻¹) := by group
      rw [hid]
      exact Subgroup.mul_mem _ hxc (hnorm.conj_mem _ hgTc a)
    have hdet_comm : ∀ c ∈ commutator L₀, ∀ i₀ : Fin n, detBlock hL₀ i₀ c = 1 := by
      intro c hc i₀
      have hle : commutator L₀ ≤ (detBlock hL₀ i₀).ker := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨g1, g2, rfl⟩
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_inv]
        rw [mul_comm (detBlock hL₀ i₀ g1), mul_inv_cancel_right, mul_inv_cancel]
      exact hle hc
    refine ⟨a, ha, gZ, fun i₀ => ?_, ⟨tZ, hgZ, hdetZ⟩, hcomm_x⟩
    have h1 := hdet_comm _ hcomm_x i₀
    rw [map_mul, map_inv, map_mul, mul_inv_rev] at h1
    have h2 : detBlock hL₀ i₀ x * (detBlock hL₀ i₀ gZ)⁻¹ * (detBlock hL₀ i₀ a)⁻¹ = 1 := by
      simpa only [mul_assoc] using h1
    have hmul := congrArg (· * detBlock hL₀ i₀ gZ) h2
    rw [one_mul, mul_comm (detBlock hL₀ i₀ x * (detBlock hL₀ i₀ gZ)⁻¹) (detBlock hL₀ i₀ a)⁻¹,
      mul_assoc, mul_assoc, inv_mul_cancel, mul_one] at hmul
    exact hmul.symm
  choose a_x ha_x gZ_x hdet_x htZ_x hcomm_x using hS_factor
  -- Show the range of `fun x : S => a_x x * gZ_x x` is finite!
  have hfin_gZ : (Set.range gZ_x).Finite := by
    have hfin_detZ : ∀ i₀ : Fin n, (Set.range fun x : S => detBlock hL₀ i₀ (gZ_x x)).Finite := by
      intro i₀
      let F_prod : Set kˣ :=
        (fun p : kˣ × kˣ => p.1⁻¹ * p.2) '' ((detBlock hL₀ i₀ '' (F_norm : Set L₀)) ×ˢ
          (detBlock hL₀ i₀ '' S))
      have hFp : F_prod.Finite :=
        (((Finset.finite_toSet F_norm).image _).prod (hfin i₀)).image _
      refine hFp.subset ?_
      rintro _ ⟨x, rfl⟩
      change detBlock hL₀ i₀ (gZ_x x) ∈ F_prod
      rw [hdet_x x i₀]
      exact ⟨(detBlock hL₀ i₀ (a_x x), detBlock hL₀ i₀ x.val),
        ⟨⟨a_x x, ha_x x, rfl⟩, ⟨x.val, x.property, rfl⟩⟩, rfl⟩
    have hfin_diag : ∀ i₀ : Fin n, (Set.range fun x : S => (gZ_x x).val.val i₀ i₀).Finite := by
      intro i₀
      let m : ℕ := (blockSet u D₀ i₀).card
      have hm_pos : 0 < m := Finset.card_pos.mpr ⟨i₀, mem_blockSet_self u D₀ i₀⟩
      have hroots_fin : ∀ c : kˣ, {y : k | y ^ m = c.val}.Finite := by
        intro c
        let poly : Polynomial k := Polynomial.X ^ m - Polynomial.C c.val
        have hpoly_ne : poly ≠ 0 := by
          intro h0
          have hc0 := congrArg (fun p : Polynomial k => p.coeff m) h0
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
            ite_eq_left rfl, ite_eq_right hm_pos.ne', sub_zero, Polynomial.coeff_zero] at hc0
          exact one_ne_zero hc0
        refine (Finset.finite_toSet poly.roots.toFinset).subset ?_
        intro y hy
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
          Polynomial.IsRoot.def, poly, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        exact hy
      have hunion : (⋃ c ∈ Set.range (fun x : S => detBlock hL₀ i₀ (gZ_x x)),
          {y : k | y ^ m = c.val}).Finite :=
        (hfin_detZ i₀).biUnion fun c _ => hroots_fin c
      refine hunion.subset ?_
      rintro _ ⟨x, rfl⟩
      refine Set.mem_biUnion ⟨x, rfl⟩ ?_
      obtain ⟨tZ, hgZ_v, hdetZ⟩ := htZ_x x
      change ((gZ_x x).val.val i₀ i₀) ^ m = (detBlock hL₀ i₀ (gZ_x x)).val
      rw [hgZ_v, hdetZ, T, Matrix.diagonal_apply_eq, Units.val_pow_eq_pow_val]
    have hdiag_inj : Set.InjOn (fun g : L₀ => fun i : Fin n => g.val.val i i) (Set.range gZ_x) := by
      rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hdiag
      obtain ⟨t₁, ht₁, _⟩ := htZ_x x₁
      obtain ⟨t₂, ht₂, _⟩ := htZ_x x₂
      apply Subtype.ext; apply Units.ext
      change (gZ_x x₁).val.val = (gZ_x x₂).val.val
      rw [ht₁, ht₂, T, T]
      congr 1; funext i
      have hi := congrFun hdiag i
      simpa [ht₁, ht₂, T] using hi
    refine Set.Finite.of_injOn (f := fun g : L₀ => fun i : Fin n => g.val.val i i) ?_ hdiag_inj
      (Set.Finite.pi fun i₀ => hfin_diag i₀)
    rintro _ ⟨x, rfl⟩ i₀ _
    exact ⟨x, rfl⟩
  have hfin_prod : (Set.range fun x : S => a_x x * gZ_x x).Finite := by
    have hsub : Set.range (fun x : S => a_x x * gZ_x x) ⊆
        (fun p : L₀ × L₀ => p.1 * p.2) '' ((F_norm : Set L₀) ×ˢ Set.range gZ_x) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(a_x x, gZ_x x), ⟨ha_x x, ⟨x, rfl⟩⟩, rfl⟩
    exact (((Finset.finite_toSet F_norm).prod hfin_gZ).image _).subset hsub
  refine ⟨hfin_prod.toFinset, fun x hx => ?_⟩
  exact ⟨a_x ⟨x, hx⟩ * gZ_x ⟨x, hx⟩, hfin_prod.mem_toFinset.mpr ⟨⟨x, hx⟩, rfl⟩, hcomm_x ⟨x, hx⟩⟩

end CommutatorFiniteness

/-! ### Part 3: Preserving complete reducibility and ellipticity under central diagonal twists -/

section SemisimpleTwist

variable {n r : ℕ} {k Γ : Type} [Field k]

/-- Twisting `ρ` by a central diagonal torus cocycle `T u (z g)` preserves complete reducibility
on `W ∩ ker σ`. -/
theorem stable_twist_semisimple
    {L₀ : Subgroup (Mat n k)ˣ} {u : Fin n → X r}
    {W : Set Γ} {C : Γ → Prop}
    {ρ η : Γ → L₀} {z : Γ → Fin r → kˣ}
    (c₀ : Fin r → kˣ) (d : Γ → ℤ)
    (hρ_eq : ∀ g ∈ W, (ρ g).val.val = T u (z g) * (η g).val.val)
    (hT_c₀_comm : ∀ a : L₀, T u c₀ * a.val.val = a.val.val * T u c₀)
    (hT_zpow : ∀ g ∈ W, T u (z g) = Matrix.diagonal (fun i => (ev c₀ (u i) ^ d g).val))
    (hss : ∀ Y : Submodule k (Fin n → k),
      (∀ g ∈ W, C g → ∀ x ∈ Y, (ρ g).val.val.mulVec x ∈ Y) →
      ∃ Y' : Submodule k (Fin n → k),
        (∀ g ∈ W, C g → ∀ x ∈ Y', (ρ g).val.val.mulVec x ∈ Y') ∧ IsCompl Y Y') :
    ∀ Y : Submodule k (Fin n → k),
      (∀ g ∈ W, C g → ∀ x ∈ Y, (η g).val.val.mulVec x ∈ Y) →
      ∃ Y' : Submodule k (Fin n → k),
        (∀ g ∈ W, C g → ∀ x ∈ Y', (η g).val.val.mulVec x ∈ Y') ∧ IsCompl Y Y' := by
  let lam : Fin n → kˣ := fun i => ev c₀ (u i)
  let stη : Submodule k (Fin n → k) → Prop :=
    fun Z => ∀ g ∈ W, C g → ∀ x ∈ Z, (η g).val.val.mulVec x ∈ Z
  let stρ : Submodule k (Fin n → k) → Prop :=
    fun Z => ∀ g ∈ W, C g → ∀ x ∈ Z, (ρ g).val.val.mulVec x ∈ Z
  let E : kˣ → Submodule k (Fin n → k) := fun μ =>
    { carrier := {x | ∀ i, lam i ≠ μ → x i = 0}, add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a x hx i hi => by simp [hx i hi] }
  have hdiag_zero : ∀ (a : L₀) (i j : Fin n), lam i ≠ lam j → a.val.val i j = 0 := by
    intro a i j hne
    have h1 := congrArg (fun M : Mat n k => M i j) (hT_c₀_comm a)
    simp only [T, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    have h2 : ((lam i).val - (lam j).val) * a.val.val i j = 0 := by
      change (lam i).val * a.val.val i j = a.val.val i j * (lam j).val at h1
      linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (fun h => hne (Units.ext h)))
  have hE_act : ∀ (μ : kˣ) (a : L₀) (x : Fin n → k), x ∈ E μ → a.val.val.mulVec x ∈ E μ := by
    intro μ a x hx i hli
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hlj : lam j = μ
    · rw [hdiag_zero a i j (hlj ▸ hli), zero_mul]
    · rw [hx j hlj, mul_zero]
  have hE_stη : ∀ μ, stη (E μ) := fun μ g _ _ x hx => hE_act μ (η g) x hx
  have hT_on_E : ∀ g ∈ W, ∀ μ (x : Fin n → k), x ∈ E μ →
      (T u (z g)).mulVec x = (μ ^ d g).val • x := by
    intro g hg μ x hx
    rw [hT_zpow g hg]
    ext i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hli : lam i = μ
    · simp only [lam] at hli; rw [hli]
    · rw [hx i hli, mul_zero, mul_zero]
  have hst_iff_E : ∀ μ (Z : Submodule k (Fin n → k)), Z ≤ E μ → (stη Z ↔ stρ Z) := by
    intro μ Z hZ
    constructor
    · intro hZη g hg hC x hx
      rw [hρ_eq g hg, ← Matrix.mulVec_mulVec, hT_on_E g hg μ _ (hE_act μ (η g) x (hZ hx))]
      exact Z.smul_mem _ (hZη g hg hC x hx)
    · intro hZρ g hg hC x hx
      have h1 : (ρ g).val.val.mulVec x = (μ ^ d g).val • (η g).val.val.mulVec x := by
        rw [hρ_eq g hg, ← Matrix.mulVec_mulVec, hT_on_E g hg μ _ (hE_act μ (η g) x (hZ hx))]
      have hmem : (μ ^ d g).val • (η g).val.val.mulVec x ∈ Z := h1 ▸ hZρ g hg hC x hx
      have hinv := Z.smul_mem (μ ^ d g)⁻¹.val hmem
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hinv
  let SS : Submodule k (Fin n → k) → Prop := fun M =>
    stη M ∧ ∀ Z : Submodule k (Fin n → k), Z ≤ M → stη Z →
      ∃ Z' : Submodule k (Fin n → k), Z' ≤ M ∧ stη Z' ∧ Z ⊔ Z' = M ∧ Z ⊓ Z' = ⊥
  have hSS_E : ∀ μ, SS (E μ) := by
    intro μ
    refine ⟨hE_stη μ, fun Z hZ hZη => ?_⟩
    obtain ⟨Y', hY'ρ, hcompl⟩ := hss Z ((hst_iff_E μ Z hZ).mp hZη)
    refine ⟨Y' ⊓ E μ, inf_le_right, ?_, ?_, ?_⟩
    · rw [hst_iff_E μ (Y' ⊓ E μ) inf_le_right]
      intro g hg hC x hx
      exact ⟨hY'ρ g hg hC x hx.1, hE_act μ (ρ g) x hx.2⟩
    · apply le_antisymm (sup_le hZ inf_le_right)
      intro x hx
      have hmem : x ∈ Z ⊔ Y' := by rw [hcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨z, hz, y, hy, rfl⟩
      have hyE : y ∈ E μ := by
        have := (E μ).sub_mem hx (hZ hz)
        rwa [add_sub_cancel_left] at this
      exact Submodule.mem_sup.mpr ⟨z, hz, y, ⟨hy, hyE⟩, rfl⟩
    · apply le_antisymm _ bot_le
      calc Z ⊓ (Y' ⊓ E μ) ≤ Z ⊓ Y' := inf_le_inf_left Z inf_le_left
        _ = ⊥ := hcompl.inf_eq_bot
  have hSS_sup : ∀ M₁ M₂, SS M₁ → SS M₂ → SS (M₁ ⊔ M₂) := by
    intro M₁ M₂ ⟨hM₁η, hM₁⟩ ⟨hM₂η, hM₂⟩
    refine ⟨?_, fun Y hY hYη => ?_⟩
    · intro g hg hC x hx
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [Matrix.mulVec_add]
      exact Submodule.add_mem_sup (hM₁η g hg hC x₁ hx₁) (hM₂η g hg hC x₂ hx₂)
    · have hYM₁η : stη (Y ⊓ M₁) := fun g hg hC x hx =>
        ⟨hYη g hg hC x hx.1, hM₁η g hg hC x hx.2⟩
      obtain ⟨C₁, hC₁M₁, hC₁η, hC₁sup, hC₁inf⟩ := hM₁ (Y ⊓ M₁) inf_le_right hYM₁η
      have hYC₁_inf : Y ⊓ C₁ = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxY, hxC₁⟩
        have hmem : x ∈ (Y ⊓ M₁) ⊓ C₁ := ⟨⟨hxY, hC₁M₁ hxC₁⟩, hxC₁⟩
        rwa [hC₁inf] at hmem
      have hYC₁η : stη (Y ⊔ C₁) := fun g hg hC x hx => by
        rcases Submodule.mem_sup.mp hx with ⟨y, hy, c, hc, rfl⟩
        rw [Matrix.mulVec_add]
        exact Submodule.add_mem_sup (hYη g hg hC y hy) (hC₁η g hg hC c hc)
      have hM₂intη : stη ((Y ⊔ C₁) ⊓ M₂) := fun g hg hC x hx =>
        ⟨hYC₁η g hg hC x hx.1, hM₂η g hg hC x hx.2⟩
      obtain ⟨C₂, hC₂M₂, hC₂η, hC₂sup, hC₂inf⟩ := hM₂ ((Y ⊔ C₁) ⊓ M₂) inf_le_right hM₂intη
      refine ⟨C₁ ⊔ C₂, sup_le (hC₁M₁.trans le_sup_left) (hC₂M₂.trans le_sup_right), ?_, ?_, ?_⟩
      · intro g hg hC x hx
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rw [Matrix.mulVec_add]
        exact Submodule.add_mem_sup (hC₁η g hg hC x₁ hx₁) (hC₂η g hg hC x₂ hx₂)
      · apply le_antisymm (sup_le hY (sup_le (hC₁M₁.trans le_sup_left) (hC₂M₂.trans le_sup_right)))
        refine sup_le ?_ ?_
        · calc M₁ = (Y ⊓ M₁) ⊔ C₁ := hC₁sup.symm
            _ ≤ Y ⊔ C₁ := sup_le_sup_right inf_le_left C₁
            _ ≤ Y ⊔ (C₁ ⊔ C₂) := sup_le_sup_left le_sup_left Y
        · calc M₂ = ((Y ⊔ C₁) ⊓ M₂) ⊔ C₂ := hC₂sup.symm
            _ ≤ (Y ⊔ C₁) ⊔ C₂ := sup_le_sup_right inf_le_left C₂
            _ = Y ⊔ (C₁ ⊔ C₂) := sup_assoc _ _ _
      · rw [eq_bot_iff]
        intro y ⟨hyY, hyC⟩
        rcases Submodule.mem_sup.mp hyC with ⟨c₁, hc₁, c₂, hc₂, heq⟩
        have hc₂_mem : c₂ ∈ ((Y ⊔ C₁) ⊓ M₂) ⊓ C₂ := by
          refine ⟨⟨?_, hC₂M₂ hc₂⟩, hc₂⟩
          have hc₂_eq : c₂ = y - c₁ := eq_sub_of_add_eq' heq
          rw [hc₂_eq]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hyY) (Submodule.mem_sup_right hc₁)
        rw [hC₂inf, Submodule.mem_bot] at hc₂_mem
        rw [hc₂_mem, add_zero] at heq
        have hy_mem : y ∈ Y ⊓ C₁ := ⟨hyY, heq ▸ hc₁⟩
        rwa [hYC₁_inf] at hy_mem
  have hSS_finset : ∀ s : Finset kˣ, SS (s.sup E) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      refine ⟨fun g _ _ x hx => by
          rw [Submodule.mem_bot] at hx ⊢; rw [hx, Matrix.mulVec_zero],
        fun Z hZ _ => ⟨⊥, le_rfl,
          fun g _ _ x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, Matrix.mulVec_zero],
          by simp [le_bot_iff.mp hZ], by simp⟩⟩
    | @insert μ s _ ih =>
      rw [Finset.sup_insert]
      exact hSS_sup (E μ) (s.sup E) (hSS_E μ) ih
  have hsup_top : (Finset.univ.image lam).sup E = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let x_comp : kˣ → (Fin n → k) := fun μ i => if lam i = μ then x i else 0
    have hx_sum : x = ∑ μ ∈ Finset.univ.image lam, x_comp μ := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single (lam i)]
      · simp [x_comp]
      · intro μ _ hne; simp [x_comp, Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_image_of_mem lam (Finset.mem_univ i))).elim
    rw [hx_sum]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    refine (Finset.le_sup hμ : E μ ≤ (Finset.univ.image lam).sup E) ?_
    intro i hli
    simp [x_comp, hli]
  have hSS_top : SS ⊤ := hsup_top ▸ hSS_finset (Finset.univ.image lam)
  intro Y hYη
  obtain ⟨Y', _, hY'η, hsup, hinf⟩ := hSS_top.2 Y le_top hYη
  exact ⟨Y', hY'η, ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩⟩

end SemisimpleTwist

end
end V4ELCDS
