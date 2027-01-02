import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index

noncomputable section
namespace Liuxiv.TameWeightInduction
open Polynomial

variable {G L V : Type} [Group G] [Finite G] [Field L] [Finite L]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] [Nontrivial V]

private lemma exists_eigenvector_of_pow_eq_one {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] [Nontrivial W]
    (T : Module.End K W) {m : ℕ} (hm : 0 < m) (hpow : T ^ m = 1)
    (hsplit : (X ^ m - 1 : K[X]).Splits) :
    ∃ (lam : Kˣ) (w : W), w ≠ 0 ∧ T w = lam.val • w ∧ lam ^ m = 1 := by
  have hne0 : (X ^ m - 1 : K[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp [zero_pow hm.ne'] at hev
  have haeval : aeval T (X ^ m - 1 : K[X]) = 0 := by
    simp [hpow]
  have hdvd : minpoly K T ∣ (X ^ m - 1 : K[X]) := minpoly.dvd K T haeval
  have hmsplit : (minpoly K T).Splits := hsplit.of_dvd hne0 hdvd
  have hint : IsIntegral K T := Algebra.IsIntegral.isIntegral T
  have hdeg : (minpoly K T).natDegree ≠ 0 := (minpoly.natDegree_pos hint).ne'
  obtain ⟨μ, hμ⟩ := hmsplit.exists_eval_eq_zero (by
    intro hdeg0
    exact hdeg (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (hdeg0 ▸ le_rfl)))
  have heig : T.HasEigenvalue μ := Module.End.hasEigenvalue_of_isRoot hμ
  obtain ⟨w, hw_mem, hw_ne⟩ := heig.exists_hasEigenvector
  have hw_eq : T w = μ • w := Module.End.mem_eigenspace_iff.mp hw_mem
  have hpow_w : ∀ k : ℕ, (T ^ k) w = μ ^ k • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hw_eq, smul_smul, mul_comm, ← pow_succ']
  have hμpow : μ ^ m = 1 := by
    have h1 : μ ^ m • w = (1 : K) • w := by
      rw [← hpow_w m, hpow, one_apply_eq_self, one_smul]
    exact smul_left_injective K hw_ne h1
  have hμne : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at hμpow
    exact zero_ne_one hμpow
  refine ⟨Units.mk0 μ hμne, w, hw_ne, hw_eq, ?_⟩
  ext
  simpa using hμpow

private lemma pow_sub_one_dvd_pow_sub_one {K : Type*} [Field K] {a b : ℕ} (h : a ∣ b) :
    (X ^ a - 1 : K[X]) ∣ (X ^ b - 1 : K[X]) := by
  rcases h with ⟨k, rfl⟩
  refine ⟨∑ i ∈ Finset.range k, (X ^ a : K[X]) ^ i, ?_⟩
  have h1 := geom_sum_mul (X ^ a : K[X]) k
  rw [← pow_mul] at h1
  rw [mul_comm (X ^ a - 1), h1]

theorem classify (p e d q : ℕ) [Fact p.Prime] [CharP L p]
    (he : 0 < e) (hd : 0 < d) (cop : p.Coprime e) (unit : q.Coprime e)
    (t F : G) (ot : orderOf t = e) (oF : orderOf F = d)
    (rel : F*t*F⁻¹ = t^q)
    (normal : Function.Bijective (fun a : Fin e × Fin d => t^a.1.val * F^a.2.val))
    (st : (X^e - 1 : L[X]).Splits) (sf : (X^d - 1 : L[X]).Splits)
    (ρ : Representation L G V) (irr : Representation.IsIrreducible ρ) :
    ∃ (f u : ℕ) (v : V) (weights : Fin f → Lˣ) (H J : Subgroup G),
      0 < f ∧ f ∣ d ∧ 0 < u ∧ u ∣ d / f ∧ p.Coprime (e*u) ∧
      H = Subgroup.closure {t, F^f} ∧ J = Subgroup.zpowers (F^(f*u)) ∧ J ≤ H ∧
      H.index = f ∧ (J.subgroupOf H).index = e*u ∧
      Function.Injective weights ∧
      (∃ b : Module.Basis (Fin f) L V, ∀ i, b i = ρ (F^i.val) v ∧
        ρ t (b i) = (weights i).val • b i) ∧
      ∃ (hF : F^f ∈ H) (χ : H →* Lˣ) (τ : Representation L H L),
        orderOf (χ ⟨F^f,hF⟩) = u ∧ J.subgroupOf H ≤ χ.ker ∧
        (∀ h : H, ρ h.val v = (χ h).val • v) ∧
        (∀ h x, τ h x = (χ h).val * x) ∧
        ∃ E : V ≃ₗ[L] Representation.coindV H.subtype τ,
          (∀ g x, E (ρ g x) = Representation.coind H.subtype τ g (E x)) ∧
          (E v).val 1 = 1 ∧ (∀ g ∉ H, (E v).val g = 0) := by
  classical
  have _ : True :=
    (fun (_ : Finite G) (_ : Finite L) (_ : FiniteDimensional L V) (_ : Nontrivial V) => trivial)
      inferInstance inferInstance inferInstance inferInstance
  -- Basic group relations in G
  have ht_pow : t ^ e = 1 := ot ▸ pow_orderOf_eq_one t
  have hF_pow : F ^ d = 1 := oF ▸ pow_orderOf_eq_one F
  have hFt : F * t = t ^ q * F := by
    calc F * t = (F * t * F⁻¹) * F := by group
      _ = t ^ q * F := by rw [rel]
  have hFpow_t : ∀ k : ℕ, F ^ k * t = t ^ (q ^ k) * F ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow_comm : ∀ m : ℕ, F * t ^ m = t ^ (q * m) * F := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          calc F * t ^ (m + 1) = (F * t ^ m) * t := by rw [pow_succ, mul_assoc]
            _ = t ^ (q * m) * (F * t) := by rw [ihm, mul_assoc]
            _ = t ^ (q * m) * (t ^ q * F) := by rw [hFt]
            _ = t ^ (q * (m + 1)) * F := by
              rw [← mul_assoc, ← pow_add, mul_add, mul_one]
      calc F ^ (k + 1) * t = F * (F ^ k * t) := by rw [pow_succ', mul_assoc]
        _ = F * (t ^ (q ^ k) * F ^ k) := by rw [ih]
        _ = (F * t ^ (q ^ k)) * F ^ k := by rw [← mul_assoc]
        _ = (t ^ (q * q ^ k) * F) * F ^ k := by rw [hpow_comm (q ^ k)]
        _ = t ^ (q ^ (k + 1)) * F ^ (k + 1) := by rw [mul_assoc, ← pow_succ', ← pow_succ']
  have hFpow_tpow : ∀ k a : ℕ, F ^ k * t ^ a = t ^ (q ^ k * a) * F ^ k := by
    intro k a
    induction a with
    | zero => simp
    | succ a iha =>
      calc F ^ k * t ^ (a + 1) = (F ^ k * t ^ a) * t := by rw [pow_succ, mul_assoc]
        _ = t ^ (q ^ k * a) * (F ^ k * t) := by rw [iha, mul_assoc]
        _ = t ^ (q ^ k * a) * (t ^ (q ^ k) * F ^ k) := by rw [hFpow_t k]
        _ = t ^ (q ^ k * (a + 1)) * F ^ k := by
          rw [← mul_assoc, ← pow_add, mul_add, mul_one]
  -- Pick inverse r of q modulo e
  have hr_ex : ∃ r : ℕ, q * r ≡ 1 [MOD e] := by
    let uq : ZMod e := q
    have hcop_z : IsUnit uq := (ZMod.isUnit_iff_coprime q e).mpr unit
    obtain ⟨ur, hur⟩ := hcop_z
    refine ⟨(ur⁻¹ : (ZMod e)ˣ).val.val, ?_⟩
    have : NeZero e := ⟨he.ne'⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    change uq * (ur⁻¹ : (ZMod e)ˣ).val = 1
    rw [← hur]
    exact Units.mul_inv ur
  obtain ⟨r, hr_mod⟩ := hr_ex
  have ht_mod : ∀ a b : ℕ, a ≡ b [MOD e] → t ^ a = t ^ b := by
    intro a b hab
    rw [← ot] at hab
    exact pow_eq_pow_iff_modEq.mpr hab
  have ht_eq_tqr : t = (t ^ q) ^ r := by
    rw [← pow_mul]
    exact (pow_one t).symm.trans (ht_mod 1 (q * r) hr_mod.symm)
  have htF : t * F = F * t ^ r := by
    have h1 : F * t ^ r = t ^ (q * r) * F := by
      simpa using hFpow_tpow 1 r
    rw [h1, ht_mod (q * r) 1 hr_mod, pow_one]
  have ht_Fpow : ∀ k : ℕ, t * F ^ k = F ^ k * t ^ (r ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow_r : ∀ m : ℕ, t ^ m * F = F * t ^ (r * m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          calc t ^ (m + 1) * F = t ^ m * (t * F) := by rw [pow_succ, mul_assoc]
            _ = t ^ m * (F * t ^ r) := by rw [htF]
            _ = (t ^ m * F) * t ^ r := by rw [← mul_assoc]
            _ = (F * t ^ (r * m)) * t ^ r := by rw [ihm]
            _ = F * t ^ (r * (m + 1)) := by rw [mul_assoc, ← pow_add, mul_add, mul_one]
      calc t * F ^ (k + 1) = (t * F ^ k) * F := by rw [pow_succ, mul_assoc]
        _ = (F ^ k * t ^ (r ^ k)) * F := by rw [ih]
        _ = F ^ k * (t ^ (r ^ k) * F) := by rw [mul_assoc]
        _ = F ^ k * (F * t ^ (r * r ^ k)) := by rw [hpow_r (r ^ k)]
        _ = F ^ (k + 1) * t ^ (r ^ (k + 1)) := by rw [← mul_assoc, ← pow_succ, ← pow_succ']
  -- Step 1: Find an eigenvector of ρ t
  have hρt_pow : (ρ t) ^ e = 1 := by
    rw [← map_pow, ht_pow, map_one]
  obtain ⟨lam₀, w₀, hw₀_ne, hw₀_eig, hlam₀_pow⟩ :=
    exists_eigenvector_of_pow_eq_one (ρ t) he hρt_pow st
  -- Action of ρ F on ρ t-eigenvectors
  have hρt_Fpow : ∀ (k : ℕ) (w : V) (lam : Lˣ), ρ t w = lam.val • w →
      ρ t (ρ (F ^ k) w) = (lam ^ (r ^ k)).val • (ρ (F ^ k) w) := by
    intro k w lam hw
    have h1 : ∀ m : ℕ, ρ (t ^ m) w = (lam ^ m).val • w := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', map_mul, mul_apply_eq_comp, ihm, map_smul, hw, smul_smul]
        simp [pow_succ', mul_comm]
    calc ρ t (ρ (F ^ k) w)
        = ρ (t * F ^ k) w := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ (F ^ k * t ^ (r ^ k)) w := by rw [ht_Fpow k]
      _ = ρ (F ^ k) (ρ (t ^ (r ^ k)) w) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ (F ^ k) ((lam ^ (r ^ k)).val • w) := by rw [h1 (r ^ k)]
      _ = (lam ^ (r ^ k)).val • ρ (F ^ k) w := by rw [map_smul]
  -- r^d ≡ 1 mod e, so lam₀ ^ (r ^ d) = lam₀
  have hrd_mod : r ^ d ≡ 1 [MOD e] := by
    have h1 : t = t ^ (r ^ d) := by
      have h2 := ht_Fpow d
      rw [hF_pow, mul_one, one_mul] at h2
      exact h2
    rw [← ot]
    exact (pow_eq_pow_iff_modEq.mp (h1.symm.trans (pow_one t).symm))
  have hlam₀_mod : ∀ a b : ℕ, a ≡ b [MOD e] → lam₀ ^ a = lam₀ ^ b := by
    intro a b hab
    have hdvd_ord : orderOf lam₀ ∣ e := orderOf_dvd_of_pow_eq_one hlam₀_pow
    exact pow_eq_pow_iff_modEq.mpr (hab.of_dvd hdvd_ord)
  have hlam₀_d : lam₀ ^ (r ^ d) = lam₀ := by
    rw [hlam₀_mod (r ^ d) 1 hrd_mod, pow_one]
  -- Step 2: Define f = minimal positive k with lam₀ ^ (r ^ k) = lam₀
  have hex_f : ∃ k : ℕ, 0 < k ∧ lam₀ ^ (r ^ k) = lam₀ := ⟨d, hd, hlam₀_d⟩
  let f : ℕ := Nat.find hex_f
  have hf_spec : 0 < f ∧ lam₀ ^ (r ^ f) = lam₀ := Nat.find_spec hex_f
  have hf_pos : 0 < f := hf_spec.1
  have hf_fix : lam₀ ^ (r ^ f) = lam₀ := hf_spec.2
  have hf_min : ∀ k : ℕ, 0 < k → k < f → lam₀ ^ (r ^ k) ≠ lam₀ := fun k hk hlt =>
    fun h => (Nat.find_min hex_f hlt) ⟨hk, h⟩
  have hlam₀_iter : ∀ m : ℕ, lam₀ ^ (r ^ (f * m)) = lam₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [mul_add, mul_one, pow_add, pow_mul, ihm, hf_fix]
  have hf_dvd_d : f ∣ d := by
    have hrem : lam₀ ^ (r ^ (d % f)) = lam₀ := by
      have hdiv : d = f * (d / f) + d % f := (Nat.div_add_mod d f).symm
      have h1 : lam₀ ^ (r ^ d) = lam₀ ^ (r ^ (d % f)) := by
        conv_lhs => rw [hdiv, pow_add, pow_mul, hlam₀_iter (d / f)]
      rw [← h1, hlam₀_d]
    have hmod_lt : d % f < f := Nat.mod_lt d hf_pos
    by_contra hndvd
    have hmod_pos : 0 < d % f := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    exact hf_min (d % f) hmod_pos hmod_lt hrem
  -- Weights are injective
  let weights : Fin f → Lˣ := fun i => lam₀ ^ (r ^ i.val)
  have hweights_inj : Function.Injective weights := by
    have hstep : ∀ i j : Fin f, i.val < j.val → weights i = weights j → False := by
      intro i j hlt hij
      have hdiff_pos : 0 < j.val - i.val := Nat.sub_pos_of_lt hlt
      have hdiff_lt : j.val - i.val < f := lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
      have hfix_diff : lam₀ ^ (r ^ (j.val - i.val)) = lam₀ := by
        have h1 : r ^ i.val * r ^ (j.val - i.val) = r ^ j.val := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        have hqpow : r ^ i.val * q ^ i.val ≡ 1 [MOD e] := by
          rw [← mul_pow, mul_comm]
          simpa using hr_mod.pow i.val
        have h2 := congrArg (fun x : Lˣ => x ^ (q ^ i.val)) hij
        dsimp only [weights] at h2
        rw [← pow_mul, ← pow_mul, hlam₀_mod _ 1 hqpow, pow_one] at h2
        have h3 : r ^ j.val * q ^ i.val ≡ r ^ (j.val - i.val) [MOD e] := by
          rw [← h1, mul_comm (r ^ i.val), mul_assoc]
          simpa [mul_one] using hqpow.mul_left (r ^ (j.val - i.val))
        rw [hlam₀_mod _ _ h3] at h2
        exact h2.symm
      exact hf_min (j.val - i.val) hdiff_pos hdiff_lt hfix_diff
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact False.elim (hstep i j hlt hij)
    · exact Fin.ext heq
    · exact False.elim (hstep j i hgt hij.symm)
  -- Step 3: Eigenspace W of ρ t for lam₀ is preserved by ρ (F ^ f), pick eigenvector v
  let W : Submodule L V := Module.End.eigenspace (ρ t) lam₀.val
  have hW_nontriv : Nontrivial W := by
    refine ⟨⟨w₀, Module.End.mem_eigenspace_iff.mpr hw₀_eig⟩, 0, ?_⟩
    intro h0
    exact hw₀_ne (congrArg Subtype.val h0)
  have hFf_pres : ∀ w ∈ W, ρ (F ^ f) w ∈ W := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [hρt_Fpow f w lam₀ hw, hf_fix]
  let Tf : Module.End L W := (ρ (F ^ f)).restrict hFf_pres
  have hdf_pos : 0 < d / f := Nat.div_pos (Nat.le_of_dvd hd hf_dvd_d) hf_pos
  have hTf_pow : Tf ^ (d / f) = 1 := by
    have hpow_apply : ∀ (k : ℕ) (w : W), ((Tf ^ k) w).1 = (ρ (F ^ f) ^ k) w.1 := by
      intro k
      induction k with
      | zero => intro w; rfl
      | succ k ih =>
        intro w
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        exact congrArg (ρ (F ^ f)) (ih w)
    ext w
    change ((Tf ^ (d / f)) w).1 = w.1
    rw [hpow_apply, ← map_pow, ← pow_mul, Nat.mul_div_cancel' hf_dvd_d, hF_pow, map_one]
    rfl
  have hsplit_df : (X ^ (d / f) - 1 : L[X]).Splits := by
    have hne0 : (X ^ d - 1 : L[X]) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 0) h0
      simp [zero_pow hd.ne'] at hev
    exact sf.of_dvd hne0 (pow_sub_one_dvd_pow_sub_one (Nat.div_dvd_of_dvd hf_dvd_d))
  obtain ⟨μ, vW, hvW_ne, hvW_eig, hμ_pow⟩ :=
    exists_eigenvector_of_pow_eq_one Tf hdf_pos hTf_pow hsplit_df
  let v : V := vW.1
  have hv_ne : v ≠ 0 := fun h0 => hvW_ne (Subtype.ext h0)
  have hv_t : ρ t v = lam₀.val • v := Module.End.mem_eigenspace_iff.mp vW.2
  have hv_Ff : ρ (F ^ f) v = μ.val • v := congrArg Subtype.val hvW_eig
  -- Step 4: u = orderOf μ, basic divisibility and coprimality
  let u : ℕ := orderOf μ
  have hu_pos : 0 < u := orderOf_pos μ
  have hu_dvd : u ∣ d / f := orderOf_dvd_of_pow_eq_one hμ_pow
  have hpu : p.Coprime u := by
    have hu_dvd_units : u ∣ Nat.card Lˣ := orderOf_dvd_natCard μ
    have hcard_L : p ∣ Nat.card L := by
      have hord1 : addOrderOf (1 : L) = p := by
        rw [addOrderOf_eq_iff (Fact.out : p.Prime).pos]
        refine ⟨by simp [CharP.cast_eq_zero], fun m hmp hm => ?_⟩
        intro h0
        have hpm : p ∣ m := (CharP.cast_eq_zero_iff L p m).mp (by simpa using h0)
        exact (Nat.le_of_dvd hm hpm).not_gt hmp
      rw [← hord1]
      exact addOrderOf_dvd_natCard (1 : L)
    have hcard_gt1 : 1 < Nat.card L := Finite.one_lt_card
    have hcard_units : Nat.card Lˣ = Nat.card L - 1 := by
      let : Fintype L := Fintype.ofFinite L
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
    have hp_cop_sub : p.Coprime (Nat.card L - 1) := by
      rcases hcard_L with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, mul_zero] at hk
        omega
      rw [hk]
      have h1 : (p * k - 1) + 1 = p * k := Nat.sub_add_cancel (by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        nlinarith)
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd_gcd : Nat.gcd p (p * k - 1) ∣ 1 := by
        have hgd1 : Nat.gcd p (p * k - 1) ∣ p * k :=
          (Nat.gcd_dvd_left p (p * k - 1)).trans (dvd_mul_right p k)
        have hgd2 : Nat.gcd p (p * k - 1) ∣ p * k - 1 := Nat.gcd_dvd_right p (p * k - 1)
        have hsub := Nat.dvd_sub hgd1 hgd2
        rwa [Nat.sub_sub_self (by have hp2 := (Fact.out : p.Prime).two_le; nlinarith)] at hsub
      exact Nat.eq_one_of_dvd_one hdvd_gcd
    rw [hcard_units] at hu_dvd_units
    exact hp_cop_sub.coprime_dvd_right hu_dvd_units
  have hpeu : p.Coprime (e * u) := cop.mul_right hpu
  -- Step 5: Define H and J, prove membership, containment, and indices
  let H : Subgroup G := Subgroup.closure {t, F ^ f}
  let J : Subgroup G := Subgroup.zpowers (F ^ (f * u))
  have ht_H : t ∈ H := Subgroup.subset_closure (by simp)
  have hFf_H : F ^ f ∈ H := Subgroup.subset_closure (by simp)
  have hJ_le_H : J ≤ H := by
    rw [Subgroup.zpowers_le]
    rw [pow_mul]
    exact H.pow_mem hFf_H u
  have hH_mem : ∀ g : G, g ∈ H ↔ ∃ (a : Fin e) (k : Fin (d / f)), g = t ^ a.val * F ^ (f * k.val) := by
    intro g
    constructor
    · intro hg
      let S : Set G := {x | ∃ (a : Fin e) (k : Fin (d / f)), x = t ^ a.val * F ^ (f * k.val)}
      have h1S : (1 : G) ∈ S := ⟨⟨0, he⟩, ⟨0, hdf_pos⟩, by simp⟩
      have hmulS : ∀ x y, x ∈ S → y ∈ S → x * y ∈ S := by
        rintro _ _ ⟨a₁, k₁, rfl⟩ ⟨a₂, k₂, rfl⟩
        refine ⟨⟨(a₁.val + q ^ (f * k₁.val) * a₂.val) % e, Nat.mod_lt _ he⟩,
          ⟨(k₁.val + k₂.val) % (d / f), Nat.mod_lt _ hdf_pos⟩, ?_⟩
        have hF_mod : ∀ m : ℕ, F ^ (f * m) = F ^ (f * (m % (d / f))) := by
          intro m
          have hdiv : f * m = d * (m / (d / f)) + f * (m % (d / f)) := by
            have := Nat.div_add_mod m (d / f)
            calc f * m = f * ((d / f) * (m / (d / f)) + m % (d / f)) := by rw [this]
              _ = (f * (d / f)) * (m / (d / f)) + f * (m % (d / f)) := by ring
              _ = d * (m / (d / f)) + f * (m % (d / f)) := by rw [Nat.mul_div_cancel' hf_dvd_d]
          rw [hdiv, pow_add, pow_mul, hF_pow, one_pow, one_mul]
        calc (t ^ a₁.val * F ^ (f * k₁.val)) * (t ^ a₂.val * F ^ (f * k₂.val))
            = t ^ a₁.val * (F ^ (f * k₁.val) * t ^ a₂.val) * F ^ (f * k₂.val) := by group
          _ = t ^ a₁.val * (t ^ (q ^ (f * k₁.val) * a₂.val) * F ^ (f * k₁.val)) * F ^ (f * k₂.val) := by
              rw [hFpow_tpow]
          _ = t ^ (a₁.val + q ^ (f * k₁.val) * a₂.val) * F ^ (f * (k₁.val + k₂.val)) := by
              rw [← mul_assoc, ← pow_add, mul_assoc, ← pow_add, ← mul_add]
          _ = t ^ ((a₁.val + q ^ (f * k₁.val) * a₂.val) % e) * F ^ (f * ((k₁.val + k₂.val) % (d / f))) := by
              rw [ht_mod _ _ (Nat.mod_modEq _ e).symm, hF_mod]
      have hpowS : ∀ x, x ∈ S → ∀ n : ℕ, x ^ n ∈ S := by
        intro x hx n
        induction n with
        | zero => simpa using h1S
        | succ n ihn => rw [pow_succ]; exact hmulS _ _ ihn hx
      have hinvS : ∀ x, x ∈ S → x⁻¹ ∈ S := by
        intro x hx
        have hox : 0 < orderOf x := orderOf_pos x
        have hxinv : x⁻¹ = x ^ (orderOf x - 1) := by
          have h1 : x * x ^ (orderOf x - 1) = 1 := by
            rw [← pow_succ', Nat.sub_add_cancel hox, pow_orderOf_eq_one]
          exact inv_eq_of_mul_eq_one_right h1
        rw [hxinv]
        exact hpowS x hx _
      let HS : Subgroup G :=
        { carrier := S
          one_mem' := h1S
          mul_mem' := fun hx hy => hmulS _ _ hx hy
          inv_mem' := fun hx => hinvS _ hx }
      have hle : H ≤ HS := by
        rw [Subgroup.closure_le]
        rintro x (hx | hx)
        · rw [hx]
          by_cases he1 : e = 1
          · refine ⟨⟨0, he⟩, ⟨0, hdf_pos⟩, ?_⟩
            have ht1 : t = 1 := orderOf_eq_one_iff.mp (ot.trans he1)
            simp [ht1]
          · refine ⟨⟨1, by omega⟩, ⟨0, hdf_pos⟩, by simp⟩
        · rw [hx]
          by_cases hdf1 : d / f = 1
          · refine ⟨⟨0, he⟩, ⟨0, hdf_pos⟩, ?_⟩
            have hfd : f = d := by
              have h1 := Nat.mul_div_cancel' hf_dvd_d
              rw [hdf1, mul_one] at h1
              exact h1
            have hFf1 : F ^ f = 1 := by rw [hfd, hF_pow]
            simp [hFf1]
          · refine ⟨⟨0, he⟩, ⟨1, by omega⟩, by simp⟩
      exact hle hg
    · rintro ⟨a, k, rfl⟩
      rw [pow_mul]
      exact H.mul_mem (H.pow_mem ht_H a.val) (H.pow_mem hFf_H k.val)
  -- Index of H is f
  have hcard_G : Nat.card G = e * d := by
    rw [← Nat.card_congr (Equiv.ofBijective _ normal)]
    simp
  have hcard_H : Nat.card H = e * (d / f) := by
    let φH : Fin e × Fin (d / f) → H := fun ak =>
      ⟨t ^ ak.1.val * F ^ (f * ak.2.val), (hH_mem _).mpr ⟨ak.1, ak.2, rfl⟩⟩
    have hφH_bij : Function.Bijective φH := by
      constructor
      · intro ak₁ ak₂ h
        have hval : t ^ ak₁.1.val * F ^ (f * ak₁.2.val) = t ^ ak₂.1.val * F ^ (f * ak₂.2.val) :=
          congrArg Subtype.val h
        have hlt1 : f * ak₁.2.val < d := by
          calc f * ak₁.2.val < f * (d / f) := Nat.mul_lt_mul_of_pos_left ak₁.2.isLt hf_pos
            _ = d := Nat.mul_div_cancel' hf_dvd_d
        have hlt2 : f * ak₂.2.val < d := by
          calc f * ak₂.2.val < f * (d / f) := Nat.mul_lt_mul_of_pos_left ak₂.2.isLt hf_pos
            _ = d := Nat.mul_div_cancel' hf_dvd_d
        have hpair := normal.1 (a₁ := (ak₁.1, ⟨f * ak₁.2.val, hlt1⟩))
          (a₂ := (ak₂.1, ⟨f * ak₂.2.val, hlt2⟩)) hval
        have h1 : ak₁.1 = ak₂.1 := congrArg (Prod.fst : Fin e × Fin d → Fin e) hpair
        have h2 : f * ak₁.2.val = f * ak₂.2.val := congrArg (fun p : Fin e × Fin d => p.2.val) hpair
        exact Prod.ext h1 (Fin.ext (Nat.eq_of_mul_eq_mul_left hf_pos h2))
      · rintro ⟨g, hg⟩
        rcases (hH_mem g).mp hg with ⟨a, k, rfl⟩
        exact ⟨(a, k), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective φH hφH_bij)]
    simp
  have hH_index : H.index = f := by
    have hmul := Subgroup.index_mul_card H
    rw [hcard_H, hcard_G] at hmul
    have hpos : 0 < e * (d / f) := Nat.mul_pos he hdf_pos
    have h1 : H.index * (e * (d / f)) = f * (e * (d / f)) := by
      rw [hmul]
      calc e * d = e * (f * (d / f)) := by rw [Nat.mul_div_cancel' hf_dvd_d]
        _ = f * (e * (d / f)) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  -- Index of J in H is e * u
  have hfu_dvd_d : f * u ∣ d := by
    rcases hu_dvd with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc d = f * (d / f) := (Nat.mul_div_cancel' hf_dvd_d).symm
      _ = f * (u * m) := by rw [hm]
      _ = (f * u) * m := by ring
  have hcard_J : Nat.card J = d / (f * u) := by
    rw [Nat.card_zpowers, orderOf_pow' F (Nat.mul_pos hf_pos hu_pos).ne', oF,
      Nat.gcd_eq_right hfu_dvd_d]
  have hJH_index : (J.subgroupOf H).index = e * u := by
    have hmul := Subgroup.index_mul_card (J.subgroupOf H)
    have hcard_JH : Nat.card (J.subgroupOf H) = Nat.card J := by
      let eJ : J.subgroupOf H ≃ J :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hJ_le_H x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr eJ
    rw [hcard_JH, hcard_J, hcard_H] at hmul
    have hpos : 0 < d / (f * u) := Nat.div_pos (Nat.le_of_dvd hd hfu_dvd_d) (Nat.mul_pos hf_pos hu_pos)
    have h1 : (J.subgroupOf H).index * (d / (f * u)) = (e * u) * (d / (f * u)) := by
      rw [hmul]
      have hfu_cancel : f * u * (d / (f * u)) = d := Nat.mul_div_cancel' hfu_dvd_d
      have h2 : u * (d / (f * u)) = d / f := by
        apply Nat.eq_of_mul_eq_mul_left hf_pos
        calc f * (u * (d / (f * u))) = f * u * (d / (f * u)) := by ring
          _ = d := hfu_cancel
          _ = f * (d / f) := (Nat.mul_div_cancel' hf_dvd_d).symm
      rw [mul_assoc, h2]
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  -- Step 6: Basis b i = ρ (F ^ i) v of V
  let bfun : Fin f → V := fun i => ρ (F ^ i.val) v
  have hbfun_eig : ∀ i : Fin f, ρ t (bfun i) = (weights i).val • bfun i := fun i =>
    hρt_Fpow i.val v lam₀ hv_t
  have hbfun_ne : ∀ i : Fin f, bfun i ≠ 0 := by
    intro i h0
    have h1 : v = 0 := by
      have := congrArg (ρ (F ^ i.val)⁻¹) h0
      rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self] at this
      exact this
    exact hv_ne h1
  have hbfun_li : LinearIndependent L bfun := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hinj_val : Function.Injective (fun j : Fin f => (weights j).val) :=
      fun j₁ j₂ h => hweights_inj (Units.ext h)
    have hind : iSupIndep (fun j : Fin f => Module.End.eigenspace (ρ t) (weights j).val) :=
      (Module.End.eigenspaces_iSupIndep (ρ t)).comp hinj_val
    have hdisj : Disjoint (Module.End.eigenspace (ρ t) (weights i).val)
        (⨆ (j : Fin f) (_ : j ≠ i), Module.End.eigenspace (ρ t) (weights j).val) := hind i
    have hmem1 : c i • bfun i ∈ Module.End.eigenspace (ρ t) (weights i).val :=
      Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.mpr (hbfun_eig i))
    have hmem2 : -(∑ j ∈ s.erase i, c j • bfun j) ∈
        ⨆ (j : Fin f) (_ : j ≠ i), Module.End.eigenspace (ρ t) (weights j).val := by
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hne
        (Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.mpr (hbfun_eig j))))
    have heq : c i • bfun i = -(∑ j ∈ s.erase i, c j • bfun j) := by
      rw [← Finset.add_sum_erase s _ hi] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    rw [← heq] at hmem2
    have h0 : c i • bfun i = 0 := (Submodule.disjoint_def.mp hdisj) _ hmem1 hmem2
    exact (smul_eq_zero.mp h0).resolve_right (hbfun_ne i)
  have hspan_top : Submodule.span L (Set.range bfun) = ⊤ := by
    let U : Submodule L V := Submodule.span L (Set.range bfun)
    have hU_t : ∀ x ∈ U, ρ t x ∈ U := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact U.add_mem h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact U.smul_mem c h1) hx
      rintro _ ⟨i, rfl⟩
      rw [hbfun_eig i]
      exact U.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hU_F : ∀ x ∈ U, ρ F x ∈ U := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact U.add_mem h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact U.smul_mem c h1) hx
      rintro _ ⟨i, rfl⟩
      change ρ F (ρ (F ^ i.val) v) ∈ U
      rw [← mul_apply_eq_comp, ← map_mul, ← pow_succ']
      by_cases hlt : i.val + 1 < f
      · exact Submodule.subset_span ⟨⟨i.val + 1, hlt⟩, rfl⟩
      · have heq : i.val + 1 = f := by omega
        rw [heq, hv_Ff]
        have hvU : v ∈ U := by
          have : bfun ⟨0, hf_pos⟩ = v := by simp [bfun]
          rw [← this]
          exact Submodule.subset_span ⟨⟨0, hf_pos⟩, rfl⟩
        exact U.smul_mem _ hvU
    have hU_inv : ∀ g : G, ∀ x ∈ U, ρ g x ∈ U := by
      have hU_tpow : ∀ m : ℕ, ∀ x ∈ U, ρ (t ^ m) x ∈ U := by
        intro m
        induction m with
        | zero => intro x hx; simpa using hx
        | succ m ih =>
          intro x hx
          rw [pow_succ', map_mul, mul_apply_eq_comp]
          exact hU_t _ (ih x hx)
      have hU_Fpow : ∀ m : ℕ, ∀ x ∈ U, ρ (F ^ m) x ∈ U := by
        intro m
        induction m with
        | zero => intro x hx; simpa using hx
        | succ m ih =>
          intro x hx
          rw [pow_succ', map_mul, mul_apply_eq_comp]
          exact hU_F _ (ih x hx)
      intro g x hx
      obtain ⟨⟨a, k⟩, rfl⟩ := normal.2 g
      rw [map_mul, mul_apply_eq_comp]
      exact hU_tpow a.val _ (hU_Fpow k.val x hx)
    let Usub : Subrepresentation ρ :=
      { toSubmodule := U
        apply_mem_toSubmodule := fun g _ hx => hU_inv g _ hx }
    have hU_ne_bot : Usub ≠ ⊥ := by
      intro hbot
      have hvU : v ∈ Usub.toSubmodule := by
        have : bfun ⟨0, hf_pos⟩ = v := by simp [bfun]
        rw [← this]
        exact Submodule.subset_span ⟨⟨0, hf_pos⟩, rfl⟩
      rw [hbot] at hvU
      exact hv_ne hvU
    have hU_top : Usub = ⊤ := (irr.eq_bot_or_eq_top Usub).resolve_left hU_ne_bot
    exact congrArg Subrepresentation.toSubmodule hU_top
  let b : Module.Basis (Fin f) L V := Module.Basis.mk hbfun_li (by rw [hspan_top])
  have hb_apply : ∀ i : Fin f, b i = ρ (F ^ i.val) v := fun i => Module.Basis.mk_apply _ _ i
  -- Step 7: Character χ : H →* Lˣ and 1D representation τ : Representation L H L
  have hv_H_eig : ∀ h : H, ∃ c : Lˣ, ρ h.val v = c.val • v := by
    let S_eig : Subgroup G :=
      { carrier := {g : G | ∃ c : Lˣ, ρ g v = c.val • v}
        one_mem' := ⟨1, by simp [one_apply_eq_self]⟩
        mul_mem' := by
          rintro g₁ g₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          refine ⟨c₁ * c₂, ?_⟩
          rw [map_mul, mul_apply_eq_comp, h₂, map_smul, h₁, smul_smul, Units.val_mul, mul_comm]
        inv_mem' := by
          rintro g ⟨c, hc⟩
          refine ⟨c⁻¹, ?_⟩
          have h1 := congrArg (ρ g⁻¹) hc
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
            one_apply_eq_self, map_smul] at h1
          have h2 := congrArg (fun x : V => c⁻¹.val • x) h1
          rw [smul_smul, Units.inv_mul, one_smul] at h2
          exact h2.symm }
    have hH_le : H ≤ S_eig := by
      rw [Subgroup.closure_le]
      rintro x (hx | hx)
      · rw [hx]; exact ⟨lam₀, hv_t⟩
      · rw [hx]; exact ⟨μ, hv_Ff⟩
    intro h
    exact hH_le h.2
  choose χfun hχfun using hv_H_eig
  have hχ_mul : ∀ h₁ h₂ : H, χfun (h₁ * h₂) = χfun h₁ * χfun h₂ := by
    intro h₁ h₂
    apply Units.ext
    apply smul_left_injective L hv_ne
    dsimp only
    rw [← hχfun (h₁ * h₂), Subgroup.coe_mul, map_mul, mul_apply_eq_comp,
      hχfun h₂, map_smul, hχfun h₁, smul_smul, Units.val_mul, mul_comm]
  let χ : H →* Lˣ := MonoidHom.mk' χfun hχ_mul
  have hχ_apply : ∀ h : H, ρ h.val v = (χ h).val • v := hχfun
  have hχ_Ff : χ ⟨F ^ f, hFf_H⟩ = μ := by
    apply Units.ext
    apply smul_left_injective L hv_ne
    dsimp only
    have h1 := hχ_apply ⟨F ^ f, hFf_H⟩
    rw [← h1]
    exact hv_Ff
  have hχ_ord : orderOf (χ ⟨F ^ f, hFf_H⟩) = u := by
    rw [hχ_Ff]
  have hJ_le_ker : J.subgroupOf H ≤ χ.ker := by
    rintro ⟨g, hg⟩ hmem
    rw [Subgroup.mem_subgroupOf] at hmem
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, rfl⟩
    rw [MonoidHom.mem_ker]
    have h1 : (⟨(F ^ (f * u)) ^ m, hg⟩ : H) = (⟨F ^ f, hFf_H⟩ : H) ^ ((u : ℤ) * m) := by
      apply Subtype.ext
      change (F ^ (f * u)) ^ m = (F ^ f) ^ ((u : ℤ) * m)
      rw [zpow_mul, zpow_natCast, pow_mul]
    rw [h1, map_zpow, hχ_Ff, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  let τ : Representation L H L :=
    { toFun := fun h => LinearMap.mulLeft L (χ h).val
      map_one' := by ext; simp
      map_mul' := fun h₁ h₂ => by ext; simp }
  have hτ_apply : ∀ (h : H) (x : L), τ h x = (χ h).val * x := fun _ _ => rfl
  -- Step 8: Explicit Frobenius reciprocity equivalence E : V ≃ₗ[L] coindV H.subtype τ
  let α : V →ₗ[L] L := b.coord ⟨0, hf_pos⟩
  have hα_b : ∀ i : Fin f, α (b i) = if i = ⟨0, hf_pos⟩ then 1 else 0 := by
    intro i
    change b.repr (b i) ⟨0, hf_pos⟩ = _
    rw [b.repr_self, Finsupp.single_apply]
  have hα_H : ∀ (h : H) (w : V), α (ρ h.val w) = (χ h).val * α w := by
    let S_α : Subgroup H :=
      { carrier := {h : H | ∀ w : V, α (ρ h.val w) = (χ h).val * α w}
        one_mem' := fun w => by simp [one_apply_eq_self]
        mul_mem' := by
          intro h₁ h₂ hh₁ hh₂ w
          rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hh₁, hh₂, map_mul, Units.val_mul,
            mul_assoc]
        inv_mem' := by
          intro h hh w
          have h1 := hh (ρ h⁻¹.val w)
          rw [← mul_apply_eq_comp, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one,
            one_apply_eq_self] at h1
          have h2 := congrArg (fun c : L => (χ h⁻¹).val * c) h1
          rw [← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
            Units.val_one, one_mul] at h2
          exact h2.symm }
    have hS_top : S_α = ⊤ := by
      rw [eq_top_iff]
      intro h _
      have ht_in : (⟨t, ht_H⟩ : H) ∈ S_α := by
        intro w
        rw [← b.sum_repr w, map_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        change (b.repr w i) * α (ρ t (b i)) = (χ ⟨t, ht_H⟩).val * (b.repr w i * α (b i))
        have hbt : ρ t (b i) = (weights i).val • b i := by
          rw [hb_apply i]
          exact hbfun_eig i
        rw [hbt, map_smul, smul_eq_mul, hα_b i]
        split_ifs with hi
        · subst hi
          have hχt : (χ ⟨t, ht_H⟩).val = lam₀.val := by
            apply smul_left_injective L hv_ne
            dsimp only
            have h1 := hχ_apply ⟨t, ht_H⟩
            rw [← h1]
            exact hv_t
          rw [hχt]
          change b.repr w ⟨0, hf_pos⟩ * ((lam₀ ^ (r ^ 0)).val * 1) =
            lam₀.val * (b.repr w ⟨0, hf_pos⟩ * 1)
          simp [mul_comm]
        · simp
      have hFf_in : (⟨F ^ f, hFf_H⟩ : H) ∈ S_α := by
        intro w
        rw [← b.sum_repr w, map_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        change (b.repr w i) * α (ρ (F ^ f) (b i)) = (χ ⟨F ^ f, hFf_H⟩).val * (b.repr w i * α (b i))
        rw [hb_apply i]
        have hcomm : ρ (F ^ f) (ρ (F ^ i.val) v) = μ.val • b i := by
          rw [← mul_apply_eq_comp, ← map_mul, ← pow_add, add_comm, pow_add, map_mul,
            mul_apply_eq_comp, hv_Ff, map_smul, hb_apply i]
        rw [hcomm, map_smul, smul_eq_mul, ← hb_apply i, hα_b i, hχ_Ff]
        split_ifs <;> ring
      have hsub : H ≤ Subgroup.map H.subtype S_α := by
        rw [Subgroup.closure_le]
        rintro x (hx | hx)
        · rw [hx]; exact ⟨⟨t, ht_H⟩, ht_in, rfl⟩
        · rw [hx]; exact ⟨⟨F ^ f, hFf_H⟩, hFf_in, rfl⟩
      rcases hsub h.2 with ⟨h', hh', heq⟩
      have : h' = h := Subtype.ext heq
      rwa [← this]
    intro h w
    have : h ∈ S_α := by rw [hS_top]; trivial
    exact this w
  let E_lm : V →ₗ[L] Representation.coindV H.subtype τ :=
    { toFun := fun x =>
        ⟨fun g => α (ρ g x), fun h g => by
          dsimp only
          rw [Subgroup.coe_subtype, map_mul, mul_apply_eq_comp, hα_H h]
          rfl⟩
      map_add' := fun x y => by ext g; simp
      map_smul' := fun c x => by ext g; simp }
  have hE_eqv : ∀ (g : G) (x : V), E_lm (ρ g x) = Representation.coind H.subtype τ g (E_lm x) := by
    intro g x
    ext g₁
    change α (ρ g₁ (ρ g x)) = α (ρ (g₁ * g) x)
    rw [map_mul, mul_apply_eq_comp]
  have hEv_one : (E_lm v).val 1 = 1 := by
    change α (ρ 1 v) = 1
    rw [map_one, one_apply_eq_self]
    have hv0 : v = b ⟨0, hf_pos⟩ := by rw [hb_apply]; simp
    rw [hv0, hα_b]
    simp
  have hEv_notH : ∀ g ∉ H, (E_lm v).val g = 0 := by
    intro g hg
    obtain ⟨⟨a, k⟩, rfl⟩ := normal.2 g
    dsimp only at hg ⊢
    let qk := k.val / f
    let rk := k.val % f
    have hrk_lt : rk < f := Nat.mod_lt k.val hf_pos
    have hqk_lt : qk < d / f := by
      have hk_lt : k.val < f * (d / f) := by rw [Nat.mul_div_cancel' hf_dvd_d]; exact k.isLt
      exact (Nat.div_lt_iff_lt_mul hf_pos).mpr (by rw [mul_comm]; exact hk_lt)
    have hdecomp : t ^ a.val * F ^ k.val = (t ^ a.val * F ^ (f * qk)) * F ^ rk := by
      rw [mul_assoc, ← pow_add, Nat.div_add_mod]
    have hpart_H : t ^ a.val * F ^ (f * qk) ∈ H :=
      (hH_mem _).mpr ⟨a, ⟨qk, hqk_lt⟩, rfl⟩
    have hrk_ne : rk ≠ 0 := by
      intro h0
      apply hg
      rw [hdecomp, h0, pow_zero, mul_one]
      exact hpart_H
    change α (ρ (t ^ a.val * F ^ k.val) v) = 0
    rw [hdecomp, map_mul, mul_apply_eq_comp,
      hα_H ⟨t ^ a.val * F ^ (f * qk), hpart_H⟩, ← hb_apply ⟨rk, hrk_lt⟩, hα_b]
    have hne_fin : (⟨rk, hrk_lt⟩ : Fin f) ≠ ⟨0, hf_pos⟩ := fun h =>
      hrk_ne (congrArg Fin.val h)
    simp [hne_fin]
  have hE_inj : Function.Injective E_lm := by
    let Ksub : Subrepresentation ρ :=
      { toSubmodule := LinearMap.ker E_lm
        apply_mem_toSubmodule := fun g x hx => by
          rw [LinearMap.mem_ker] at hx ⊢
          rw [hE_eqv g x, hx, map_zero] }
    have hK_ne_top : Ksub ≠ ⊤ := by
      intro htop
      have hv_ker : v ∈ LinearMap.ker E_lm := by
        change v ∈ Ksub.toSubmodule
        rw [htop]
        trivial
      have h1 : (E_lm v).val 1 = 0 := by rw [LinearMap.mem_ker.mp hv_ker]; rfl
      rw [hEv_one] at h1
      exact one_ne_zero h1
    have hK_bot : Ksub = ⊥ := (irr.eq_bot_or_eq_top Ksub).resolve_right hK_ne_top
    rw [← LinearMap.ker_eq_bot]
    exact congrArg Subrepresentation.toSubmodule hK_bot
  have hE_surj : Function.Surjective E_lm := by
    intro φ
    let w : V := ∑ i : Fin f, (φ.val (F ^ i.val)) • ρ (F ^ i.val)⁻¹ v
    refine ⟨w, Subtype.ext (funext fun g => ?_)⟩
    obtain ⟨⟨a, k⟩, rfl⟩ := normal.2 g
    dsimp only
    let qk := k.val / f
    let rk := k.val % f
    have hrk_lt : rk < f := Nat.mod_lt k.val hf_pos
    have hqk_lt : qk < d / f := by
      have hk_lt : k.val < f * (d / f) := by rw [Nat.mul_div_cancel' hf_dvd_d]; exact k.isLt
      exact (Nat.div_lt_iff_lt_mul hf_pos).mpr (by rw [mul_comm]; exact hk_lt)
    have hdecomp : t ^ a.val * F ^ k.val = (t ^ a.val * F ^ (f * qk)) * F ^ rk := by
      rw [mul_assoc, ← pow_add, Nat.div_add_mod]
    let hpart : H := ⟨t ^ a.val * F ^ (f * qk), (hH_mem _).mpr ⟨a, ⟨qk, hqk_lt⟩, rfl⟩⟩
    rw [hdecomp]
    have hLHS := (E_lm w).2 hpart (F ^ rk)
    have hRHS := φ.2 hpart (F ^ rk)
    rw [Subgroup.coe_subtype] at hLHS hRHS
    rw [hLHS, hRHS]
    congr 1
    -- Show (E_lm w).val (F ^ rk) = φ.val (F ^ rk)
    change α (ρ (F ^ rk) (∑ i : Fin f, (φ.val (F ^ i.val)) • ρ (F ^ i.val)⁻¹ v)) = φ.val (F ^ rk)
    rw [map_sum, map_sum]
    have hterm : ∀ i : Fin f,
        α (ρ (F ^ rk) ((φ.val (F ^ i.val)) • ρ (F ^ i.val)⁻¹ v)) =
          if i = ⟨rk, hrk_lt⟩ then φ.val (F ^ rk) else 0 := by
      intro i
      rw [map_smul, map_smul, smul_eq_mul, ← mul_apply_eq_comp, ← map_mul]
      by_cases hi : i = ⟨rk, hrk_lt⟩
      · subst hi
        simp only [↓reduceIte, mul_inv_cancel]
        change φ.val (F ^ rk) * (E_lm v).val 1 = φ.val (F ^ rk)
        rw [hEv_one, mul_one]
      · simp only [hi, ↓reduceIte]
        have hnotH : F ^ rk * (F ^ i.val)⁻¹ ∉ H := by
          intro hmem
          rcases (hH_mem _).mp hmem with ⟨a₀, k₀, heq⟩
          have h1 : F ^ rk = (t ^ a₀.val * F ^ (f * k₀.val)) * F ^ i.val := by
            rw [← heq]; group
          have h2 : t ^ (⟨0, he⟩ : Fin e).val * F ^ rk =
              t ^ a₀.val * F ^ ((f * k₀.val + i.val) % d) := by
            rw [pow_zero, one_mul, h1, mul_assoc, ← pow_add]
            congr 1
            exact pow_eq_pow_iff_modEq.mpr (by rw [oF]; exact (Nat.mod_modEq _ d).symm)
          have hpair := normal.1 (a₁ := (⟨0, he⟩, ⟨rk, lt_of_lt_of_le hrk_lt (Nat.le_of_dvd hd hf_dvd_d)⟩))
            (a₂ := (a₀, ⟨(f * k₀.val + i.val) % d, Nat.mod_lt _ hd⟩)) h2
          have hk_eq : rk = (f * k₀.val + i.val) % d := congrArg (fun p => p.2.val) hpair
          have hmod_f : rk % f = i.val % f := by
            have h1' : rk % f = ((f * k₀.val + i.val) % d) % f := congrArg (· % f) hk_eq
            rw [Nat.mod_mod_of_dvd _ hf_dvd_d, Nat.mul_add_mod] at h1'
            exact h1'
          rw [Nat.mod_eq_of_lt hrk_lt, Nat.mod_eq_of_lt i.isLt] at hmod_f
          exact hi (Fin.ext hmod_f.symm)
        have h0 : α (ρ (F ^ rk * (F ^ i.val)⁻¹) v) = 0 := hEv_notH _ hnotH
        rw [h0, mul_zero]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp
  let E : V ≃ₗ[L] Representation.coindV H.subtype τ := LinearEquiv.ofBijective E_lm ⟨hE_inj, hE_surj⟩
  -- Assemble all conclusions!
  refine ⟨f, u, v, weights, H, J, hf_pos, hf_dvd_d, hu_pos, hu_dvd, hpeu, rfl, rfl, hJ_le_H,
    hH_index, hJH_index, hweights_inj, ⟨b, fun i => ⟨hb_apply i, by rw [hb_apply i]; exact hbfun_eig i⟩⟩,
    hFf_H, χ, τ, hχ_ord, hJ_le_ker, hχ_apply, hτ_apply, E, hE_eqv, hEv_one, hEv_notH⟩

end Liuxiv.TameWeightInduction
