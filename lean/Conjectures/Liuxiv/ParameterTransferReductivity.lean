import Conjectures.Liuxiv.WeilGroupDegree
import Conjectures.Liuxiv.LGroupHomomorphism
import Conjectures.Liuxiv.FunctorialityFromReciprocity
import Mathlib.GroupTheory.Index

/-!
# Finite-index product factorization and reductivity transfer (Proposition 2.5, Step 2)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, Proposition 2.5, Steps 1–2 (pp. 15–16).

Reusing `Liuxiv.WeilGroupDegree` (`T000007`), `Liuxiv.LGroupHomomorphism` (`T000020`),
and `Liuxiv.FunctorialityFromReciprocity` (`T000069`), this module formalizes the
group-theoretic core of Proposition 2.5, Step 2:

1. **Cocycle section homomorphism and finite-index subgroup `W' = W₁ · ⟨w₁^m⟩`**:
   define `alphaHom(w) = ⟨d.a w, p w⟩`, `geomSubgroup c = (degHom c).ker`,
   `W1 = geomSubgroup c ⊓ alphaHom.ker` (proving `W1.Normal`), `a1 = d.a (w₁ ^ m)` where
   `p (w₁ ^ m) = 1`, and `Wprime = W1 ⊔ Subgroup.zpowers (w₁ ^ m)`. Prove that `a1` commutes
   with `d.f g` for all `g : G` via `(2.1)`, `d.a (w * (w₁ ^ m) ^ k) = a1 ^ k` for all
   `w ∈ W1` and `k : ℤ`, `p` is trivial on `Wprime`, and whenever `alphaHom(geomSubgroup c)`
   is finite and `0 < m`, `Wprime` has finite index in `weilSubgroup c`.
2. **Product factorization `ρ|_{W'} = inl ∘ prodMulHom ∘ pairParam`**:
   construct `prodMulHom : G × Subgroup.zpowers a1 →* H` (`(g, t) ↦ d.f g * t.1`) and
   `pairParam : Wprime →* G × Subgroup.zpowers a1`, proving the exact formula
   `transferParam p φG φH d ρπ hρπ (w * (w₁ ^ m) ^ k) = inl (d.f (ρπ ...).left * a1 ^ k)`
   and the commuting diagram `transferParam ... x.1 = inl (prodMulHom ... (pairParam ... x))`.
3. **Unipotent-radical kernel criterion and reductivity transfer**:
   prove `unipotent_kernel_eq_bot` in `G × S` when `S` has no nontrivial unipotent elements,
   and package the remaining Zariski-closure rules explicitly (`ReductivityTransferData`) to
   prove `prop25_step2_reductive` without hidden axioms.
4. **Nontrivial concrete instance** with `a1 ≠ 1`, nontrivial splitting action `p`, and
   verified finite index of `Wprime`.
-/

open Liuxiv.WeilGroupDegree Liuxiv.LGroupHomomorphism
  Liuxiv.FunctorialityFromReciprocity SemidirectProduct

namespace Liuxiv.ParameterTransferReductivity

section CocycleSectionSubgroup

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt)
  (p : weilSubgroup c →* Δ) (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))

/-- The cocycle section homomorphism `α(w) = (a(w), p(w)) : W →* H ⋊ Δ` (v2, p. 15). -/
def alphaHom : weilSubgroup c →* H ⋊[φH] Δ where
  toFun w := ⟨d.a w, p w⟩
  map_one' := SemidirectProduct.ext (cocycle_one d) (map_one p)
  map_mul' w u := SemidirectProduct.ext (d.cocycle w u) (map_mul p w u)

theorem alphaHom_apply (w : weilSubgroup c) :
    alphaHom c p φG φH d w = ⟨d.a w, p w⟩ :=
  rfl

theorem alphaHom_right (w : weilSubgroup c) :
    (alphaHom c p φG φH d w).right = p w :=
  rfl

/-- Degree-zero geometric subgroup `W⁰ = ker (degHom c) ≤ weilSubgroup c` (v2, p. 15). -/
noncomputable def geomSubgroup : Subgroup (weilSubgroup c) :=
  (degHom c).ker

theorem mem_geomSubgroup_iff (w : weilSubgroup c) :
    w ∈ geomSubgroup c ↔ degInt c w = 0 := by
  change (degHom c) w = 1 ↔ degInt c w = 0
  constructor
  · intro h
    have h1 := congrArg Multiplicative.toAdd h
    simpa [degHom_apply] using h1
  · intro h
    apply Multiplicative.toAdd.injective
    simpa [degHom_apply] using h

/-- `W₁ = W⁰ ∩ ker α`, the kernel of `α` restricted to `W⁰` (v2, p. 15). -/
noncomputable def W1 : Subgroup (weilSubgroup c) :=
  geomSubgroup c ⊓ (alphaHom c p φG φH d).ker

theorem W1_normal : (W1 c p φG φH d).Normal := by
  have h1 : (geomSubgroup c).Normal := MonoidHom.normal_ker (degHom c)
  have h2 : (alphaHom c p φG φH d).ker.Normal := MonoidHom.normal_ker _
  exact Subgroup.normal_inf_normal _ _

theorem W1_a_eq_one {w : weilSubgroup c} (hw : w ∈ W1 c p φG φH d) :
    d.a w = 1 :=
  congrArg SemidirectProduct.left hw.2

theorem W1_p_eq_one {w : weilSubgroup c} (hw : w ∈ W1 c p φG φH d) :
    p w = 1 :=
  congrArg SemidirectProduct.right hw.2

/-- The element `a₁ := a(w₁^m) ∈ H` (v2, p. 15). -/
def a1 (w₁ : weilSubgroup c) (m : ℕ) : H :=
  d.a (w₁ ^ m)

/-- By the intertwining identity `(2.1)` and `p(w₁^m) = 1`, `a₁` commutes with `f(g)` for
every `g : G` (v2, p. 16). -/
theorem a1_comm_f (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1) (g : G) :
    a1 c p φG φH d w₁ m * d.f g = d.f g * a1 c p φG φH d w₁ m := by
  have hint := d.intertwine (w₁ ^ m) g
  change d.f (φG (p (w₁ ^ m)) g) = a1 c p φG φH d w₁ m * φH (p (w₁ ^ m)) (d.f g) *
    (a1 c p φG φH d w₁ m)⁻¹ at hint
  rw [hpm, map_one, map_one, MulAut.one_apply, MulAut.one_apply] at hint
  exact (eq_mul_inv_iff_mul_eq.mp hint).symm

/-- For any `k : ℤ`, `a((w₁^m)^k) = a₁^k` because `p(w₁^m) = 1` (v2, p. 16). -/
theorem a1_zpow_eq (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1) (k : ℤ) :
    d.a ((w₁ ^ m) ^ k) = (a1 c p φG φH d w₁ m) ^ k := by
  have halph : alphaHom c p φG φH d (w₁ ^ m) = SemidirectProduct.inl (a1 c p φG φH d w₁ m) :=
    SemidirectProduct.ext rfl hpm
  have h1 := congrArg SemidirectProduct.left
    ((map_zpow (alphaHom c p φG φH d) (w₁ ^ m) k).trans
      (by rw [halph, ← map_zpow SemidirectProduct.inl]))
  exact h1

/-- Cocycle evaluation on `W₁ · ⟨w₁^m⟩`: `d.a (w * (w₁^m)^k) = a₁^k` and `p(w * (w₁^m)^k) = 1`. -/
theorem cocycle_W1_mul_zpow (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1)
    {w : weilSubgroup c} (hw : w ∈ W1 c p φG φH d) (k : ℤ) :
    d.a (w * (w₁ ^ m) ^ k) = (a1 c p φG φH d w₁ m) ^ k ∧
      p (w * (w₁ ^ m) ^ k) = 1 := by
  have hpw : p w = 1 := W1_p_eq_one c p φG φH d hw
  have haw : d.a w = 1 := W1_a_eq_one c p φG φH d hw
  constructor
  · rw [d.cocycle w ((w₁ ^ m) ^ k), haw, one_mul]
    change φH (p w) (d.a ((w₁ ^ m) ^ k)) = _
    rw [hpw, map_one, MulAut.one_apply, a1_zpow_eq c p φG φH d w₁ m hpm k]
  · rw [map_mul, hpw, one_mul, map_zpow, hpm, one_zpow]

/-- The subgroup `W' := W₁ · w₁^{mℤ} ≤ W` (v2, p. 15). -/
noncomputable def Wprime (w₁ : weilSubgroup c) (m : ℕ) : Subgroup (weilSubgroup c) :=
  W1 c p φG φH d ⊔ Subgroup.zpowers (w₁ ^ m)

theorem mem_Wprime_iff (w₁ : weilSubgroup c) (m : ℕ) (x : weilSubgroup c) :
    x ∈ Wprime c p φG φH d w₁ m ↔
      ∃ w ∈ W1 c p φG φH d, ∃ k : ℤ, x = w * (w₁ ^ m) ^ k := by
  have hnorm : (W1 c p φG φH d).Normal := W1_normal c p φG φH d
  constructor
  · intro hx
    let S : Subgroup (weilSubgroup c) :=
      { carrier := {y | ∃ w ∈ W1 c p φG φH d, ∃ k : ℤ, y = w * (w₁ ^ m) ^ k}
        one_mem' := ⟨1, (W1 c p φG φH d).one_mem, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨w, hw, k, rfl⟩ ⟨w', hw', k', rfl⟩
          refine ⟨w * ((w₁ ^ m) ^ k * w' * ((w₁ ^ m) ^ k)⁻¹),
            (W1 c p φG φH d).mul_mem hw (hnorm.conj_mem w' hw' ((w₁ ^ m) ^ k)), k + k', ?_⟩
          rw [zpow_add]
          group
        inv_mem' := by
          rintro _ ⟨w, hw, k, rfl⟩
          refine ⟨((w₁ ^ m) ^ k)⁻¹ * w⁻¹ * (w₁ ^ m) ^ k,
            hnorm.conj_mem' w⁻¹ ((W1 c p φG φH d).inv_mem hw) ((w₁ ^ m) ^ k), -k, ?_⟩
          rw [zpow_neg]
          group }
    have hle : Wprime c p φG φH d w₁ m ≤ S := by
      refine sup_le ?_ ?_
      · intro w hw
        exact ⟨w, hw, 0, by simp⟩
      · intro z hz
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        exact ⟨1, (W1 c p φG φH d).one_mem, k, by simp⟩
    exact hle hx
  · rintro ⟨w, hw, k, rfl⟩
    exact (Wprime c p φG φH d w₁ m).mul_mem
      (Subgroup.mem_sup_left hw)
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩))

theorem Wprime_p_eq_one (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1)
    {x : weilSubgroup c} (hx : x ∈ Wprime c p φG φH d w₁ m) :
    p x = 1 := by
  obtain ⟨w, hw, k, rfl⟩ := (mem_Wprime_iff c p φG φH d w₁ m x).mp hx
  exact (cocycle_W1_mul_zpow c p φG φH d w₁ m hpm hw k).2

theorem Wprime_a_mem_zpowers (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1)
    {x : weilSubgroup c} (hx : x ∈ Wprime c p φG φH d w₁ m) :
    d.a x ∈ Subgroup.zpowers (a1 c p φG φH d w₁ m) := by
  obtain ⟨w, hw, k, rfl⟩ := (mem_Wprime_iff c p φG φH d w₁ m x).mp hx
  rw [(cocycle_W1_mul_zpow c p φG φH d w₁ m hpm hw k).1]
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩

/-- Proposition 2.5, Step 2 (v2, p. 16): whenever `α(W⁰)` is finite and `0 < m`,
`W' = W₁ · w₁^{mℤ}` has finite index in `W = weilSubgroup c`. -/
theorem Wprime_finiteIndex (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (m : ℕ) (hm : 0 < m)
    (hfin : Finite ((geomSubgroup c).map (alphaHom c p φG φH d))) :
    (Wprime c p φG φH d w₁ m).FiniteIndex := by
  have : Finite ((geomSubgroup c).map (alphaHom c p φG φH d)) := hfin
  let W' := Wprime c p φG φH d w₁ m
  have hW1_le : W1 c p φG φH d ≤ W' := le_sup_left
  have hpow_le : Subgroup.zpowers (w₁ ^ m) ≤ W' := le_sup_right
  -- Surject `(geomSubgroup c).map alphaHom × Fin m` onto `weilSubgroup c ⧸ W'`
  -- using `(y, r) ↦ ⟦w₁ ^ r * g⟧` where `g ∈ geomSubgroup c` lifts `y`.
  let Ψ : ((geomSubgroup c).map (alphaHom c p φG φH d)) × Fin m →
      (weilSubgroup c ⧸ W') := fun ⟨y, r⟩ =>
    QuotientGroup.mk (w₁ ^ (r : ℕ) * y.2.choose)
  have hsurj : Function.Surjective Ψ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    let degx : ℤ := degInt c x
    have hm0 : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
    let r : ℕ := (degx % (m : ℤ)).toNat
    have hr_lt : r < m := by
      have h1 := Int.emod_nonneg degx hm0.ne'
      have h2 := Int.emod_lt_of_pos degx hm0
      omega
    have hr_cast : (r : ℤ) = degx % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg degx hm0.ne')
    let qdiv : ℤ := degx / (m : ℤ)
    have hdeg_split : degx = (r : ℤ) + (m : ℤ) * qdiv := by
      rw [hr_cast]
      exact (Int.emod_add_mul_ediv degx (m : ℤ)).symm
    -- Write `x = w₁ ^ r * g * (w₁ ^ m) ^ qdiv` with `g ∈ geomSubgroup c`.
    let g : weilSubgroup c := (w₁ ^ r)⁻¹ * x * ((w₁ ^ m) ^ qdiv)⁻¹
    have hdeg_zpow : ∀ (u : weilSubgroup c) (n : ℤ), degInt c (u ^ n) = n * degInt c u := by
      intro u n
      change (degHom c (u ^ n)).toAdd = _
      rw [map_zpow, toAdd_zpow, degHom_apply, zsmul_eq_mul, Int.cast_id]
    have hdeg_pow : ∀ (u : weilSubgroup c) (n : ℕ), degInt c (u ^ n) = (n : ℤ) * degInt c u := by
      intro u n
      simpa only [zpow_natCast] using hdeg_zpow u (n : ℤ)
    have hg_geom : g ∈ geomSubgroup c := by
      rw [mem_geomSubgroup_iff]
      dsimp only [g]
      rw [degInt_mul, degInt_mul, degInt_inv, degInt_inv, hdeg_pow, hdeg_zpow, hdeg_pow, hw₁]
      change -(↑r * 1) + degx + -(qdiv * (↑m * 1)) = 0
      have hcomm : qdiv * ((m : ℤ) * 1) = (m : ℤ) * qdiv := by rw [mul_one, mul_comm]
      rw [mul_one, hcomm, hdeg_split]
      omega
    let y : (geomSubgroup c).map (alphaHom c p φG φH d) :=
      ⟨alphaHom c p φG φH d g, ⟨g, hg_geom, rfl⟩⟩
    refine ⟨⟨y, ⟨r, hr_lt⟩⟩, ?_⟩
    change (QuotientGroup.mk (w₁ ^ r * y.2.choose) : weilSubgroup c ⧸ W') = QuotientGroup.mk x
    rw [QuotientGroup.eq]
    have hy_spec : y.2.choose ∈ geomSubgroup c ∧
        alphaHom c p φG φH d y.2.choose = alphaHom c p φG φH d g := y.2.choose_spec
    have hdiff_W1 : (y.2.choose)⁻¹ * g ∈ W1 c p φG φH d := by
      refine ⟨(geomSubgroup c).mul_mem ((geomSubgroup c).inv_mem hy_spec.1) hg_geom, ?_⟩
      change alphaHom c p φG φH d ((y.2.choose)⁻¹ * g) = 1
      rw [map_mul, map_inv, hy_spec.2, inv_mul_cancel]
    have hfactor : (w₁ ^ r * y.2.choose)⁻¹ * x = ((y.2.choose)⁻¹ * g) * (w₁ ^ m) ^ qdiv := by
      dsimp only [g]
      group
    rw [hfactor]
    exact W'.mul_mem (hW1_le hdiff_W1) (hpow_le (Subgroup.mem_zpowers_iff.mpr ⟨qdiv, rfl⟩))
  have : Finite (weilSubgroup c ⧸ W') := Finite.of_surjective Ψ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

end CocycleSectionSubgroup

section ProductFactorization

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt)
  (p : weilSubgroup c →* Δ) (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))
  (w₁ : weilSubgroup c) (m : ℕ)

/-- The product homomorphism `G × ⟨a₁⟩ →* H`, `(g, t) ↦ f(g) * t` (v2, p. 16), well-defined
because `a₁` commutes with `f(G)` by `(2.1)`. -/
def prodMulHom (hpm : p (w₁ ^ m) = 1) :
    G × Subgroup.zpowers (a1 c p φG φH d w₁ m) →* H where
  toFun gt := d.f gt.1 * gt.2.1
  map_one' := by simp
  map_mul' x y := by
    obtain ⟨kx, hkx⟩ := Subgroup.mem_zpowers_iff.mp x.2.2
    have hcomm : x.2.1 * d.f y.1 = d.f y.1 * x.2.1 := by
      rw [← hkx]
      have hc : Commute (a1 c p φG φH d w₁ m) (d.f y.1) := a1_comm_f c p φG φH d w₁ m hpm y.1
      exact (hc.zpow_left kx).eq
    change d.f (x.1 * y.1) * (x.2.1 * y.2.1) = (d.f x.1 * x.2.1) * (d.f y.1 * y.2.1)
    rw [map_mul]
    calc d.f x.1 * d.f y.1 * (x.2.1 * y.2.1)
        = d.f x.1 * (d.f y.1 * x.2.1) * y.2.1 := by simp only [mul_assoc]
      _ = d.f x.1 * (x.2.1 * d.f y.1) * y.2.1 := by rw [← hcomm]
      _ = d.f x.1 * x.2.1 * (d.f y.1 * y.2.1) := by simp only [mul_assoc]

theorem prodMulHom_apply (hpm : p (w₁ ^ m) = 1) (g : G)
    (t : Subgroup.zpowers (a1 c p φG φH d w₁ m)) :
    prodMulHom c p φG φH d w₁ m hpm (g, t) = d.f g * t.1 :=
  rfl

/-- Proposition 2.5, Step 2 formula (v2, p. 16): on `W₁ · w₁^{mℤ}`, the transferred parameter
evaluates to `ρ(w * (w₁^m)^k) = inl (f(g_{w * (w₁^m)^k}) * a₁^k)`. -/
theorem transferParam_on_Wprime (hpm : p (w₁ ^ m) = 1)
    (ρπ : weilSubgroup c →* G ⋊[φG] Δ)
    (hρπ : ∀ w, (ρπ w).right = p w)
    {w : weilSubgroup c} (hw : w ∈ W1 c p φG φH d) (k : ℤ) :
    transferParam p φG φH d ρπ hρπ (w * (w₁ ^ m) ^ k) =
      SemidirectProduct.inl
        (d.f (ρπ (w * (w₁ ^ m) ^ k)).left * (a1 c p φG φH d w₁ m) ^ k) := by
  obtain ⟨ha_eq, hp_eq⟩ := cocycle_W1_mul_zpow c p φG φH d w₁ m hpm hw k
  refine SemidirectProduct.ext ?_ hp_eq
  change d.f (ρπ (w * (w₁ ^ m) ^ k)).left * d.a (w * (w₁ ^ m) ^ k) =
    d.f (ρπ (w * (w₁ ^ m) ^ k)).left * (a1 c p φG φH d w₁ m) ^ k
  rw [ha_eq]

/-- The pair homomorphism `W' →* G × ⟨a₁⟩` sending `x ↦ ((ρπ x).left, d.a x)` (v2, p. 16). -/
noncomputable def pairParam (hpm : p (w₁ ^ m) = 1)
    (ρπ : weilSubgroup c →* G ⋊[φG] Δ)
    (hρπ : ∀ w, (ρπ w).right = p w) :
    Wprime c p φG φH d w₁ m →* G × Subgroup.zpowers (a1 c p φG φH d w₁ m) where
  toFun x := ⟨(ρπ x.1).left, ⟨d.a x.1, Wprime_a_mem_zpowers c p φG φH d w₁ m hpm x.2⟩⟩
  map_one' := Prod.ext (by simp) (Subtype.ext (cocycle_one d))
  map_mul' x y := by
    have hpx : p x.1 = 1 := Wprime_p_eq_one c p φG φH d w₁ m hpm x.2
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (ρπ (x.1 * y.1)).left = (ρπ x.1).left * (ρπ y.1).left
      rw [map_mul, SemidirectProduct.mul_left, hρπ x.1, hpx, map_one, MulAut.one_apply]
    · change d.a (x.1 * y.1) = d.a x.1 * d.a y.1
      rw [d.cocycle x.1 y.1]
      change d.a x.1 * φH (p x.1) (d.a y.1) = d.a x.1 * d.a y.1
      rw [hpx, map_one, MulAut.one_apply]

theorem pairParam_fst (hpm : p (w₁ ^ m) = 1)
    (ρπ : weilSubgroup c →* G ⋊[φG] Δ)
    (hρπ : ∀ w, (ρπ w).right = p w) (x : Wprime c p φG φH d w₁ m) :
    (pairParam c p φG φH d w₁ m hpm ρπ hρπ x).1 = (ρπ x.1).left :=
  rfl

/-- Exact factorization of `transferParam` restricted to `W'` through `G × ⟨a₁⟩` (v2, p. 16):
`transferParam ... x.1 = inl (prodMulHom ... (pairParam ... x))`. -/
theorem transferParam_restrict_Wprime_eq (hpm : p (w₁ ^ m) = 1)
    (ρπ : weilSubgroup c →* G ⋊[φG] Δ)
    (hρπ : ∀ w, (ρπ w).right = p w) (x : Wprime c p φG φH d w₁ m) :
    transferParam p φG φH d ρπ hρπ x.1 =
      SemidirectProduct.inl
        (prodMulHom c p φG φH d w₁ m hpm (pairParam c p φG φH d w₁ m hpm ρπ hρπ x)) := by
  refine SemidirectProduct.ext rfl ?_
  exact Wprime_p_eq_one c p φG φH d w₁ m hpm x.2

end ProductFactorization

section UnipotentKernelAndAssembly

/-- Proposition 2.5, Step 2 unipotent-radical kernel criterion (v2, p. 16): in `G × S`,
if `S` is diagonalizable (no nontrivial unipotent elements), then any subgroup `U ≤ G × S`
of unipotent elements whose first projection into `G` is trivial must satisfy `U = ⊥`. -/
theorem unipotent_kernel_eq_bot {G S : Type*} [Group G] [Group S]
    (IsUnip : G × S → Prop)
    (hS_diag : ∀ s : S, IsUnip (1, s) → s = 1)
    (U : Subgroup (G × S))
    (hU_unip : ∀ x ∈ U, IsUnip x)
    (hU_fst : ∀ x ∈ U, x.1 = 1) :
    U = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 : x.1 = 1 := hU_fst x hx
  have hu : IsUnip (1, x.2) := by
    have hx' : x = (1, x.2) := Prod.ext h1 rfl
    rw [← hx']
    exact hU_unip x hx
  have h2 : x.2 = 1 := hS_diag x.2 hu
  exact Subgroup.mem_bot.mpr (Prod.ext h1 h2)

/-- Explicit packaging of the remaining Zariski-closure inputs for Proposition 2.5, Step 2
(v2, p. 16): `IsReductiveG`, `IsReductiveProd`, `IsReductiveH` model reductivity of the
identity component of the Zariski closure of a subgroup of `G`, `G × ⟨a₁⟩`, and `H ⋊ Δ`. -/
structure ReductivityTransferData {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
    (c : Γ →* Multiplicative ProfiniteInt)
    (p : weilSubgroup c →* Δ) (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
    (d : WeilCocycleData (φG.comp p) (φH.comp p))
    (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1) where
  IsReductiveGFull : Subgroup (G ⋊[φG] Δ) → Prop
  IsReductiveG : Subgroup G → Prop
  IsReductiveProd : Subgroup (G × Subgroup.zpowers (a1 c p φG φH d w₁ m)) → Prop
  IsReductiveH : Subgroup (H ⋊[φH] Δ) → Prop
  IsUnipProd : G × Subgroup.zpowers (a1 c p φG φH d w₁ m) → Prop
  /-- Admissibility of `r`: `a₁` is semisimple, so the closure `S` of `⟨a₁⟩` is diagonalizable. -/
  a1_diagonalizable : ∀ s : Subgroup.zpowers (a1 c p φG φH d w₁ m), IsUnipProd (1, s) → s = 1
  /-- Unipotent radical `U_B` of `B°` for `B = closure (pairParam.range)`. -/
  unipRad : Subgroup (G × Subgroup.zpowers (a1 c p φG φH d w₁ m)) →
    Subgroup (G × Subgroup.zpowers (a1 c p φG φH d w₁ m))
  unipRad_isUnip : ∀ B, ∀ x ∈ unipRad B, IsUnipProd x
  /-- If `pr₁(B)` has reductive identity component, `unipRad B` maps trivially into `G`. -/
  unipRad_fst_trivial : ∀ B,
    IsReductiveG (B.map (MonoidHom.fst G (Subgroup.zpowers (a1 c p φG φH d w₁ m)))) →
    ∀ x ∈ unipRad B, x.1 = 1
  /-- Triviality of `unipRad B` implies `B°` is reductive. -/
  reductive_of_unipRad_bot : ∀ B, unipRad B = ⊥ → IsReductiveProd B
  /-- Finite-index subgroup restriction preserves reductivity from `ρπ(W)` to `pr₁(ρπ(W'))`. -/
  reductiveG_of_finiteIndex : ∀ (ρπ : weilSubgroup c →* G ⋊[φG] Δ)
    (hρπ : ∀ w, (ρπ w).right = p w),
    IsReductiveGFull ρπ.range →
    (Wprime c p φG φH d w₁ m).FiniteIndex →
    IsReductiveG ((pairParam c p φG φH d w₁ m hpm ρπ hρπ).range.map
      (MonoidHom.fst G (Subgroup.zpowers (a1 c p φG φH d w₁ m))))
  /-- Homomorphic image under `inl ∘ prodMulHom` preserves reductivity. -/
  reductiveH_of_prodMulHom : ∀ B, IsReductiveProd B →
    IsReductiveH (B.map (SemidirectProduct.inl.comp (prodMulHom c p φG φH d w₁ m hpm)))
  /-- Finite-index subgroup `W' ≤ W` transfers reductivity of `ρ(W')` to `ρ(W)`. -/
  reductiveH_of_finiteIndex : ∀ (ρ : weilSubgroup c →* H ⋊[φH] Δ),
    (Wprime c p φG φH d w₁ m).FiniteIndex →
    IsReductiveH ((Wprime c p φG φH d w₁ m).map ρ) →
    IsReductiveH ρ.range

/-- Proposition 2.5, Step 2 assembly (v2, p. 16): combining `Wprime_finiteIndex`,
`transferParam_restrict_Wprime_eq`, and `unipotent_kernel_eq_bot`, if `ρπ` has reductive
identity component in `G ⋊ Δ`, then the transferred parameter `ρ = transferParam p φG φH d ρπ hρπ`
has reductive identity component in `H ⋊ Δ`. -/
theorem prop25_step2_reductive {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
    (c : Γ →* Multiplicative ProfiniteInt)
    (p : weilSubgroup c →* Δ) (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
    (d : WeilCocycleData (φG.comp p) (φH.comp p))
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1) (m : ℕ) (hm : 0 < m)
    (hpm : p (w₁ ^ m) = 1)
    (hfin : Finite ((geomSubgroup c).map (alphaHom c p φG φH d)))
    (ctx : ReductivityTransferData c p φG φH d w₁ m hpm)
    (ρπ : weilSubgroup c →* G ⋊[φG] Δ) (hρπ : ∀ w, (ρπ w).right = p w)
    (hρπ_red : ctx.IsReductiveGFull ρπ.range) :
    ctx.IsReductiveH (transferParam p φG φH d ρπ hρπ).range := by
  have hfi : (Wprime c p φG φH d w₁ m).FiniteIndex :=
    Wprime_finiteIndex c p φG φH d w₁ hw₁ m hm hfin
  let B := (pairParam c p φG φH d w₁ m hpm ρπ hρπ).range
  have hG : ctx.IsReductiveG
      (B.map (MonoidHom.fst G (Subgroup.zpowers (a1 c p φG φH d w₁ m)))) :=
    ctx.reductiveG_of_finiteIndex ρπ hρπ hρπ_red hfi
  have hU_bot : ctx.unipRad B = ⊥ :=
    unipotent_kernel_eq_bot ctx.IsUnipProd ctx.a1_diagonalizable (ctx.unipRad B)
      (ctx.unipRad_isUnip B) (ctx.unipRad_fst_trivial B hG)
  have hB_red : ctx.IsReductiveProd B := ctx.reductive_of_unipRad_bot B hU_bot
  have hImg_red : ctx.IsReductiveH
      (B.map (SemidirectProduct.inl.comp (prodMulHom c p φG φH d w₁ m hpm))) :=
    ctx.reductiveH_of_prodMulHom B hB_red
  have hmap_eq :
      (Wprime c p φG φH d w₁ m).map (transferParam p φG φH d ρπ hρπ) =
        B.map (SemidirectProduct.inl.comp (prodMulHom c p φG φH d w₁ m hpm)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨pairParam c p φG φH d w₁ m hpm ρπ hρπ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
      exact (transferParam_restrict_Wprime_eq c p φG φH d w₁ m hpm ρπ hρπ ⟨x, hx⟩).symm
    · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, transferParam_restrict_Wprime_eq c p φG φH d w₁ m hpm ρπ hρπ ⟨x, hx⟩⟩
  rw [← hmap_eq] at hImg_red
  exact ctx.reductiveH_of_finiteIndex (transferParam p φG φH d ρπ hρπ) hfi hImg_red

end UnipotentKernelAndAssembly

section NontrivialInstance

/-- Concrete degree-1 element `1 ∈ weilSubgroup (id : Multiplicative ProfiniteInt →* _)`
and nontrivial degree-2 cocycle with `a₁ = (ofAdd 2, 1) ≠ 1`. -/
def sampleW1 : weilSubgroup (MonoidHom.id (Multiplicative ProfiniteInt)) :=
  ⟨Multiplicative.ofAdd (1 : ProfiniteInt), ⟨1, by simp⟩⟩

theorem sampleW1_deg :
    degInt (MonoidHom.id (Multiplicative ProfiniteInt)) sampleW1 = 1 := by
  apply degInt_unique
  simp [sampleW1]

/-- Parity character `p : W →* ℤˣ` sending `w ↦ (-1) ^ degInt w`, so `p(w₁^2) = 1`. -/
noncomputable def sampleParity :
    weilSubgroup (MonoidHom.id (Multiplicative ProfiniteInt)) →* ℤˣ where
  toFun w := (-1 : ℤˣ) ^ degInt (MonoidHom.id (Multiplicative ProfiniteInt)) w
  map_one' := by simp [degInt_one]
  map_mul' u v := by rw [degInt_mul, zpow_add]

theorem sampleParity_sq : sampleParity (sampleW1 ^ 2) = 1 := by
  rw [map_pow]
  change ((-1 : ℤˣ) ^ degInt (MonoidHom.id (Multiplicative ProfiniteInt)) sampleW1) ^ 2 = 1
  rw [sampleW1_deg]
  decide

/-- Concrete `WeilCocycleData` on `G = Multiplicative ℤ`, `H = Multiplicative ℤ` with
`f = id` and nontrivial cocycle `a(w) = ofAdd (degInt w)` (so `a₁ = ofAdd 2 ≠ 1`). -/
noncomputable def sampleCocycle :
    WeilCocycleData
      ((1 : ℤˣ →* MulAut (Multiplicative ℤ)).comp sampleParity)
      ((1 : ℤˣ →* MulAut (Multiplicative ℤ)).comp sampleParity) where
  f := MonoidHom.id (Multiplicative ℤ)
  a w := Multiplicative.ofAdd (degInt (MonoidHom.id (Multiplicative ProfiniteInt)) w)
  cocycle w u := by
    change Multiplicative.ofAdd (degInt _ (w * u)) =
      Multiplicative.ofAdd (degInt _ w) * Multiplicative.ofAdd (degInt _ u)
    rw [degInt_mul, ofAdd_add]
  intertwine w g := by
    change g = Multiplicative.ofAdd (degInt _ w) * g * (Multiplicative.ofAdd (degInt _ w))⁻¹
    rw [mul_comm (Multiplicative.ofAdd (degInt _ w)) g, mul_assoc, mul_inv_cancel, mul_one]

theorem sample_a1_ne_one :
    a1 (MonoidHom.id (Multiplicative ProfiniteInt)) sampleParity
      (1 : ℤˣ →* MulAut (Multiplicative ℤ)) (1 : ℤˣ →* MulAut (Multiplicative ℤ))
      sampleCocycle sampleW1 2 ≠ 1 := by
  change Multiplicative.ofAdd (degInt (MonoidHom.id (Multiplicative ProfiniteInt)) (sampleW1 ^ 2)) ≠ 1
  rw [sq, degInt_mul, sampleW1_deg]
  intro h
  have h2 : (1 + 1 : ℤ) = 0 := Multiplicative.ofAdd.injective h
  omega

theorem sample_Wprime_finiteIndex :
    (Wprime (MonoidHom.id (Multiplicative ProfiniteInt)) sampleParity
      (1 : ℤˣ →* MulAut (Multiplicative ℤ)) (1 : ℤˣ →* MulAut (Multiplicative ℤ))
      sampleCocycle sampleW1 2).FiniteIndex := by
  apply Wprime_finiteIndex _ _ _ _ _ sampleW1 sampleW1_deg 2 Nat.zero_lt_two
  have hbot : (geomSubgroup (MonoidHom.id (Multiplicative ProfiniteInt))).map
      (alphaHom (MonoidHom.id (Multiplicative ProfiniteInt)) sampleParity
        (1 : ℤˣ →* MulAut (Multiplicative ℤ)) (1 : ℤˣ →* MulAut (Multiplicative ℤ))
        sampleCocycle) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨w, hw, rfl⟩
    have hdeg : degInt (MonoidHom.id (Multiplicative ProfiniteInt)) w = 0 :=
      (mem_geomSubgroup_iff _ w).mp hw
    rw [Subgroup.mem_bot]
    refine SemidirectProduct.ext ?_ ?_
    · change Multiplicative.ofAdd (degInt _ w) = 1
      rw [hdeg]
      rfl
    · change (-1 : ℤˣ) ^ degInt _ w = 1
      rw [hdeg]
      rfl
  rw [hbot]
  infer_instance

end NontrivialInstance

end Liuxiv.ParameterTransferReductivity
