import Mathlib

namespace V4ICCDL
noncomputable section

open scoped BigOperators Classical

/-!
Pure lattice retraction and section construction for degree homomorphisms into
finite-rank free abelian groups.

Given a group homomorphism `degRaw : G ->* Multiplicative (Fin d0 -> Z)` and an
abelian subgroup `Z <= G` (such as `Subgroup.center G`), constructs `m <= d0`,
a lattice `Lambda = Multiplicative (Fin m -> Z)`, a homomorphism
`proj : Multiplicative (Fin d0 -> Z) ->* Lambda`, and a section
`z : Lambda ->* Z` such that:
1. `proj . degRaw . z` is injective on `Lambda`, and
2. every `a : Z` factors as `a = a0 * z t` with `degRaw a0 = 1`.
-/

/-- Additive-to-multiplicative lift of a `Z`-linear map between finite-rank lattices. -/
def mulHomOfLinear {d0 m : ℕ} (f : (Fin d0 → ℤ) →ₗ[ℤ] (Fin m → ℤ)) :
    Multiplicative (Fin d0 → ℤ) →* Multiplicative (Fin m → ℤ) where
  toFun x := Multiplicative.ofAdd (f (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by simp [map_add]

/-- Every `Q`-linear map `Q^d0 -> Q^m` clears denominators to a `Z`-linear map
scaling by a positive integer `N`. -/
lemma exists_int_clear_denom {d0 m : ℕ}
    (L : (Fin d0 → ℚ) →ₗ[ℚ] (Fin m → ℚ)) :
    ∃ (N : ℕ) (f : (Fin d0 → ℤ) →ₗ[ℤ] (Fin m → ℤ)),
      0 < N ∧ ∀ (x : Fin d0 → ℤ) (j : Fin m),
        (f x j : ℚ) = (N : ℚ) * L (fun i => (x i : ℚ)) j := by
  let S : Finset (Fin d0 × Fin m) := Finset.univ
  let N : ℕ := ∏ p ∈ S, (L (Pi.single p.1 (1 : ℚ)) p.2).den
  have hN_pos : 0 < N := Finset.prod_pos fun p _ => (L (Pi.single p.1 (1 : ℚ)) p.2).pos
  have hdvd : ∀ (i : Fin d0) (j : Fin m),
      (L (Pi.single i (1 : ℚ)) j).den ∣ N := fun i j =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
  have hint : ∀ (i : Fin d0) (j : Fin m),
      ∃ c : ℤ, (c : ℚ) = (N : ℚ) * L (Pi.single i (1 : ℚ)) j := by
    intro i j
    set q : ℚ := L (Pi.single i (1 : ℚ)) j
    obtain ⟨k, hk⟩ := hdvd i j
    refine ⟨q.num * (k : ℤ), ?_⟩
    have hN : (N : ℚ) = (q.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    have hmul : (q.den : ℚ) * q = (q.num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num q
    rw [hN]
    push_cast
    calc
      (q.num : ℚ) * (k : ℚ) = ((q.den : ℚ) * q) * (k : ℚ) := by rw [hmul]
      _ = (q.den : ℚ) * (k : ℚ) * q := by ring
  choose c hc using hint
  let f : (Fin d0 → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun x j => ∑ i : Fin d0, x i * c i j
      map_add' := fun x y => by
        ext j
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  refine ⟨N, f, hN_pos, fun x j => ?_⟩
  have hx : (fun i : Fin d0 => (x i : ℚ)) = ∑ i : Fin d0, (x i : ℚ) • Pi.single i (1 : ℚ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum, Finset.sum_apply, Finset.mul_sum]
  show ((∑ i : Fin d0, x i * c i j : ℤ) : ℚ) = _
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i j, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Given a `Z`-linearly independent family `v : Fin m -> (Fin d0 -> Z)`, there exists a
positive integer `N` and a `Z`-linear map `f : (Fin d0 -> Z) -> (Fin m -> Z)` with
`f (v k) = N • Pi.single k 1`. -/
lemma exists_int_retraction {d0 m : ℕ} (v : Fin m → (Fin d0 → ℤ))
    (hv : LinearIndependent ℤ v) :
    ∃ (N : ℕ) (f : (Fin d0 → ℤ) →ₗ[ℤ] (Fin m → ℤ)),
      0 < N ∧ ∀ k : Fin m, f (v k) = (N : ℤ) • Pi.single k (1 : ℤ) := by
  let vQ : Fin m → (Fin d0 → ℚ) := fun k i => (v k i : ℚ)
  have hvQ : LinearIndependent ℚ vQ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let D : ℕ := ∏ k : Fin m, (g k).den
    have hD_pos : 0 < D := Finset.prod_pos fun k _ => (g k).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hgi : ∀ k : Fin m, ∃ c : ℤ, (c : ℚ) = (D : ℚ) * g k := by
      intro k
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun a : Fin m => (g a).den) (Finset.mem_univ k)
      refine ⟨(g k).num * (r : ℤ), ?_⟩
      have hD_eq : (D : ℚ) = ((g k).den : ℚ) * (r : ℚ) := by exact_mod_cast hr
      have hmul : ((g k).den : ℚ) * g k = ((g k).num : ℚ) := by
        rw [mul_comm]
        exact Rat.mul_den_eq_num (g k)
      rw [hD_eq]
      push_cast
      calc
        ((g k).num : ℚ) * (r : ℚ) = (((g k).den : ℚ) * g k) * (r : ℚ) := by rw [hmul]
        _ = ((g k).den : ℚ) * (r : ℚ) * g k := by ring
    choose c hc using hgi
    have hcz : ∑ k : Fin m, c k • v k = 0 := by
      ext i
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have hmul : (D : ℚ) * (∑ k : Fin m, g k * vQ k i) = 0 := by rw [hi, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hcast : ((∑ k : Fin m, c k * v k i : ℤ) : ℚ) = 0 := by
        push_cast
        rw [← hmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hc k]
        simp only [vQ]
        ring
      exact Int.cast_eq_zero.mp hcast
    have hc0 := Fintype.linearIndependent_iff.mp hv c hcz
    intro k
    have h0 : (D : ℚ) * g k = 0 := by rw [← hc k, hc0 k, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hD_ne
  let S : Submodule ℚ (Fin d0 → ℚ) := Submodule.span ℚ (Set.range vQ)
  let bS : Module.Basis (Fin m) ℚ S := Module.Basis.span hvQ
  have hbS : ∀ k : Fin m, (bS k : Fin d0 → ℚ) = vQ k := fun k =>
    congrArg Subtype.val (Module.Basis.span_apply hvQ k)
  obtain ⟨L_sub, hL_sub⟩ := Submodule.exists_isCompl S
  let projS : (Fin d0 → ℚ) →ₗ[ℚ] S := S.projectionOnto L_sub hL_sub
  let L : (Fin d0 → ℚ) →ₗ[ℚ] (Fin m → ℚ) := bS.equivFun.toLinearMap.comp projS
  obtain ⟨N, f, hN_pos, hf⟩ := exists_int_clear_denom L
  refine ⟨N, f, hN_pos, fun k => ?_⟩
  ext j
  apply Int.cast_injective (α := ℚ)
  rw [hf (v k) j]
  have hvk_mem : vQ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  have hproj : projS (vQ k) = bS k := by
    apply Subtype.ext
    change (S.projectionOnto L_sub hL_sub (⟨vQ k, hvk_mem⟩ : S) : Fin d0 → ℚ) = (bS k : Fin d0 → ℚ)
    rw [Submodule.projectionOnto_apply_left hL_sub ⟨vQ k, hvk_mem⟩, hbS k]
  have hL_vk : L (vQ k) = Pi.single k (1 : ℚ) := by
    change bS.equivFun (projS (vQ k)) = _
    rw [hproj]
    ext j'
    simp [Pi.single_apply, eq_comm]
  change (N : ℚ) * L (vQ k) j = _
  rw [hL_vk]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp

/-- Factor an arbitrary homomorphism `degRaw : G ->* Multiplicative (Fin d0 -> Z)` through
a basis of `degRaw(Z)` lifted to a section `z : Lambda ->* Z` for any commutative
subgroup `Z <= G` (such as `Subgroup.center G`). -/
theorem extract_degree_section {G : Type*} [Group G] {d0 : ℕ}
    (Z : Subgroup G) (hZ_comm : ∀ x y : Z, x * y = y * x)
    (degRaw : G →* Multiplicative (Fin d0 → ℤ)) :
    ∃ (m : ℕ) (proj : Multiplicative (Fin d0 → ℤ) →* Multiplicative (Fin m → ℤ))
      (z : Multiplicative (Fin m → ℤ) →* Z),
      Function.Injective (fun t : Multiplicative (Fin m → ℤ) =>
        proj (degRaw (z t).val)) ∧
      ∀ a : Z, ∃ t : Multiplicative (Fin m → ℤ),
        degRaw (a * (z t)⁻¹).val = 1 := by
  let _ : CommGroup Z := { (inferInstance : Group Z) with mul_comm := hZ_comm }
  let M : Submodule ℤ (Fin d0 → ℤ) :=
    ⟨⟨⟨Set.range (fun a : Z => Multiplicative.toAdd (degRaw a.val)), by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a * b, ?_⟩
        dsimp only
        rw [Subgroup.coe_mul, map_mul, toAdd_mul]⟩, by
        refine ⟨1, ?_⟩
        dsimp only
        rw [OneMemClass.coe_one, map_one, toAdd_one]⟩, by
        rintro c _ ⟨a, rfl⟩
        refine ⟨a ^ c, ?_⟩
        dsimp only
        rw [Subgroup.coe_zpow, map_zpow, toAdd_zpow]⟩
  have : Module.Free ℤ M := Module.Free.of_equiv (LinearEquiv.refl ℤ M)
  have : Module.Finite ℤ M := inferInstance
  let ι_idx := Module.Free.ChooseBasisIndex ℤ M
  let bM : Module.Basis ι_idx ℤ M := Module.Free.chooseBasis ℤ M
  have : Fintype ι_idx := Module.Free.ChooseBasisIndex.fintype ℤ M
  let m : ℕ := Fintype.card ι_idx
  let eIdx : Fin m ≃ ι_idx := (Fintype.equivFin ι_idx).symm
  let bFin : Module.Basis (Fin m) ℤ M := bM.reindex eIdx.symm
  let v : Fin m → (Fin d0 → ℤ) := fun k => (bFin k).val
  have hv_ind : LinearIndependent ℤ v :=
    bFin.linearIndependent.map' M.subtype M.ker_subtype
  obtain ⟨N, f, hN_pos, hf⟩ := exists_int_retraction v hv_ind
  let proj : Multiplicative (Fin d0 → ℤ) →* Multiplicative (Fin m → ℤ) := mulHomOfLinear f
  have hlift : ∀ k : Fin m, ∃ zk : Z, Multiplicative.toAdd (degRaw zk.val) = v k :=
    fun k => (bFin k).property
  choose zk hzk using hlift
  let z : Multiplicative (Fin m → ℤ) →* Z :=
    { toFun := fun t => ∏ k : Fin m, zk k ^ (Multiplicative.toAdd t k)
      map_one' := by simp
      map_mul' := fun s t => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add]
        rw [Finset.prod_mul_distrib] }
  have hdeg_z : ∀ t : Multiplicative (Fin m → ℤ),
      Multiplicative.toAdd (degRaw (z t).val) = ∑ k : Fin m, (Multiplicative.toAdd t k) • v k := by
    intro t
    have hval : degRaw (z t).val = ∏ k : Fin m, degRaw ((zk k) ^ (Multiplicative.toAdd t k)).val := by
      let φ : Z →* Multiplicative (Fin d0 → ℤ) := degRaw.comp Z.subtype
      change φ (∏ k : Fin m, zk k ^ (Multiplicative.toAdd t k)) = _
      exact map_prod φ (fun k : Fin m => zk k ^ (Multiplicative.toAdd t k)) Finset.univ
    rw [hval, toAdd_prod]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Subgroup.coe_zpow, map_zpow, toAdd_zpow, hzk k]
  refine ⟨m, proj, z, ?_, ?_⟩
  · intro s t hst
    have hst' := congrArg Multiplicative.toAdd hst
    simp only [proj, mulHomOfLinear, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hst'
    rw [hdeg_z s, hdeg_z t, map_sum, map_sum] at hst'
    apply Multiplicative.toAdd.injective
    ext k
    have hk := congrFun hst' k
    simp only [Finset.sum_apply, map_zsmul, hf, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at hk
    have hN_ne : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    exact mul_right_cancel₀ hN_ne hk
  · intro a
    let ma : M := ⟨Multiplicative.toAdd (degRaw a.val), ⟨a, rfl⟩⟩
    let coords : Fin m → ℤ := bFin.repr ma
    let t : Multiplicative (Fin m → ℤ) := Multiplicative.ofAdd coords
    refine ⟨t, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_one]
    rw [hdeg_z t, toAdd_ofAdd]
    have hrep : ∑ k : Fin m, coords k • v k = Multiplicative.toAdd (degRaw a.val) := by
      have h1 := bFin.sum_repr ma
      have h2 := congrArg Subtype.val h1
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coords, v, ma] using h2
    rw [hrep, add_neg_cancel]

end
end V4ICCDL
