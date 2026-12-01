import Lib.ClassField.Local.ArchimedeanFundamentalClass
import Lib.ClassField.Local.LocalFundamentalClass
import Lib.ClassField.Global.NormTheorems

/-!
# Galois cohomology of full ideles and the global sum-of-invariants map

For a finite Galois extension `L / K` of number fields, this file equips Mathlib's genuine full
idele group `NumberField.IdeleGroup (𝓞 L) L = (InfiniteAdeleRing L × 𝔸f L)ˣ` and idele class
group `NumberField.IdeleClassGroup (𝓞 L) L` with their canonical `Gal(L / K)`-actions, matching
`New.OddPart.RitterWeiss` (`RitterWeissIdeles.lean`, `RitterWeissLocalIdeles.lean`,
`RitterWeissLocalGlobal.lean`), and proves:

* `New.globalUnitsModule K L`, `New.fullIdeleModule K L`, `New.ideleClassModule K L`:
  the discrete `Gal(L / K)`-modules `Additive Lˣ`, `Additive (IdeleGroup (𝓞 L) L)`, and
  `Additive (IdeleClassGroup (𝓞 L) L)`, sitting in the exact sequence
  `0 → Lˣ → J_L → C_L → 0`.
* `New.finPlaceToIdele`, `New.finPlaceToClass`, `New.infPlaceToIdele`, `New.infPlaceToClass`:
  `G_w`-equivariant embeddings from `(LocField w)ˣ` and `w.Completionˣ` into `J_L` and `C_L`.
* `New.isTrivialH1_fullIdeleModule K L`: Shapiro vanishing `H¹(Gal(L / K), J_L) = 0`.
* `New.fullIdeleH2ProjFin`, `New.fullIdeleH2ProjInf`: local projections
  `H²(Gal(L / K), J_L) →+ H²(G_w, L_wˣ)` at all finite and infinite places `w` of `L`,
  jointly injective (`New.fullIdeleH2_eq_zero_iff`) and finitely supported
  (`New.finite_support_fullIdeleH2ProjFin`).
* `New.fullIdeleSumInv K L : (fullIdeleModule K L).H2 →+ QZ`: the global sum-of-local-invariants
  homomorphism, satisfying single-place evaluation at decomposition fields, tower restriction
  compatibility (`fullIdeleSumInv_res_tower`), and inflation compatibility
  (`fullIdeleSumInv_inf_tower`).
-/

noncomputable section

namespace New

open NumberField NumberField.InfinitePlace IsDedekindDomain Function Subgroup Cohomology
  DiscreteModule QZChar
open scoped NumberField.AdeleRing Pointwise

/-! ### Coinduced `G`-modules `Coind_H^G(V)` and Shapiro's lemma in degrees 1 and 2 -/

section CoindShapiro

variable {G V : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup V] (H : Subgroup G) (ρH : Representation ℤ H V)

/-- The coinduced `G`-module `Coind_H^G(V) = {φ : G → V | ∀ g h, φ (g * h) = ρH h⁻¹ (φ g)}`. -/
private def CoindSub : Submodule ℤ (G → V) where
  carrier := {φ : G → V | ∀ (g : G) (h : H), φ (g * h.1) = ρH h⁻¹ (φ g)}
  add_mem' {φ₁ φ₂} h₁ h₂ g h := by simp [h₁ g h, h₂ g h, map_add]
  zero_mem' g h := by simp
  smul_mem' r {φ} hφ g h := by simp [hφ g h]

/-- Left translation action of `G` on `CoindSub H ρH`: `(g • φ) x = φ (g⁻¹ * x)`. -/
private def coindAct (g : G) : CoindSub H ρH →ₗ[ℤ] CoindSub H ρH where
  toFun φ := ⟨fun x ↦ φ.1 (g⁻¹ * x), fun x h ↦ by
    change φ.1 (g⁻¹ * (x * h.1)) = ρH h⁻¹ (φ.1 (g⁻¹ * x))
    rw [← mul_assoc]
    exact φ.2 (g⁻¹ * x) h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype G] [TopologicalSpace G] [DiscreteTopology G] in
private lemma coindAct_one (φ : CoindSub H ρH) : coindAct H ρH 1 φ = φ := by
  apply Subtype.ext; funext x; simp [coindAct]

omit [Fintype G] [TopologicalSpace G] [DiscreteTopology G] in
private lemma coindAct_mul (g₁ g₂ : G) (φ : CoindSub H ρH) :
    coindAct H ρH (g₁ * g₂) φ = coindAct H ρH g₁ (coindAct H ρH g₂ φ) := by
  apply Subtype.ext; funext x; simp [coindAct, mul_assoc]

omit [Fintype G] [TopologicalSpace G] [DiscreteTopology G] in
/-- **Shapiro's lemma in degree 1 for `Coind_H^G(V)`:** if `F : G → Coind_H^G(V)` is a 1-cocycle
whose evaluation `h ↦ F h 1` is a coboundary `ρH h m₀ - m₀`, then `F` is a coboundary in
`Coind_H^G(V)`. -/
private lemma coind_H1_coboundary (F : G → CoindSub H ρH)
    (hF : ∀ g₁ g₂, F (g₁ * g₂) = F g₁ + coindAct H ρH g₁ (F g₂))
    (m₀ : V) (hm₀ : ∀ h : H, (F h.1).1 1 = ρH h m₀ - m₀) :
    ∃ m : CoindSub H ρH, ∀ g : G, F g = coindAct H ρH g m - m := by
  have hm_mem : (fun x : G ↦ m₀ + (F x⁻¹).1 1) ∈ CoindSub H ρH := fun x h ↦ by
    have h1 := congrArg (fun φ : CoindSub H ρH ↦ φ.1 1) (hF h.1⁻¹ x⁻¹)
    rw [Submodule.coe_add, Pi.add_apply] at h1
    have h2 : (coindAct H ρH h.1⁻¹ (F x⁻¹)).1 1 = (F x⁻¹).1 (1 * h.1) := by
      change (F x⁻¹).1 (h.1⁻¹⁻¹ * 1) = (F x⁻¹).1 (1 * h.1)
      simp
    rw [h2, (F x⁻¹).2 1 h] at h1
    have h3 : (F (x * h.1)⁻¹).1 1 = (F (h.1⁻¹ * x⁻¹)).1 1 := by rw [mul_inv_rev]
    change m₀ + (F (x * h.1)⁻¹).1 1 = ρH h⁻¹ (m₀ + (F x⁻¹).1 1)
    rw [h3, h1, show (h.1⁻¹ : G) = (h⁻¹ : H).1 from rfl, hm₀ h⁻¹, map_add]
    abel
  let m : CoindSub H ρH := ⟨fun x ↦ m₀ + (F x⁻¹).1 1, hm_mem⟩
  refine ⟨m, fun g ↦ Subtype.ext <| funext fun x ↦ ?_⟩
  have h1 := congrArg (fun φ : CoindSub H ρH ↦ φ.1 1) (hF x⁻¹ g)
  rw [Submodule.coe_add, Pi.add_apply] at h1
  have h2 : (coindAct H ρH x⁻¹ (F g)).1 1 = (F g).1 x := by
    change (F g).1 (x⁻¹⁻¹ * 1) = (F g).1 x
    simp
  rw [h2] at h1
  change (F g).1 x = (m₀ + (F (g⁻¹ * x)⁻¹).1 1) - (m₀ + (F x⁻¹).1 1)
  rw [mul_inv_rev, inv_inv, h1]
  abel

omit [Fintype G] [TopologicalSpace G] [DiscreteTopology G] in
/-- **Shapiro's lemma in degree 2 for `Coind_H^G(V)`:** if `F : G × G → Coind_H^G(V)` is a
2-cocycle whose restriction-evaluation `(h₁, h₂) ↦ F (h₁, h₂) 1` is a coboundary `d c₀` on `H`,
then `F` is a coboundary in `Coind_H^G(V)`. -/
private lemma coind_H2_coboundary (F : G × G → CoindSub H ρH)
    (hF : ∀ g₁ g₂ g₃, F (g₁ * g₂, g₃) =
      F (g₁, g₂ * g₃) - F (g₁, g₂) + coindAct H ρH g₁ (F (g₂, g₃)))
    (c₀ : H → V)
    (hc₀ : ∀ h₁ h₂ : H, (F (h₁.1, h₂.1)).1 1 = ρH h₁ (c₀ h₂) - c₀ (h₁ * h₂) + c₀ h₁) :
    ∃ c : G → CoindSub H ρH, ∀ g₁ g₂, F (g₁, g₂) =
      coindAct H ρH g₁ (c g₂) - c (g₁ * g₂) + c g₁ := by
  let s : G ⧸ H → G := Quotient.out
  have hs_mk (q : G ⧸ H) : (s q : G ⧸ H) = q := Quotient.out_eq q
  have hmem_s (x : G) : (s (x : G ⧸ H))⁻¹ * x ∈ H := QuotientGroup.eq.1 (hs_mk (x : G ⧸ H))
  let hOf (x : G) : H := ⟨(s (x : G ⧸ H))⁻¹ * x, hmem_s x⟩
  have hOf_mul (x : G) (h : H) : hOf (x * h.1) = hOf x * h := by
    apply Subtype.ext
    have hq : ((x * h.1 : G) : G ⧸ H) = (x : G ⧸ H) := by
      rw [QuotientGroup.eq]; simp [H.inv_mem h.2]
    change (s ((x * h.1 : G) : G ⧸ H))⁻¹ * (x * h.1) = ((s (x : G ⧸ H))⁻¹ * x) * h.1
    rw [hq, mul_assoc]
  have hsh (x : G) : s (x : G ⧸ H) * (hOf x).1 = x := by
    simp [hOf]
  have hmem_coc (g x : G) : (s (x : G ⧸ H))⁻¹ * g * s ((g⁻¹ * x : G) : G ⧸ H) ∈ H := by
    have h1 : (s ((g⁻¹ * x : G) : G ⧸ H))⁻¹ * (g⁻¹ * x) ∈ H := hmem_s (g⁻¹ * x)
    have h2 : (s (x : G ⧸ H))⁻¹ * x ∈ H := hmem_s x
    have h3 : ((s (x : G ⧸ H))⁻¹ * x) * ((s ((g⁻¹ * x : G) : G ⧸ H))⁻¹ * (g⁻¹ * x))⁻¹ ∈ H :=
      H.mul_mem h2 (H.inv_mem h1)
    have heq : ((s (x : G ⧸ H))⁻¹ * x) * ((s ((g⁻¹ * x : G) : G ⧸ H))⁻¹ * (g⁻¹ * x))⁻¹ =
        (s (x : G ⧸ H))⁻¹ * g * s ((g⁻¹ * x : G) : G ⧸ H) := by group
    rwa [heq] at h3
  let coc (g x : G) : H := ⟨(s (x : G ⧸ H))⁻¹ * g * s ((g⁻¹ * x : G) : G ⧸ H), hmem_coc g x⟩
  have hcoc_eq (g x : G) : s (x : G ⧸ H) * (coc g x).1 = g * s ((g⁻¹ * x : G) : G ⧸ H) := by
    simp [coc, mul_assoc]
  have hcoc_mul_H (g x : G) (h : H) : coc g (x * h.1) = coc g x := by
    apply Subtype.ext
    have hq1 : ((x * h.1 : G) : G ⧸ H) = (x : G ⧸ H) := by
      rw [QuotientGroup.eq]; simp [H.inv_mem h.2]
    have hq2 : ((g⁻¹ * (x * h.1) : G) : G ⧸ H) = ((g⁻¹ * x : G) : G ⧸ H) := by
      rw [QuotientGroup.eq]
      have heq : (g⁻¹ * (x * h.1))⁻¹ * (g⁻¹ * x) = h.1⁻¹ := by group
      rw [heq]; exact H.inv_mem h.2
    simp [coc, hq1, hq2]
  have hcoc_mul_G (g₁ g₂ x : G) : coc (g₁ * g₂) x = coc g₁ x * coc g₂ (g₁⁻¹ * x) := by
    apply Subtype.ext
    have hq : ((g₁ * g₂)⁻¹ * x : G) = g₂⁻¹ * (g₁⁻¹ * x) := by group
    simp only [coc, Subgroup.coe_mul, hq]
    group
  let cVal (g x : G) : V :=
    ρH (hOf x)⁻¹
      (c₀ (coc g x) - (F (s (x : G ⧸ H), (coc g x).1)).1 (s (x : G ⧸ H)) +
        (F (g, s ((g⁻¹ * x : G) : G ⧸ H))).1 (s (x : G ⧸ H)))
  have hc_mem (g : G) : cVal g ∈ CoindSub H ρH := fun x h ↦ by
    have hq1 : ((x * h.1 : G) : G ⧸ H) = (x : G ⧸ H) := by
      rw [QuotientGroup.eq]; simp [H.inv_mem h.2]
    have hq2 : ((g⁻¹ * (x * h.1) : G) : G ⧸ H) = ((g⁻¹ * x : G) : G ⧸ H) := by
      rw [QuotientGroup.eq]
      have heq : (g⁻¹ * (x * h.1))⁻¹ * (g⁻¹ * x) = h.1⁻¹ := by group
      rw [heq]; exact H.inv_mem h.2
    dsimp only [cVal]
    rw [hOf_mul, mul_inv_rev, map_mul, hcoc_mul_H, hq1, hq2]
    rfl
  let c : G → CoindSub H ρH := fun g ↦ ⟨cVal g, hc_mem g⟩
  refine ⟨c, fun g₁ g₂ ↦ Subtype.ext <| funext fun x ↦ ?_⟩
  have hboth (φ₁ φ₂ : CoindSub H ρH)
      (h : φ₁.1 (s (x : G ⧸ H)) = φ₂.1 (s (x : G ⧸ H))) : φ₁.1 x = φ₂.1 x := by
    rw [← hsh x, φ₁.2 _ (hOf x), φ₂.2 _ (hOf x), h]
  refine hboth (F (g₁, g₂)) (coindAct H ρH g₁ (c g₂) - c (g₁ * g₂) + c g₁) ?_
  set q := (x : G ⧸ H)
  set s0 := s q
  have hs0_q : (s0 : G ⧸ H) = q := hs_mk q
  have hhOf_s0 : hOf s0 = 1 := by
    apply Subtype.ext; simp [hOf, hs0_q, s0]
  set q1 := ((g₁⁻¹ * s0 : G) : G ⧸ H)
  set s1 := s q1
  have hs1_q : (s1 : G ⧸ H) = q1 := hs_mk q1
  set q2 := (((g₁ * g₂)⁻¹ * s0 : G) : G ⧸ H)
  set s2 := s q2
  have hq2_eq : q2 = ((g₂⁻¹ * s1 : G) : G ⧸ H) := by
    change (((g₁ * g₂)⁻¹ * s0 : G) : G ⧸ H) = ((g₂⁻¹ * s1 : G) : G ⧸ H)
    rw [QuotientGroup.eq]
    have h1 : s1⁻¹ * (g₁⁻¹ * s0) ∈ H := QuotientGroup.eq.1 hs1_q
    have heq : ((g₁ * g₂)⁻¹ * s0)⁻¹ * (g₂⁻¹ * s1) = (s1⁻¹ * (g₁⁻¹ * s0))⁻¹ := by group
    rw [heq]
    exact H.inv_mem h1
  have hs2_eq : s2 = s ((g₂⁻¹ * s1 : G) : G ⧸ H) := by rw [← hq2_eq]
  set k1 : H := coc g₁ s0
  set k2 : H := coc g₂ s1
  have hk1_eq : s0 * k1.1 = g₁ * s1 := by
    simpa [s0, hs0_q, s1, q1] using hcoc_eq g₁ s0
  have hk2_eq : s1 * k2.1 = g₂ * s2 := by
    simpa [s1, hs1_q, hs2_eq] using hcoc_eq g₂ s1
  have hk12_eq : coc (g₁ * g₂) s0 = k1 * k2 := by
    have h1 := hcoc_mul_G g₁ g₂ s0
    have h2 : coc g₂ (g₁⁻¹ * s0) = k2 := by
      have hq' : ((g₁⁻¹ * s0 : G) : G ⧸ H) = (s1 : G ⧸ H) := hs1_q.symm
      have hmem' : s1⁻¹ * (g₁⁻¹ * s0) ∈ H := QuotientGroup.eq.1 hq'.symm
      have heq' : g₁⁻¹ * s0 = s1 * (⟨s1⁻¹ * (g₁⁻¹ * s0), hmem'⟩ : H).1 := by simp
      rw [heq', hcoc_mul_H]
    rw [h1, h2]
  have hOf_g1 : hOf (g₁⁻¹ * s0) = k1⁻¹ := by
    apply Subtype.ext
    change s1⁻¹ * (g₁⁻¹ * s0) = k1.1⁻¹
    have : g₁ * s1 = s0 * k1.1 := hk1_eq.symm
    calc s1⁻¹ * (g₁⁻¹ * s0) = (g₁ * s1)⁻¹ * s0 := by group
      _ = (s0 * k1.1)⁻¹ * s0 := by rw [this]
      _ = k1.1⁻¹ := by group
  have hc_g2 : (coindAct H ρH g₁ (c g₂)).1 s0 =
      ρH k1 (c₀ k2 - (F (s1, k2.1)).1 s1 + (F (g₂, s2)).1 s1) := by
    change cVal g₂ (g₁⁻¹ * s0) = _
    dsimp only [cVal]
    have hcoc_g2 : coc g₂ (g₁⁻¹ * s0) = k2 := by
      have hq' : ((g₁⁻¹ * s0 : G) : G ⧸ H) = (s1 : G ⧸ H) := hs1_q.symm
      have hmem' : s1⁻¹ * (g₁⁻¹ * s0) ∈ H := QuotientGroup.eq.1 hq'.symm
      have heq' : g₁⁻¹ * s0 = s1 * (⟨s1⁻¹ * (g₁⁻¹ * s0), hmem'⟩ : H).1 := by simp
      rw [heq', hcoc_mul_H]
    have hs_g2 : s ((g₂⁻¹ * (g₁⁻¹ * s0) : G) : G ⧸ H) = s2 := by
      have : g₂⁻¹ * (g₁⁻¹ * s0) = (g₁ * g₂)⁻¹ * s0 := by group
      rw [this]
    rw [hOf_g1, inv_inv, hcoc_g2, hs_g2]
  have hc_g12 : (c (g₁ * g₂)).1 s0 =
      c₀ (k1 * k2) - (F (s0, (k1 * k2).1)).1 s0 + (F (g₁ * g₂, s2)).1 s0 := by
    change cVal (g₁ * g₂) s0 = _
    dsimp only [cVal]
    rw [hhOf_s0, inv_one, map_one, one_apply_eq_self, hk12_eq, hs0_q]
  have hc_g1 : (c g₁).1 s0 =
      c₀ k1 - (F (s0, k1.1)).1 s0 + (F (g₁, s1)).1 s0 := by
    change cVal g₁ s0 = _
    dsimp only [cVal]
    rw [hhOf_s0, inv_one, map_one, one_apply_eq_self, hs0_q]
  have hA : (F (s0 * k1.1, k2.1)).1 s0 =
      (F (s0, (k1 * k2).1)).1 s0 - (F (s0, k1.1)).1 s0 + (F (k1.1, k2.1)).1 1 := by
    have h1 := congrArg (fun φ : CoindSub H ρH ↦ φ.1 s0) (hF s0 k1.1 k2.1)
    have h2 : (coindAct H ρH s0 (F (k1.1, k2.1))).1 s0 = (F (k1.1, k2.1)).1 1 := by
      change (F (k1.1, k2.1)).1 (s0⁻¹ * s0) = (F (k1.1, k2.1)).1 1
      rw [inv_mul_cancel]
    simpa [h2] using h1
  have hB : (F (g₁ * s1, k2.1)).1 s0 =
      (F (g₁, s1 * k2.1)).1 s0 - (F (g₁, s1)).1 s0 + ρH k1 ((F (s1, k2.1)).1 s1) := by
    have h1 := congrArg (fun φ : CoindSub H ρH ↦ φ.1 s0) (hF g₁ s1 k2.1)
    have h2 : (coindAct H ρH g₁ (F (s1, k2.1))).1 s0 = ρH k1 ((F (s1, k2.1)).1 s1) := by
      change (F (s1, k2.1)).1 (g₁⁻¹ * s0) = _
      have heq : g₁⁻¹ * s0 = s1 * k1⁻¹.1 := by
        calc g₁⁻¹ * s0 = (g₁⁻¹ * (s0 * k1.1)) * k1.1⁻¹ := by group
          _ = (g₁⁻¹ * (g₁ * s1)) * k1.1⁻¹ := by rw [hk1_eq]
          _ = s1 * k1.1⁻¹ := by group
      rw [heq, (F (s1, k2.1)).2 s1 k1⁻¹, inv_inv]
    simpa [h2] using h1
  have hC : (F (g₁ * g₂, s2)).1 s0 =
      (F (g₁, g₂ * s2)).1 s0 - (F (g₁, g₂)).1 s0 + ρH k1 ((F (g₂, s2)).1 s1) := by
    have h1 := congrArg (fun φ : CoindSub H ρH ↦ φ.1 s0) (hF g₁ g₂ s2)
    have h2 : (coindAct H ρH g₁ (F (g₂, s2))).1 s0 = ρH k1 ((F (g₂, s2)).1 s1) := by
      change (F (g₂, s2)).1 (g₁⁻¹ * s0) = _
      have heq : g₁⁻¹ * s0 = s1 * k1⁻¹.1 := by
        calc g₁⁻¹ * s0 = (g₁⁻¹ * (s0 * k1.1)) * k1.1⁻¹ := by group
          _ = (g₁⁻¹ * (g₁ * s1)) * k1.1⁻¹ := by rw [hk1_eq]
          _ = s1 * k1.1⁻¹ := by group
      rw [heq, (F (g₂, s2)).2 s1 k1⁻¹, inv_inv]
    simpa [h2] using h1
  rw [hk1_eq] at hA
  rw [hk2_eq] at hB
  have hD := hc₀ k1 k2
  change (F (g₁, g₂)).1 s0 =
    (coindAct H ρH g₁ (c g₂)).1 s0 - (c (g₁ * g₂)).1 s0 + (c g₁).1 s0
  rw [hc_g2, hc_g12, hc_g1, map_add, map_sub]
  have hsum : (F (s0, (k1 * k2).1)).1 s0 - (F (s0, k1.1)).1 s0 + (F (k1.1, k2.1)).1 1 =
      (F (g₁, g₂ * s2)).1 s0 - (F (g₁, s1)).1 s0 + ρH k1 ((F (s1, k2.1)).1 s1) :=
    hA.symm.trans hB
  have hgoal : (F (g₁, g₂)).1 s0 =
      (F (g₁, g₂ * s2)).1 s0 + ρH k1 ((F (g₂, s2)).1 s1) - (F (g₁ * g₂, s2)).1 s0 := by
    rw [hC]; abel
  have h2 : (F (g₁, g₂ * s2)).1 s0 =
      (F (s0, (k1 * k2).1)).1 s0 - (F (s0, k1.1)).1 s0 + (F (k1.1, k2.1)).1 1 +
        (F (g₁, s1)).1 s0 - ρH k1 ((F (s1, k2.1)).1 s1) := by
    rw [hsum]; abel
  rw [hgoal, h2, hD]
  abel

end CoindShapiro

/-! ### Galois actions on `InfiniteAdeleRing L`, `IdeleGroup (𝓞 L) L`, and `IdeleClassGroup (𝓞 L) L` -/

section FullIdeleModules

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- Continuous ring automorphism of `InfiniteAdeleRing L` induced by `σ : Gal(L / K)`:
at each infinite place `w`, it applies `infTransferHom K σ w` to the `(w.comap σ)`-component. -/
def infAdeleAut (σ : Gal(L/K)) : InfiniteAdeleRing L →+* InfiniteAdeleRing L where
  toFun a w := infTransferHom K σ w (a (w.comap σ.toRingHom))
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

private lemma finPlace_comap_id' {M : Type} [Field M] (w : FinPlace M) :
    FinPlace.comap (RingHom.id M) w = w := by
  ext1; change w.asIdeal.comap (RingHom.id (𝓞 M)) = w.asIdeal; exact Ideal.comap_id _

private lemma finPlace_comap_comp' {M₁ M₂ M₃ : Type} [Field M₁] [Field M₂] [Field M₃]
    (f : M₂ →+* M₃) (g : M₁ →+* M₂) (w : FinPlace M₃) :
    FinPlace.comap (f.comp g) w = FinPlace.comap g (FinPlace.comap f w) := by
  ext1
  change w.asIdeal.comap (RingOfIntegers.mapRingHom (f.comp g)) =
    (w.asIdeal.comap (RingOfIntegers.mapRingHom f)).comap (RingOfIntegers.mapRingHom g)
  have hcomp : RingOfIntegers.mapRingHom (f.comp g) =
      (RingOfIntegers.mapRingHom f).comp (RingOfIntegers.mapRingHom g) := by
    ext x; rfl
  rw [hcomp, Ideal.comap_comap]

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infAdeleAut_one : infAdeleAut K (L := L) 1 = RingHom.id _ := by
  refine RingHom.ext fun a ↦ funext fun w ↦ ?_
  change infTransferHom K (1 : Gal(L/K)) w (a (w.comap (RingHom.id L))) = a w
  have h1 : infTransferHom K (1 : Gal(L/K)) w ((InfinitePlace.comap_id w).symm ▸ a w) =
      infCompletionHom K (1 : infDecompGal K w) (a w) :=
    infTransferHom_eq_infCompletionHom K (1 : infDecompGal K w) (a w)
  have harg : a (w.comap (RingHom.id L)) = (InfinitePlace.comap_id w).symm ▸ a w := by
    have haux : ∀ (u : InfinitePlace L) (h : u = w), a u = h.symm ▸ a w := by rintro _ rfl; rfl
    exact haux _ (InfinitePlace.comap_id w)
  rw [harg, h1, infCompletionHom_one]
  rfl

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infAdeleAut_mul (σ τ : Gal(L/K)) :
    infAdeleAut K (σ * τ) = (infAdeleAut K σ).comp (infAdeleAut K τ) := by
  refine RingHom.ext fun a ↦ funext fun w ↦ ?_
  change infTransferHom K (σ * τ) w (a (w.comap (σ.toRingHom.comp τ.toRingHom))) =
    infTransferHom K σ w (infTransferHom K τ (w.comap σ.toRingHom)
      (a ((w.comap σ.toRingHom).comap τ.toRingHom)))
  have hcomp : w.comap (σ.toRingHom.comp τ.toRingHom) = (w.comap σ.toRingHom).comap τ.toRingHom :=
    InfinitePlace.comap_comp ..
  have heq : ∀ (u : InfinitePlace L) (hu : u = (w.comap σ.toRingHom).comap τ.toRingHom)
      (f : u.Completion →+* w.Completion) (hf : Continuous f)
      (hcoe : ∀ y : WithAbs u.1, f y = ((WithAbs.map u.1 w.1 (σ * τ).toRingHom y : WithAbs w.1) : w.Completion))
      (z : ((w.comap σ.toRingHom).comap τ.toRingHom).Completion),
      f (hu.symm ▸ z) = infTransferHom K σ w (infTransferHom K τ (w.comap σ.toRingHom) z) := by
    rintro _ rfl f hf hcoe z
    have hfun : f = (infTransferHom K σ w).comp (infTransferHom K τ (w.comap σ.toRingHom)) := by
      apply DFunLike.ext'
      refine AbsoluteValue.Completion.ext hf
        ((continuous_infTransferHom K σ w).comp (continuous_infTransferHom K τ _)) fun y ↦ ?_
      rw [hcoe y, RingHom.comp_apply, infTransferHom_coe, infTransferHom_coe]
      congr 1
    exact RingHom.congr_fun hfun z
  have harg : a (w.comap (σ.toRingHom.comp τ.toRingHom)) =
      hcomp.symm ▸ a ((w.comap σ.toRingHom).comap τ.toRingHom) := by
    have haux : ∀ (u : InfinitePlace L) (h : u = (w.comap σ.toRingHom).comap τ.toRingHom),
        a u = h.symm ▸ a ((w.comap σ.toRingHom).comap τ.toRingHom) := by rintro _ rfl; rfl
    exact haux _ hcomp
  rw [harg]
  exact heq _ hcomp (infTransferHom K (σ * τ) w) (continuous_infTransferHom K (σ * τ) w)
    (infTransferHom_coe K (σ * τ) w) _

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infAdeleAut_algebraMap (σ : Gal(L/K)) (x : L) :
    infAdeleAut K σ (algebraMap L (InfiniteAdeleRing L) x) =
      algebraMap L (InfiniteAdeleRing L) (σ x) := by
  funext w
  change infTransferHom K σ w (algebraMap L (w.comap σ.toRingHom).Completion x) =
    algebraMap L w.Completion (σ x)
  exact infTransferHom_coe K σ w (WithAbs.toAbs (w.comap σ.toRingHom).1 x)

/-- Group automorphism of `NumberField.IdeleGroup (𝓞 L) L` induced by `σ : Gal(L / K)`. -/
def fullIdeleAut (σ : Gal(L/K)) : IdeleGroup (𝓞 L) L →* IdeleGroup (𝓞 L) L :=
  Units.map (RingHom.prodMap (infAdeleAut K σ) (adeleMap σ.toRingHom)).toMonoidHom

omit [NumberField K] [IsGalois K L] in
lemma fullIdeleAut_one : fullIdeleAut K (L := L) 1 = MonoidHom.id _ := by
  ext x
  apply Prod.ext
  · change infAdeleAut K 1 x.val.1 = x.val.1
    rw [infAdeleAut_one]; rfl
  · change adeleMap (RingHom.id L) x.val.2 = x.val.2
    have h1 : adeleMap (RingHom.id L) = RingHom.id (𝔸f L) := by
      refine RingHom.ext fun a ↦ Subtype.ext <| funext fun w ↦ ?_
      change adeleMap (RingHom.id L) a w = a w
      rw [adeleMap_apply (RingHom.id L) (finPlace_comap_id' w) a]
      have hloc : locMap (RingHom.id L) (finPlace_comap_id' w) = RingHom.id (LocField w) :=
        RingHom.ext <| (w.denseRange_algebraMap L).eq (fun y ↦ by simp)
          (continuous_locMap _ _) continuous_id
      exact RingHom.congr_fun hloc (a w)
    exact RingHom.congr_fun h1 x.val.2

omit [NumberField K] [IsGalois K L] in
lemma fullIdeleAut_mul (σ τ : Gal(L/K)) :
    fullIdeleAut K (σ * τ) = (fullIdeleAut K σ).comp (fullIdeleAut K τ) := by
  ext x
  apply Prod.ext
  · change infAdeleAut K (σ * τ) x.val.1 = infAdeleAut K σ (infAdeleAut K τ x.val.1)
    rw [infAdeleAut_mul]; rfl
  · change adeleMap (σ.toRingHom.comp τ.toRingHom) x.val.2 =
      adeleMap σ.toRingHom (adeleMap τ.toRingHom x.val.2)
    have hcomp : adeleMap (σ.toRingHom.comp τ.toRingHom) =
        (adeleMap σ.toRingHom).comp (adeleMap τ.toRingHom) := by
      refine RingHom.ext fun a ↦ Subtype.ext <| funext fun w ↦ ?_
      change adeleMap (σ.toRingHom.comp τ.toRingHom) a w =
        adeleMap σ.toRingHom (adeleMap τ.toRingHom a) w
      have hw : FinPlace.comap (σ.toRingHom.comp τ.toRingHom) w =
          FinPlace.comap τ.toRingHom (FinPlace.comap σ.toRingHom w) :=
        finPlace_comap_comp' σ.toRingHom τ.toRingHom w
      rw [adeleMap_apply (σ.toRingHom.comp τ.toRingHom) hw, adeleMap_apply σ.toRingHom rfl,
        adeleMap_apply τ.toRingHom rfl]
      have hloc : locMap (σ.toRingHom.comp τ.toRingHom) hw =
          (locMap σ.toRingHom rfl).comp (locMap τ.toRingHom rfl) :=
        RingHom.ext <| ((FinPlace.comap τ.toRingHom (FinPlace.comap σ.toRingHom w)).denseRange_algebraMap L).eq
          (fun y ↦ by
            change locMap (σ.toRingHom.comp τ.toRingHom) hw (algebraMap L _ y) =
              locMap σ.toRingHom rfl (locMap τ.toRingHom rfl (algebraMap L _ y))
            rw [locMap_algebraMap, locMap_algebraMap, locMap_algebraMap]; rfl)
          (continuous_locMap _ _) ((continuous_locMap _ _).comp (continuous_locMap _ _))
      exact RingHom.congr_fun hloc _
    exact RingHom.congr_fun hcomp x.val.2

omit [NumberField K] [IsGalois K L] in
lemma fullIdeleAut_unitEmbedding (σ : Gal(L/K)) (x : Lˣ) :
    fullIdeleAut K σ (IdeleGroup.unitEmbedding (𝓞 L) L x) =
      IdeleGroup.unitEmbedding (𝓞 L) L (Units.map σ.toRingHom.toMonoidHom x) := by
  apply Units.ext
  apply Prod.ext
  · exact infAdeleAut_algebraMap K σ x.val
  · exact adeleMap_algebraMap σ.toRingHom x.val

/-- Group automorphism of `NumberField.IdeleClassGroup (𝓞 L) L` induced by `σ : Gal(L / K)`. -/
def ideleClassAut (σ : Gal(L/K)) : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 L) L :=
  QuotientGroup.map (IdeleGroup.principalSubgroup (𝓞 L) L) (IdeleGroup.principalSubgroup (𝓞 L) L)
    (fullIdeleAut K σ) fun _ ⟨x, hx⟩ ↦
      ⟨Units.map σ.toRingHom.toMonoidHom x, by rw [← hx, fullIdeleAut_unitEmbedding]⟩

omit [NumberField K] [IsGalois K L] in
lemma ideleClassAut_one : ideleClassAut K (L := L) 1 = MonoidHom.id _ := by
  ext x
  change QuotientGroup.mk (fullIdeleAut K 1 x) = QuotientGroup.mk x
  rw [fullIdeleAut_one]; rfl

omit [NumberField K] [IsGalois K L] in
lemma ideleClassAut_mul (σ τ : Gal(L/K)) :
    ideleClassAut K (σ * τ) = (ideleClassAut K σ).comp (ideleClassAut K τ) := by
  ext x
  change QuotientGroup.mk (fullIdeleAut K (σ * τ) x) =
    QuotientGroup.mk (fullIdeleAut K σ (fullIdeleAut K τ x))
  rw [fullIdeleAut_mul]; rfl

/-- `IdeleGroup (𝓞 L) L` written additively with discrete topology. -/
abbrev DiscreteIdeleGroup (L : Type) [Field L] [NumberField L] : Type :=
  Additive (IdeleGroup (𝓞 L) L)

instance (L : Type) [Field L] [NumberField L] : TopologicalSpace (DiscreteIdeleGroup L) := ⊥

instance (L : Type) [Field L] [NumberField L] : DiscreteTopology (DiscreteIdeleGroup L) := ⟨rfl⟩

/-- `IdeleClassGroup (𝓞 L) L` written additively with discrete topology. -/
abbrev DiscreteIdeleClassGroup (L : Type) [Field L] [NumberField L] : Type :=
  Additive (IdeleClassGroup (𝓞 L) L)

instance (L : Type) [Field L] [NumberField L] : TopologicalSpace (DiscreteIdeleClassGroup L) := ⊥

instance (L : Type) [Field L] [NumberField L] : DiscreteTopology (DiscreteIdeleClassGroup L) :=
  ⟨rfl⟩

/-- The discrete `Gal(L / K)`-module `DiscreteUnits L` (`Additive Lˣ`). -/
def globalUnitsModule (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    DiscreteModule ℤ Gal(L/K) :=
  DiscreteModule.of
    { toFun := fun σ ↦ (Units.map σ.toRingHom.toMonoidHom).toAdditive.toIntLinearMap
      map_one' := LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := Lˣ)).injective; apply Units.ext; rfl
      map_mul' := fun σ τ ↦ LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := Lˣ)).injective; apply Units.ext; rfl }
    continuous_of_discreteTopology

/-- The discrete `Gal(L / K)`-module `DiscreteIdeleGroup L`
(`Additive (IdeleGroup (𝓞 L) L)`). -/
def fullIdeleModule (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    DiscreteModule ℤ Gal(L/K) :=
  DiscreteModule.of
    { toFun := fun σ ↦ (fullIdeleAut K σ).toAdditive.toIntLinearMap
      map_one' := LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := IdeleGroup (𝓞 L) L)).injective
        change fullIdeleAut K 1 (Additive.toMul x) = Additive.toMul x
        rw [fullIdeleAut_one]; rfl
      map_mul' := fun σ τ ↦ LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := IdeleGroup (𝓞 L) L)).injective
        change fullIdeleAut K (σ * τ) (Additive.toMul x) =
          fullIdeleAut K σ (fullIdeleAut K τ (Additive.toMul x))
        rw [fullIdeleAut_mul]; rfl }
    continuous_of_discreteTopology

/-- The discrete `Gal(L / K)`-module `DiscreteIdeleClassGroup L`
(`Additive (IdeleClassGroup (𝓞 L) L)`). -/
def ideleClassModule (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    DiscreteModule ℤ Gal(L/K) :=
  DiscreteModule.of
    { toFun := fun σ ↦ (ideleClassAut K σ).toAdditive.toIntLinearMap
      map_one' := LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
        change ideleClassAut K 1 (Additive.toMul x) = Additive.toMul x
        rw [ideleClassAut_one]; rfl
      map_mul' := fun σ τ ↦ LinearMap.ext fun x ↦ by
        apply (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
        change ideleClassAut K (σ * τ) (Additive.toMul x) =
          ideleClassAut K σ (ideleClassAut K τ (Additive.toMul x))
        rw [ideleClassAut_mul]; rfl }
    continuous_of_discreteTopology

/-- Diagonal embedding `Lˣ →ₗ[ℤ] IdeleGroup (𝓞 L) L`. -/
def globalUnitsToIdele (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (globalUnitsModule K L).V →ₗ[ℤ] (fullIdeleModule K L).V :=
  (IdeleGroup.unitEmbedding (𝓞 L) L).toAdditive.toIntLinearMap

/-- Quotient map `IdeleGroup (𝓞 L) L →ₗ[ℤ] IdeleClassGroup (𝓞 L) L`. -/
def fullIdeleToClass (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (fullIdeleModule K L).V →ₗ[ℤ] (ideleClassModule K L).V :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 L) L)).toAdditive.toIntLinearMap

lemma globalUnitsToIdele_injective : Injective (globalUnitsToIdele K L) := by
  intro x y h
  apply (Additive.toMul (α := Lˣ)).injective
  apply Units.ext
  have h2 := congrArg (fun z : (fullIdeleModule K L).V ↦ (Additive.toMul z).val.2) h
  exact (algebraMap L (𝔸f L)).injective h2

lemma fullIdeleToClass_surjective : Surjective (fullIdeleToClass K L) := fun z ↦ by
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (IdeleGroup.principalSubgroup (𝓞 L) L)
    (Additive.toMul z)
  exact ⟨Additive.ofMul x, (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective hx⟩

lemma exact_globalUnitsToIdele_fullIdeleToClass :
    Exact (globalUnitsToIdele K L) (fullIdeleToClass K L) := fun x ↦ by
  constructor
  · intro hx
    have h1 : QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 L) L)
        (Additive.toMul (α := IdeleGroup (𝓞 L) L) x) = 1 :=
      congrArg (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)) hx
    obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).1 h1
    exact ⟨Additive.ofMul u, (Additive.toMul (α := IdeleGroup (𝓞 L) L)).injective hu⟩
  · rintro ⟨u, rfl⟩
    apply (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
    exact (QuotientGroup.eq_one_iff _).2 ⟨Additive.toMul u, rfl⟩

lemma globalUnitsToIdele_equivariant (σ : Gal(L/K)) (x : (globalUnitsModule K L).V) :
    globalUnitsToIdele K L ((globalUnitsModule K L).ρ σ x) =
      (fullIdeleModule K L).ρ σ (globalUnitsToIdele K L x) :=
  (Additive.toMul (α := IdeleGroup (𝓞 L) L)).injective (fullIdeleAut_unitEmbedding K σ _).symm

lemma fullIdeleToClass_equivariant (σ : Gal(L/K)) (x : (fullIdeleModule K L).V) :
    fullIdeleToClass K L ((fullIdeleModule K L).ρ σ x) =
      (ideleClassModule K L).ρ σ (fullIdeleToClass K L x) :=
  rfl

/-! ### Local-to-global embeddings and projections at finite and infinite places -/

/-- `finDecompGal K w →ₜ* Gal(L/K)` subgroup inclusion. -/
def finDecompGalIncl (w : FinPlace L) : finDecompGal K w →ₜ* Gal(L/K) :=
  ⟨(finDecompGal K w).subtype, continuous_subtype_val⟩

/-- `infDecompGal K w →ₜ* Gal(L/K)` subgroup inclusion. -/
def infDecompGalIncl (w : InfinitePlace L) : infDecompGal K w →ₜ* Gal(L/K) :=
  ⟨(infDecompGal K w).subtype, continuous_subtype_val⟩

/-- Local-to-idele embedding `(LocField w)ˣ →ₗ[ℤ] IdeleGroup (𝓞 L) L` at a finite place `w`. -/
def finPlaceToIdele (w : FinPlace L) :
    (finCompletionUnitsModule K w).V →ₗ[ℤ] (fullIdeleModule K L).V :=
  ((Units.map (MonoidHom.inr (InfiniteAdeleRing L) (𝔸f L))).comp (locIdele w)).toAdditive.toIntLinearMap

/-- Local-to-idele-class embedding `(LocField w)ˣ →ₗ[ℤ] IdeleClassGroup (𝓞 L) L` at a finite
place `w`. -/
def finPlaceToClass (w : FinPlace L) :
    (finCompletionUnitsModule K w).V →ₗ[ℤ] (ideleClassModule K L).V :=
  (fullIdeleToClass K L).comp (finPlaceToIdele K w)

/-- Local-to-idele embedding `w.Completionˣ →ₗ[ℤ] IdeleGroup (𝓞 L) L` at an infinite place `w`. -/
def infPlaceToIdele (w : InfinitePlace L) :
    (infCompletionUnitsModule K w).V →ₗ[ℤ] (fullIdeleModule K L).V :=
  (IdeleGroup.ofCompletion (𝓞 L) L w).toAdditive.toIntLinearMap

/-- Local-to-idele-class embedding `w.Completionˣ →ₗ[ℤ] IdeleClassGroup (𝓞 L) L` at an infinite
place `w`. -/
def infPlaceToClass (w : InfinitePlace L) :
    (infCompletionUnitsModule K w).V →ₗ[ℤ] (ideleClassModule K L).V :=
  (fullIdeleToClass K L).comp (infPlaceToIdele K w)

lemma finPlaceToIdele_equivariant (w : FinPlace L) (σ : finDecompGal K w)
    (x : (finCompletionUnitsModule K w).V) :
    finPlaceToIdele K w ((finCompletionUnitsModule K w).ρ σ x) =
      (fullIdeleModule K L).ρ σ.1 (finPlaceToIdele K w x) := by
  apply (Additive.toMul (α := IdeleGroup (𝓞 L) L)).injective
  apply Units.ext
  apply Prod.ext
  · change (1 : InfiniteAdeleRing L) = infAdeleAut K σ.1 1
    rw [map_one]
  · apply Subtype.ext
    funext u
    change (locIdele w (Units.map (finCompletionHom K σ).toMonoidHom (Additive.toMul x))).val u =
      adeleMap σ.1.toRingHom (locIdele w (Additive.toMul x)).val u
    rw [adeleMap_apply σ.1.toRingHom rfl]
    by_cases hu : u = w
    · subst hu
      have hloc : locMap σ.1.toRingHom (u := FinPlace.comap σ.1.toRingHom u) (w := u) rfl
          ((locIdele u (Additive.toMul x)).val (FinPlace.comap σ.1.toRingHom u)) =
          finCompletionHom K σ (Additive.toMul x).val := by
        have heq : FinPlace.comap σ.1.toRingHom u = u := σ.2
        have h1 : ∀ (u' : FinPlace L) (h : u' = u),
            locMap σ.1.toRingHom (u := u') (w := u) (heq.trans h.symm)
              ((locIdele u (Additive.toMul x)).val u') =
              finCompletionHom K σ (Additive.toMul x).val := by
          rintro _ rfl
          rw [locIdele_apply_self]
          rfl
        exact h1 _ heq
      rw [locIdele_apply_self, hloc]
      rfl
    · have hu' : FinPlace.comap σ.1.toRingHom u ≠ w := by
        intro heq
        have h1 : FinPlace.comap σ.1⁻¹.toRingHom (FinPlace.comap σ.1.toRingHom u) =
            FinPlace.comap σ.1⁻¹.toRingHom w :=
          congrArg (FinPlace.comap σ.1⁻¹.toRingHom) heq
        have hcomp : σ.1.toRingHom.comp σ.1⁻¹.toRingHom = RingHom.id L := by ext y; simp
        have hL : FinPlace.comap σ.1⁻¹.toRingHom (FinPlace.comap σ.1.toRingHom u) = u := by
          rw [← finPlace_comap_comp', hcomp, finPlace_comap_id']
        have hR : FinPlace.comap σ.1⁻¹.toRingHom w = w := (finDecompGal K w).inv_mem σ.2
        exact hu (hL.symm.trans (h1.trans hR))
      rw [locIdele_apply_of_ne hu, locIdele_apply_of_ne hu', map_one]

lemma finPlaceToClass_equivariant (w : FinPlace L) (σ : finDecompGal K w)
    (x : (finCompletionUnitsModule K w).V) :
    finPlaceToClass K w ((finCompletionUnitsModule K w).ρ σ x) =
      (ideleClassModule K L).ρ σ.1 (finPlaceToClass K w x) := by
  change fullIdeleToClass K L (finPlaceToIdele K w _) = _
  rw [finPlaceToIdele_equivariant, fullIdeleToClass_equivariant]
  rfl

lemma infPlaceToIdele_equivariant (w : InfinitePlace L) (σ : infDecompGal K w)
    (x : (infCompletionUnitsModule K w).V) :
    infPlaceToIdele K w ((infCompletionUnitsModule K w).ρ σ x) =
      (fullIdeleModule K L).ρ σ.1 (infPlaceToIdele K w x) := by
  classical
  apply (Additive.toMul (α := IdeleGroup (𝓞 L) L)).injective
  apply Units.ext
  apply Prod.ext
  · funext u
    change (Pi.mulSingle (M := InfinitePlace.Completion) w
        (infCompletionHom K σ (Additive.toMul x).val)) u =
      infTransferHom K σ.1 u (Pi.mulSingle (M := InfinitePlace.Completion) w (Additive.toMul x).val
        (u.comap σ.1.toRingHom))
    by_cases hu : u = w
    · subst hu
      rw [Pi.mulSingle_eq_same]
      have harg : Pi.mulSingle (M := InfinitePlace.Completion) u (Additive.toMul x).val
          (u.comap σ.1.toRingHom) = σ.2.symm ▸ (Additive.toMul x).val := by
        have h1 : ∀ (u' : InfinitePlace L) (h : u' = u),
            Pi.mulSingle (M := InfinitePlace.Completion) u (Additive.toMul x).val u' =
              h.symm ▸ (Additive.toMul x).val := by
          rintro _ rfl; exact Pi.mulSingle_eq_same _ _
        exact h1 _ σ.2
      rw [harg, infTransferHom_eq_infCompletionHom]
    · have hu' : u.comap σ.1.toRingHom ≠ w := by
        intro heq
        have h1 : (u.comap σ.1.toRingHom).comap σ.1⁻¹.toRingHom = w.comap σ.1⁻¹.toRingHom :=
          congrArg (fun p : InfinitePlace L ↦ p.comap σ.1⁻¹.toRingHom) heq
        have hcomp : σ.1.toRingHom.comp σ.1⁻¹.toRingHom = RingHom.id L := by ext y; simp
        have hL : (u.comap σ.1.toRingHom).comap σ.1⁻¹.toRingHom = u := by
          rw [← InfinitePlace.comap_comp, hcomp, InfinitePlace.comap_id]
        have hR : w.comap σ.1⁻¹.toRingHom = w := (infDecompGal K w).inv_mem σ.2
        exact hu (hL.symm.trans (h1.trans hR))
      rw [Pi.mulSingle_eq_of_ne hu, Pi.mulSingle_eq_of_ne hu', map_one]
  · change (1 : 𝔸f L) = adeleMap σ.1.toRingHom 1
    rw [map_one]

lemma infPlaceToClass_equivariant (w : InfinitePlace L) (σ : infDecompGal K w)
    (x : (infCompletionUnitsModule K w).V) :
    infPlaceToClass K w ((infCompletionUnitsModule K w).ρ σ x) =
      (ideleClassModule K L).ρ σ.1 (infPlaceToClass K w x) := by
  change fullIdeleToClass K L (infPlaceToIdele K w _) = _
  rw [infPlaceToIdele_equivariant, fullIdeleToClass_equivariant]
  rfl

/-- Projection `IdeleGroup (𝓞 L) L →ₗ[ℤ] (LocField w)ˣ` at a finite place `w`. -/
def fullIdeleProjFin (w : FinPlace L) :
    (fullIdeleModule K L).V →ₗ[ℤ] (finCompletionUnitsModule K w).V :=
  ((ideleAt w).comp (Units.map (MonoidHom.snd (InfiniteAdeleRing L) (𝔸f L)))).toAdditive.toIntLinearMap

/-- Projection `IdeleGroup (𝓞 L) L →ₗ[ℤ] w.Completionˣ` at an infinite place `w`. -/
def fullIdeleProjInf (w : InfinitePlace L) :
    (fullIdeleModule K L).V →ₗ[ℤ] (infCompletionUnitsModule K w).V :=
  (Units.map ((Pi.evalMonoidHom InfinitePlace.Completion w).comp
    (MonoidHom.fst (InfiniteAdeleRing L) (𝔸f L)))).toAdditive.toIntLinearMap

lemma fullIdeleProjFin_equivariant (w : FinPlace L) (σ : finDecompGal K w)
    (x : (fullIdeleModule K L).V) :
    fullIdeleProjFin K w ((fullIdeleModule K L).ρ σ.1 x) =
      (finCompletionUnitsModule K w).ρ σ (fullIdeleProjFin K w x) := by
  apply (Additive.toMul (α := (LocField w)ˣ)).injective
  apply Units.ext
  change adeleMap σ.1.toRingHom (Additive.toMul x).val.2 w =
    finCompletionHom K σ ((Additive.toMul x).val.2 w)
  rw [adeleMap_apply σ.1.toRingHom σ.2]
  rfl

lemma fullIdeleProjInf_equivariant (w : InfinitePlace L) (σ : infDecompGal K w)
    (x : (fullIdeleModule K L).V) :
    fullIdeleProjInf K w ((fullIdeleModule K L).ρ σ.1 x) =
      (infCompletionUnitsModule K w).ρ σ (fullIdeleProjInf K w x) := by
  apply (Additive.toMul (α := w.Completionˣ)).injective
  apply Units.ext
  change infTransferHom K σ.1 w ((Additive.toMul x).val.1 (w.comap σ.1.toRingHom)) =
    infCompletionHom K σ ((Additive.toMul x).val.1 w)
  have harg : (Additive.toMul x).val.1 (w.comap σ.1.toRingHom) =
      σ.2.symm ▸ (Additive.toMul x).val.1 w := by
    have haux : ∀ (u : InfinitePlace L) (h : u = w),
        (Additive.toMul x).val.1 u = h.symm ▸ (Additive.toMul x).val.1 w := by rintro _ rfl; rfl
    exact haux _ σ.2
  rw [harg, infTransferHom_eq_infCompletionHom]

/-- Local cohomology projection `H²(Gal(L / K), J_L) →+ H²(finDecompGal K w, L_wˣ)`. -/
def fullIdeleH2ProjFin (w : FinPlace L) :
    (fullIdeleModule K L).H2 →+ (finCompletionUnitsModule K w).H2 :=
  pairMapH2 (ρ := (fullIdeleModule K L).ρ) (ρ' := (finCompletionUnitsModule K w).ρ)
    (finDecompGalIncl K w) (fullIdeleProjFin K w) (fullIdeleProjFin_equivariant K w)

/-- Local cohomology projection `H²(Gal(L / K), J_L) →+ H²(infDecompGal K w, w.Completionˣ)`. -/
def fullIdeleH2ProjInf (w : InfinitePlace L) :
    (fullIdeleModule K L).H2 →+ (infCompletionUnitsModule K w).H2 :=
  pairMapH2 (ρ := (fullIdeleModule K L).ρ) (ρ' := (infCompletionUnitsModule K w).ρ)
    (infDecompGalIncl K w) (fullIdeleProjInf K w) (fullIdeleProjInf_equivariant K w)

end FullIdeleModules

/-! ### Transitivity of `Gal(L / K)` on places, Shapiro vanishing `H¹(G, J_L) = 0`, and `H²` injectivity -/

section IdeleShapiro

set_option maxHeartbeats 250000

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- `Gal(L / K)` acts transitively on the infinite places of `L` lying over a given infinite place
of `K`. -/
lemma exists_infPlace_comap_eq {w₁ w₂ : InfinitePlace L}
    (h : w₁.comap (algebraMap K L) = w₂.comap (algebraMap K L)) :
    ∃ σ : Gal(L/K), w₁.comap σ.toRingHom = w₂ := by
  have hmk : InfinitePlace.mk (w₁.embedding.comp (algebraMap K L)) =
      InfinitePlace.mk (w₂.embedding.comp (algebraMap K L)) := by
    have hm (w : InfinitePlace L) : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) =
        w.comap (algebraMap K L) := by
      conv_rhs => rw [← InfinitePlace.mk_embedding w]
      exact (InfinitePlace.comap_mk _ _).symm
    rw [hm w₁, hm w₂, h]
  have hex_emb : ∃ e₂ : L →+* ℂ, InfinitePlace.mk e₂ = w₂ ∧
      e₂.comp (algebraMap K L) = w₁.embedding.comp (algebraMap K L) := by
    rcases InfinitePlace.mk_eq_iff.1 hmk with heq | hconj
    · exact ⟨w₂.embedding, InfinitePlace.mk_embedding w₂, heq.symm⟩
    · refine ⟨star w₂.embedding, ?_, ?_⟩
      · conv_rhs => rw [← InfinitePlace.mk_embedding w₂]
        exact InfinitePlace.mk_eq_iff.2 (Or.inr (by ext x; simp))
      · ext x
        have hx := congrArg (starRingEnd ℂ) (RingHom.congr_fun hconj x)
        simpa [ComplexEmbedding.conjugate_coe_eq] using hx.symm
  obtain ⟨e₂, he₂_mk, he₂_comp⟩ := hex_emb
  let : Algebra K ℂ := (w₁.embedding.comp (algebraMap K L)).toAlgebra
  let φ₁ : L →ₐ[K] ℂ := { toRingHom := w₁.embedding, commutes' := fun _ ↦ rfl }
  let φ₂ : L →ₐ[K] ℂ := { toRingHom := e₂, commutes' := fun x ↦ RingHom.congr_fun he₂_comp x }
  have hmem_range (x : L) : φ₂ x ∈ Set.range φ₁ := by
    have hmap_splits : (Polynomial.map (algebraMap K L) (minpoly K x)).Splits :=
      Normal.splits (F := K) (K := L) inferInstance x
    have hroot : Polynomial.aeval (φ₂ x) (minpoly K x) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hroot_map : (Polynomial.map φ₁.toRingHom ((minpoly K x).map (algebraMap K L))).IsRoot
        (φ₂ x) := by
      rw [Polynomial.map_map, show φ₁.toRingHom.comp (algebraMap K L) = algebraMap K ℂ from
        φ₁.comp_algebraMap, Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
      exact hroot
    have hfactors := hmap_splits.eq_prod_roots
    have hC : ((minpoly K x).map (algebraMap K L)).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective,
        (minpoly.monic (Algebra.IsIntegral.isIntegral x)).leadingCoeff, map_one]
    rw [hC, map_one, one_mul] at hfactors
    rw [hfactors, Polynomial.map_multiset_prod, Polynomial.IsRoot.def,
      Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot_map
    obtain ⟨p, hp, hpeval⟩ := hroot_map
    rw [Multiset.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [Multiset.mem_map] at hq
    obtain ⟨a, _, rfl⟩ := hq
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hpeval
    exact ⟨a, hpeval.symm⟩
  let σfun : L → L := fun x ↦ Classical.choose (hmem_range x)
  have hσfun (x : L) : φ₁ (σfun x) = φ₂ x := Classical.choose_spec (hmem_range x)
  let σhom : L →ₐ[K] L :=
    { toFun := σfun
      map_one' := φ₁.injective (by change φ₁ (σfun 1) = φ₁ 1; rw [hσfun, map_one, map_one])
      map_mul' := fun x y ↦ φ₁.injective (by
        change φ₁ (σfun (x * y)) = φ₁ (σfun x * σfun y)
        rw [hσfun, map_mul, map_mul, hσfun, hσfun])
      map_zero' := φ₁.injective (by change φ₁ (σfun 0) = φ₁ 0; rw [hσfun, map_zero, map_zero])
      map_add' := fun x y ↦ φ₁.injective (by
        change φ₁ (σfun (x + y)) = φ₁ (σfun x + σfun y)
        rw [hσfun, map_add, map_add, hσfun, hσfun])
      commutes' := fun r ↦ φ₁.injective (by
        change φ₁ (σfun (algebraMap K L r)) = φ₁ (algebraMap K L r)
        rw [hσfun, φ₂.commutes, φ₁.commutes]) }
  let σ : Gal(L/K) := AlgEquiv.ofBijective σhom
    ⟨σhom.injective, LinearMap.surjective_of_injective (f := σhom.toLinearMap) σhom.injective⟩
  refine ⟨σ, ?_⟩
  conv_lhs => rw [← InfinitePlace.mk_embedding w₁]
  rw [InfinitePlace.comap_mk, ← he₂_mk]
  congr 1
  ext x
  exact hσfun x

/-- `Gal(L / K)` acts transitively on the finite places of `L` lying over a given finite place
of `K`. -/
lemma exists_finPlace_comap_eq {w₁ w₂ : FinPlace L}
    (h : w₁.below K = w₂.below K) :
    ∃ σ : Gal(L/K), FinPlace.comap σ.toRingHom w₁ = w₂ := by
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  have hw₁ : IsPlaceOver (placeOver w₁) w₁ := w₁.isPlaceOver_placeOver
  have hw₂ : IsPlaceOver (placeOver w₂) w₂ := w₂.isPlaceOver_placeOver
  have hv₁ : IsPlaceOver (placeOver w₁) (w₁.below K) := hw₁.isPlaceOver_below
  have hv₂ : IsPlaceOver (placeOver w₂) (w₁.below K) := h ▸ hw₂.isPlaceOver_below
  obtain ⟨g, hg⟩ : ∃ g : Gal(Ω/K), g • placeOver w₂ = placeOver w₁ :=
    hv₂.exists_smul Gal(Ω/K) hv₁
  obtain ⟨res, hres⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(L/K),
      ∀ (g : Gal(Ω/K)) (x : L), algebraMap L Ω (φ g • x) = g • algebraMap L Ω x :=
    exists_galois_restrict _ _ (algebraMap L Ω) (by simp [← IsScalarTower.algebraMap_apply])
  refine ⟨res g, ?_⟩
  have hover : IsPlaceOver (placeOver w₂) (FinPlace.comap (res g).toRingHom w₁) := fun y ↦ by
    have h1 := hw₁ (RingOfIntegers.mapRingHom (res g).toRingHom y)
    change (placeOver w₁).valuation (algebraMap L Ω ((res g) (y : L))) < 1 ↔
      RingOfIntegers.mapRingHom (res g).toRingHom y ∈ w₁.asIdeal at h1
    rw [show algebraMap L Ω ((res g) (y : L)) = g • algebraMap L Ω (y : L) from hres g y, ← hg] at h1
    have hsmul := smul_apply_smul_lt_one_iff (A := placeOver w₂) g (x := algebraMap L Ω (y : L))
    exact hsmul.symm.trans h1
  exact hover.unique hw₂

/-- Every infinite place of `K` has an infinite place of `L` lying over it. -/
lemma exists_infPlace_above (v : InfinitePlace K) :
    ∃ w : InfinitePlace L, w.comap (algebraMap K L) = v := by
  let : Algebra K ℂ := v.embedding.toAlgebra
  let φ : L →ₐ[K] ℂ := IsAlgClosed.lift (M := ℂ)
  refine ⟨InfinitePlace.mk φ.toRingHom, ?_⟩
  rw [InfinitePlace.comap_mk]
  have hcomp : φ.toRingHom.comp (algebraMap K L) = v.embedding := φ.comp_algebraMap
  rw [hcomp, InfinitePlace.mk_embedding]

/-- Only finitely many finite places of `K` ramify in `L`. -/
lemma finite_ramified_finPlaces :
    {v : FinPlace K | ∃ w : FinPlace L, w.below K = v ∧ w.asIdeal.ramificationIdx (𝓞 K) ≠ 1}.Finite := by
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  obtain ⟨res, hres⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(L/K),
      ∀ (g : Gal(Ω/K)) (x : L), algebraMap L Ω (φ g • x) = g • algebraMap L Ω x :=
    exists_galois_restrict _ _ (algebraMap L Ω) (by simp [← IsScalarTower.algebraMap_apply])
  let U : Subgroup Gal(Ω/K) := res.toMonoidHom.ker
  have hU_open : U.IsOpen :=
    (isOpen_discrete ({(1 : Gal(L/K))} : Set Gal(L/K))).preimage res.continuous_toFun
  have hU_fact : Fact U.IsOpen := ⟨hU_open⟩
  have hU_closed : IsClosed (U : Set Gal(Ω/K)) := U.isClosed_of_isOpen hU_open
  have hker_eq : fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) = U := by
    ext g
    simp only [U, MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, mem_fixingSubgroup_iff,
      Set.forall_mem_range, AlgEquiv.ext_iff, AlgEquiv.one_apply]
    refine forall_congr' fun x ↦ ?_
    rw [← hres g x, (algebraMap L Ω).injective.eq_iff]
    rfl
  have : IsProGalois U L Ω := IsProGalois.of_fixingSubgroup_eq (K := K) hker_eq
  have hfin := finite_ramified (Γ := Gal(Ω/K)) (K := K) hU_open
  rw [Filter.eventually_cofinite] at hfin
  refine hfin.subset ?_
  rintro v ⟨w, rfl, hram⟩ hgood
  exact hram (w.isPlaceOver_placeOver.isPlaceOver_below.ramificationIdx_eq_one_of_inertiaGroup_le
    U w.isPlaceOver_placeOver (hgood (placeOver w) w.isPlaceOver_placeOver.isPlaceOver_below))

/-- Map an idele `a : (fullIdeleModule K L).V` into `CoindSub (infDecompGal K w₀)` at an infinite
place `w₀` via `g ↦ fullIdeleProjInf K w₀ (g⁻¹ • a)`. -/
private def ideleToInfCoind (w₀ : InfinitePlace L) :
    (fullIdeleModule K L).V →ₗ[ℤ] CoindSub (infDecompGal K w₀) (infCompletionUnitsModule K w₀).ρ where
  toFun a := ⟨fun g ↦ fullIdeleProjInf K w₀ ((fullIdeleModule K L).ρ g⁻¹ a), fun g h ↦ by
    change fullIdeleProjInf K w₀ ((fullIdeleModule K L).ρ (g * h.1)⁻¹ a) =
      (infCompletionUnitsModule K w₀).ρ h⁻¹
        (fullIdeleProjInf K w₀ ((fullIdeleModule K L).ρ g⁻¹ a))
    rw [mul_inv_rev, map_mul]
    exact fullIdeleProjInf_equivariant K w₀ h⁻¹ _⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by simp

private lemma ideleToInfCoind_equiv (w₀ : InfinitePlace L) (σ : Gal(L/K))
    (a : (fullIdeleModule K L).V) :
    ideleToInfCoind K w₀ ((fullIdeleModule K L).ρ σ a) =
      coindAct (infDecompGal K w₀) (infCompletionUnitsModule K w₀).ρ σ
        (ideleToInfCoind K w₀ a) := by
  apply Subtype.ext; funext g
  change fullIdeleProjInf K w₀ ((fullIdeleModule K L).ρ g⁻¹ ((fullIdeleModule K L).ρ σ a)) =
    fullIdeleProjInf K w₀ ((fullIdeleModule K L).ρ (σ⁻¹ * g)⁻¹ a)
  rw [mul_inv_rev, inv_inv, map_mul]
  rfl

/-- Map an idele `a : (fullIdeleModule K L).V` into `CoindSub (finDecompGal K w₀)` at a finite
place `w₀` via `g ↦ fullIdeleProjFin K w₀ (g⁻¹ • a)`. -/
private def ideleToFinCoind (w₀ : FinPlace L) :
    (fullIdeleModule K L).V →ₗ[ℤ] CoindSub (finDecompGal K w₀) (finCompletionUnitsModule K w₀).ρ where
  toFun a := ⟨fun g ↦ fullIdeleProjFin K w₀ ((fullIdeleModule K L).ρ g⁻¹ a), fun g h ↦ by
    change fullIdeleProjFin K w₀ ((fullIdeleModule K L).ρ (g * h.1)⁻¹ a) =
      (finCompletionUnitsModule K w₀).ρ h⁻¹
        (fullIdeleProjFin K w₀ ((fullIdeleModule K L).ρ g⁻¹ a))
    rw [mul_inv_rev, map_mul]
    exact fullIdeleProjFin_equivariant K w₀ h⁻¹ _⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by simp
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by simp

private lemma ideleToFinCoind_equiv (w₀ : FinPlace L) (σ : Gal(L/K))
    (a : (fullIdeleModule K L).V) :
    ideleToFinCoind K w₀ ((fullIdeleModule K L).ρ σ a) =
      coindAct (finDecompGal K w₀) (finCompletionUnitsModule K w₀).ρ σ
        (ideleToFinCoind K w₀ a) := by
  apply Subtype.ext; funext g
  change fullIdeleProjFin K w₀ ((fullIdeleModule K L).ρ g⁻¹ ((fullIdeleModule K L).ρ σ a)) =
    fullIdeleProjFin K w₀ ((fullIdeleModule K L).ρ (σ⁻¹ * g)⁻¹ a)
  rw [mul_inv_rev, inv_inv, map_mul]
  rfl

omit [NumberField L] in
private lemma coe_eqRec_units {u w₀ : InfinitePlace L} (h : u = w₀) (x : w₀.Completionˣ) :
    ((h.symm ▸ x : u.Completionˣ) : u.Completion) = h.symm ▸ (x : w₀.Completion) := by
  subst h; rfl

/-- Recover the `w`-component of an infinite-place orbit from an element of
`CoindSub (infDecompGal K w₀)`: if `w.comap τ = w₀`, send `φ ↦ infTransferHom τ w (φ τ)`. -/
private def infCoindEval {w₀ w : InfinitePlace L} (τ : Gal(L/K)) (hτ : w.comap τ.toRingHom = w₀)
    (φ : CoindSub (infDecompGal K w₀) (infCompletionUnitsModule K w₀).ρ) : w.Completionˣ :=
  Units.map (infTransferHom K τ w).toMonoidHom
    (hτ.symm ▸ Additive.toMul (α := w₀.Completionˣ) (φ.1 τ))

omit [IsGalois K L] in
private lemma infCoindEval_eq_of_eq {w₀ w : InfinitePlace L} {τ₁ τ₂ : Gal(L/K)}
    (h₁ : w.comap τ₁.toRingHom = w₀) (h₂ : w.comap τ₂.toRingHom = w₀)
    (φ : CoindSub (infDecompGal K w₀) (infCompletionUnitsModule K w₀).ρ) :
    infCoindEval K τ₁ h₁ φ = infCoindEval K τ₂ h₂ φ := by
  have hmem : τ₁⁻¹ * τ₂ ∈ infDecompGal K w₀ := by
    change w₀.comap (τ₁⁻¹.toRingHom.comp τ₂.toRingHom) = w₀
    conv_lhs => rw [← h₁]
    rw [← InfinitePlace.comap_comp]
    have hcomp : τ₁.toRingHom.comp τ₁⁻¹.toRingHom = RingHom.id L := by ext x; simp
    rw [← RingHom.comp_assoc, hcomp, RingHom.id_comp, h₂]
  let h : infDecompGal K w₀ := ⟨τ₁⁻¹ * τ₂, hmem⟩
  have hτ₂ : τ₂ = τ₁ * h.1 := by simp [h]
  have hφ : φ.1 τ₂ = (infCompletionUnitsModule K w₀).ρ h⁻¹ (φ.1 τ₁) := by
    rw [hτ₂]; exact φ.2 τ₁ h
  apply Units.ext
  change infTransferHom K τ₁ w ((h₁.symm ▸ Additive.toMul (α := w₀.Completionˣ) (φ.1 τ₁) : _).val) =
    infTransferHom K τ₂ w ((h₂.symm ▸ Additive.toMul (α := w₀.Completionˣ) (φ.1 τ₂) : _).val)
  rw [coe_eqRec_units h₁, coe_eqRec_units h₂]
  have hfun : ∀ (u₁ u₂ : InfinitePlace L) (hu₁ : u₁ = w₀) (hu₂ : u₂ = w₀)
      (f₁ : u₁.Completion →+* w.Completion) (hf₁ : Continuous f₁)
      (hc₁ : ∀ y : WithAbs u₁.1, f₁ y = ((WithAbs.map u₁.1 w.1 τ₁.toRingHom y : WithAbs w.1) : w.Completion))
      (f₂ : u₂.Completion →+* w.Completion) (hf₂ : Continuous f₂)
      (hc₂ : ∀ y : WithAbs u₂.1, f₂ y = ((WithAbs.map u₂.1 w.1 τ₂.toRingHom y : WithAbs w.1) : w.Completion))
      (z : w₀.Completion),
      f₁ (hu₁.symm ▸ z) = f₂ (hu₂.symm ▸ infCompletionHom K h⁻¹ z) := by
    rintro _ _ rfl rfl f₁ hf₁ hc₁ f₂ hf₂ hc₂ z
    have hEq : f₁ = f₂.comp (infCompletionHom K h⁻¹) := by
      apply DFunLike.ext'
      refine AbsoluteValue.Completion.ext hf₁ (hf₂.comp (continuous_infCompletionHom K h⁻¹)) fun y ↦ ?_
      rw [hc₁ y, RingHom.comp_apply, infCompletionHom_coe, hc₂]
      congr 1
      apply (WithAbs.equiv w.1).injective
      change τ₁ y.ofAbs = τ₂ (h⁻¹.1 y.ofAbs)
      simp [h]
    exact RingHom.congr_fun hEq z
  have hval2 : (Additive.toMul (α := w₀.Completionˣ) (φ.1 τ₂)).val =
      infCompletionHom K h⁻¹ (Additive.toMul (α := w₀.Completionˣ) (φ.1 τ₁)).val := by
    rw [hφ]; rfl
  rw [hval2]
  exact hfun _ _ h₁ h₂ (infTransferHom K τ₁ w) (continuous_infTransferHom K τ₁ w)
    (infTransferHom_coe K τ₁ w) (infTransferHom K τ₂ w) (continuous_infTransferHom K τ₂ w)
    (infTransferHom_coe K τ₂ w) _

private lemma infCoindEval_ideleToInfCoind {w₀ w : InfinitePlace L} (τ : Gal(L/K))
    (hτ : w.comap τ.toRingHom = w₀) (a : (fullIdeleModule K L).V) :
    infCoindEval K τ hτ (ideleToInfCoind K w₀ a) =
      Additive.toMul (α := w.Completionˣ) (fullIdeleProjInf K w a) := by
  apply Units.ext
  change infTransferHom K τ w
      ((hτ.symm ▸ Additive.toMul (α := w₀.Completionˣ)
        (fullIdeleProjInf K w₀ ((fullIdeleModule K L).ρ τ⁻¹ a)) : _).val) =
    (Additive.toMul (α := IdeleGroup (𝓞 L) L) a).val.1 w
  rw [coe_eqRec_units hτ]
  change infTransferHom K τ w
      (hτ.symm ▸ infTransferHom K τ⁻¹ w₀ ((Additive.toMul (α := IdeleGroup (𝓞 L) L) a).val.1
        (w₀.comap τ⁻¹.toRingHom))) =
    (Additive.toMul (α := IdeleGroup (𝓞 L) L) a).val.1 w
  have hcomp : infAdeleAut K τ (infAdeleAut K τ⁻¹ (Additive.toMul (α := IdeleGroup (𝓞 L) L) a).val.1) w =
      (Additive.toMul (α := IdeleGroup (𝓞 L) L) a).val.1 w := by
    rw [← RingHom.comp_apply, ← infAdeleAut_mul, mul_inv_cancel, infAdeleAut_one]
    rfl
  rw [← hcomp]
  have haux : ∀ (u : InfinitePlace L) (hu : u = w₀),
      hu.symm ▸ infTransferHom K τ⁻¹ w₀ ((Additive.toMul (α := IdeleGroup (𝓞 L) L) a).val.1
        (w₀.comap τ⁻¹.toRingHom)) =
      infTransferHom K τ⁻¹ u ((Additive.toMul (α := IdeleGroup (𝓞 L) L) a).val.1
        (u.comap τ⁻¹.toRingHom)) := by
    rintro _ rfl; rfl
  exact congrArg (infTransferHom K τ w) (haux _ hτ)

/-- Recover the `w`-component of a finite-place orbit from an element of
`CoindSub (finDecompGal K w₀)`. -/
private def finCoindEval {w₀ w : FinPlace L} (τ : Gal(L/K)) (hτ : FinPlace.comap τ.toRingHom w = w₀)
    (φ : CoindSub (finDecompGal K w₀) (finCompletionUnitsModule K w₀).ρ) : (LocField w)ˣ :=
  Units.map (locMap τ.toRingHom hτ).toMonoidHom (Additive.toMul (α := (LocField w₀)ˣ) (φ.1 τ))

omit [IsGalois K L] in
private lemma finCoindEval_eq_of_eq {w₀ w : FinPlace L} {τ₁ τ₂ : Gal(L/K)}
    (h₁ : FinPlace.comap τ₁.toRingHom w = w₀) (h₂ : FinPlace.comap τ₂.toRingHom w = w₀)
    (φ : CoindSub (finDecompGal K w₀) (finCompletionUnitsModule K w₀).ρ) :
    finCoindEval K τ₁ h₁ φ = finCoindEval K τ₂ h₂ φ := by
  have hmem : τ₁⁻¹ * τ₂ ∈ finDecompGal K w₀ := by
    change FinPlace.comap (τ₁⁻¹.toRingHom.comp τ₂.toRingHom) w₀ = w₀
    conv_lhs => rw [← h₁]
    rw [← finPlace_comap_comp']
    have hcomp : τ₁.toRingHom.comp τ₁⁻¹.toRingHom = RingHom.id L := by ext x; simp
    rw [← RingHom.comp_assoc, hcomp, RingHom.id_comp, h₂]
  let h : finDecompGal K w₀ := ⟨τ₁⁻¹ * τ₂, hmem⟩
  have hτ₂ : τ₂ = τ₁ * h.1 := by simp [h]
  have hφ : φ.1 τ₂ = (finCompletionUnitsModule K w₀).ρ h⁻¹ (φ.1 τ₁) := by
    rw [hτ₂]; exact φ.2 τ₁ h
  apply Units.ext
  change locMap τ₁.toRingHom h₁ (Additive.toMul (α := (LocField w₀)ˣ) (φ.1 τ₁)).val =
    locMap τ₂.toRingHom h₂ (Additive.toMul (α := (LocField w₀)ˣ) (φ.1 τ₂)).val
  have hval2 : (Additive.toMul (α := (LocField w₀)ˣ) (φ.1 τ₂)).val =
      finCompletionHom K h⁻¹ (Additive.toMul (α := (LocField w₀)ˣ) (φ.1 τ₁)).val := by
    rw [hφ]; rfl
  rw [hval2]
  have hEq : locMap τ₁.toRingHom h₁ = (locMap τ₂.toRingHom h₂).comp (finCompletionHom K h⁻¹) :=
    RingHom.ext <| (w₀.denseRange_algebraMap L).eq (fun y ↦ by
      change locMap τ₁.toRingHom h₁ (algebraMap L _ y) =
        locMap τ₂.toRingHom h₂ (finCompletionHom K h⁻¹ (algebraMap L _ y))
      rw [locMap_algebraMap, finCompletionHom_algebraMap, locMap_algebraMap]
      congr 1
      change τ₁ y = τ₂ (h⁻¹.1 y)
      simp [h]) (continuous_locMap _ _)
      ((continuous_locMap _ _).comp (continuous_finCompletionHom K h⁻¹))
  exact RingHom.congr_fun hEq _

private lemma finCoindEval_ideleToFinCoind {w₀ w : FinPlace L} (τ : Gal(L/K))
    (hτ : FinPlace.comap τ.toRingHom w = w₀) (a : (fullIdeleModule K L).V) :
    finCoindEval K τ hτ (ideleToFinCoind K w₀ a) =
      Additive.toMul (α := (LocField w)ˣ) (fullIdeleProjFin K w a) := by
  apply Units.ext
  change locMap τ.toRingHom hτ
      (adeleMap τ⁻¹.toRingHom (Additive.toMul (α := IdeleGroup (𝓞 L) L) a).val.2 w₀) =
    (Additive.toMul (α := IdeleGroup (𝓞 L) L) a).val.2 w
  have hw_eq : FinPlace.comap τ⁻¹.toRingHom w₀ = w := by
    rw [← hτ, ← finPlace_comap_comp']
    have hcomp : τ.toRingHom.comp τ⁻¹.toRingHom = RingHom.id L := by ext x; simp
    rw [hcomp, finPlace_comap_id']
  rw [adeleMap_apply τ⁻¹.toRingHom hw_eq]
  have hEq : (locMap τ.toRingHom hτ).comp (locMap τ⁻¹.toRingHom hw_eq) = RingHom.id (LocField w) :=
    RingHom.ext <| (w.denseRange_algebraMap L).eq (fun y ↦ by
      change locMap τ.toRingHom hτ (locMap τ⁻¹.toRingHom hw_eq (algebraMap L _ y)) = algebraMap L _ y
      rw [locMap_algebraMap, locMap_algebraMap]
      congr 1; simp) ((continuous_locMap _ _).comp (continuous_locMap _ _)) continuous_id
  exact RingHom.congr_fun hEq _

omit [IsGalois K L] in
private lemma v_finCoindEval {w₀ w : FinPlace L} (τ : Gal(L/K))
    (hτ : FinPlace.comap τ.toRingHom w = w₀)
    (φ : CoindSub (finDecompGal K w₀) (finCompletionUnitsModule K w₀).ρ) :
    Valued.v (finCoindEval K τ hτ φ).val =
      Valued.v (Additive.toMul (α := (LocField w₀)ˣ) (φ.1 τ)).val :=
  v_locMap_eq_of_surjective τ.toRingHom hτ τ.surjective _

/-- Helper assembling a `NumberField.IdeleGroup (𝓞 L) L` element from its infinite components
`aInf : ∀ w : InfinitePlace L, w.Completionˣ` and finite components `aFin : ∀ w : FinPlace L, (LocField w)ˣ`
that are integral units at almost all finite places. -/
private def mkIdele (aInf : ∀ w : InfinitePlace L, w.Completionˣ)
    (aFin : ∀ w : FinPlace L, (LocField w)ˣ)
    (hfin : ∀ᶠ w : FinPlace L in Filter.cofinite, Valued.v (aFin w).val = 1) :
    IdeleGroup (𝓞 L) L :=
  let aInfU : (InfiniteAdeleRing L)ˣ := MulEquiv.piUnits.symm aInf
  let fVal : 𝔸f L := ⟨fun w ↦ (aFin w).val, hfin.mono fun _ hw ↦ hw.le⟩
  let fInv : 𝔸f L := ⟨fun w ↦ (aFin w)⁻¹.val, hfin.mono fun w hw ↦ by
    change Valued.v (aFin w)⁻¹.val ≤ 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, hw, inv_one]⟩
  let aFinU : (𝔸f L)ˣ :=
    { val := fVal
      inv := fInv
      val_inv := Subtype.ext <| funext fun w ↦ (aFin w).val_inv
      inv_val := Subtype.ext <| funext fun w ↦ (aFin w).inv_val }
  MulEquiv.prodUnits.symm (aInfU, aFinU)

private lemma fullIdeleProjInf_mkIdele (aInf : ∀ w : InfinitePlace L, w.Completionˣ)
    (aFin : ∀ w : FinPlace L, (LocField w)ˣ)
    (hfin : ∀ᶠ w : FinPlace L in Filter.cofinite, Valued.v (aFin w).val = 1)
    (w : InfinitePlace L) :
    Additive.toMul (α := w.Completionˣ)
      (fullIdeleProjInf K w (Additive.ofMul (mkIdele aInf aFin hfin))) = aInf w := by
  apply Units.ext; rfl

private lemma fullIdeleProjFin_mkIdele (aInf : ∀ w : InfinitePlace L, w.Completionˣ)
    (aFin : ∀ w : FinPlace L, (LocField w)ˣ)
    (hfin : ∀ᶠ w : FinPlace L in Filter.cofinite, Valued.v (aFin w).val = 1)
    (w : FinPlace L) :
    Additive.toMul (α := (LocField w)ˣ)
      (fullIdeleProjFin K w (Additive.ofMul (mkIdele aInf aFin hfin))) = aFin w := by
  apply Units.ext; rfl

/-- Assemble an element of `(fullIdeleModule K L).V` from one coinduced orbit vector `mInf v` per
infinite place `v` of `K` and one `mFin v` per finite place `v` of `K`, assuming `mFin v` takes
integral unit values for all but finitely many `v`. -/
private def assembleIdele
    (wInf : InfinitePlace K → InfinitePlace L)
    (hwInf : ∀ v, (wInf v).comap (algebraMap K L) = v)
    (wFin : FinPlace K → FinPlace L)
    (hwFin : ∀ v, (wFin v).below K = v)
    (mInf : ∀ v, CoindSub (infDecompGal K (wInf v)) (infCompletionUnitsModule K (wInf v)).ρ)
    (mFin : ∀ v, CoindSub (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ)
    (hfin : ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ g : Gal(L/K), Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ) ((mFin v).1 g)).val = 1) :
    (fullIdeleModule K L).V :=
  let aInf : ∀ w : InfinitePlace L, w.Completionˣ := fun w ↦
    let v := w.comap (algebraMap K L)
    have hex : ∃ τ : Gal(L/K), w.comap τ.toRingHom = wInf v :=
      exists_infPlace_comap_eq K (hwInf v).symm
    infCoindEval K (Classical.choose hex) (Classical.choose_spec hex) (mInf v)
  let aFin : ∀ w : FinPlace L, (LocField w)ˣ := fun w ↦
    let v := FinPlace.below K w
    have hex : ∃ τ : Gal(L/K), FinPlace.comap τ.toRingHom w = wFin v :=
      exists_finPlace_comap_eq K (hwFin v).symm
    finCoindEval K (Classical.choose hex) (Classical.choose_spec hex) (mFin v)
  have haFin_unit : ∀ᶠ w : FinPlace L in Filter.cofinite, Valued.v (aFin w).val = 1 := by
    have hpre : ∀ᶠ w : FinPlace L in Filter.cofinite,
        ∀ g : Gal(L/K), Valued.v (Additive.toMul (α := (LocField (wFin (FinPlace.below K w)))ˣ)
          ((mFin (FinPlace.below K w)).1 g)).val = 1 :=
      tendsto_place_comap_cofinite (algebraMap K L) hfin
    exact hpre.mono fun w hw ↦ by
      dsimp only [aFin]
      rw [v_finCoindEval]
      exact hw _
  Additive.ofMul (mkIdele aInf aFin haFin_unit)

private lemma ideleToInfCoind_assembleIdele
    (wInf : InfinitePlace K → InfinitePlace L)
    (hwInf : ∀ v, (wInf v).comap (algebraMap K L) = v)
    (wFin : FinPlace K → FinPlace L)
    (hwFin : ∀ v, (wFin v).below K = v)
    (mInf : ∀ v, CoindSub (infDecompGal K (wInf v)) (infCompletionUnitsModule K (wInf v)).ρ)
    (mFin : ∀ v, CoindSub (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ)
    (hfin : ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ g : Gal(L/K), Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ) ((mFin v).1 g)).val = 1)
    (v : InfinitePlace K) :
    ideleToInfCoind K (wInf v) (assembleIdele K wInf hwInf wFin hwFin mInf mFin hfin) = mInf v := by
  apply Subtype.ext; funext σ
  let w' := (wInf v).comap σ⁻¹.toRingHom
  have hw' : w'.comap (algebraMap K L) = v := by
    change ((wInf v).comap σ⁻¹.toRingHom).comap (algebraMap K L) = v
    rw [← InfinitePlace.comap_comp]
    have hcomp : σ⁻¹.toRingHom.comp (algebraMap K L) = algebraMap K L := by
      ext r; exact σ⁻¹.commutes r
    rw [hcomp, hwInf v]
  have hσ : w'.comap σ.toRingHom = wInf v := by
    change ((wInf v).comap σ⁻¹.toRingHom).comap σ.toRingHom = wInf v
    rw [← InfinitePlace.comap_comp]
    have hcomp : σ⁻¹.toRingHom.comp σ.toRingHom = RingHom.id L := by ext r; simp
    rw [hcomp, InfinitePlace.comap_id]
  have h1 : infCoindEval K σ hσ
      (ideleToInfCoind K (wInf v) (assembleIdele K wInf hwInf wFin hwFin mInf mFin hfin)) =
      infCoindEval K σ hσ (mInf v) := by
    rw [infCoindEval_ideleToInfCoind, assembleIdele, fullIdeleProjInf_mkIdele]
    have haux : ∀ (v' : InfinitePlace K) (hv' : v' = v) (hσ' : w'.comap σ.toRingHom = wInf v')
        (hex' : ∃ τ : Gal(L/K), w'.comap τ.toRingHom = wInf v'),
        infCoindEval K (Classical.choose hex') (Classical.choose_spec hex') (mInf v') =
          infCoindEval K σ hσ' (mInf v') := by
      intro v' hv' hσ' hex'
      subst hv'
      exact infCoindEval_eq_of_eq K (Classical.choose_spec hex') hσ' (mInf v')
    have hres := haux (w'.comap (algebraMap K L)) hw' (hw'.symm ▸ hσ)
      (exists_infPlace_comap_eq K (hwInf (w'.comap (algebraMap K L))).symm)
    refine hres.trans ?_
    have htrans : ∀ (v' : InfinitePlace K) (hv' : v' = v),
        infCoindEval K σ (hv'.symm ▸ hσ) (mInf v') = infCoindEval K σ hσ (mInf v) := by
      rintro _ rfl; rfl
    exact htrans _ hw'
  have h2 := congrArg Units.val h1
  change infTransferHom K σ w' ((hσ.symm ▸ Additive.toMul (α := (wInf v).Completionˣ)
      ((ideleToInfCoind K (wInf v) _).1 σ) : _).val) =
    infTransferHom K σ w' ((hσ.symm ▸ Additive.toMul (α := (wInf v).Completionˣ)
      ((mInf v).1 σ) : _).val) at h2
  rw [coe_eqRec_units hσ, coe_eqRec_units hσ] at h2
  have h3 := (infTransferHom K σ w').injective h2
  apply (Additive.toMul (α := (wInf v).Completionˣ)).injective
  apply Units.ext
  have haux : ∀ (u : InfinitePlace L) (hu : u = wInf v) (x y : (wInf v).Completion),
      (hu.symm ▸ x : u.Completion) = (hu.symm ▸ y : u.Completion) → x = y := by
    rintro _ rfl x y h; exact h
  exact haux _ hσ _ _ h3

private lemma ideleToFinCoind_assembleIdele
    (wInf : InfinitePlace K → InfinitePlace L)
    (hwInf : ∀ v, (wInf v).comap (algebraMap K L) = v)
    (wFin : FinPlace K → FinPlace L)
    (hwFin : ∀ v, (wFin v).below K = v)
    (mInf : ∀ v, CoindSub (infDecompGal K (wInf v)) (infCompletionUnitsModule K (wInf v)).ρ)
    (mFin : ∀ v, CoindSub (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ)
    (hfin : ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ g : Gal(L/K), Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ) ((mFin v).1 g)).val = 1)
    (v : FinPlace K) :
    ideleToFinCoind K (wFin v) (assembleIdele K wInf hwInf wFin hwFin mInf mFin hfin) = mFin v := by
  apply Subtype.ext; funext σ
  let w' := FinPlace.comap σ⁻¹.toRingHom (wFin v)
  have hw' : FinPlace.below K w' = v := by
    change FinPlace.comap (algebraMap K L) (FinPlace.comap σ⁻¹.toRingHom (wFin v)) = v
    rw [← finPlace_comap_comp']
    have hcomp : σ⁻¹.toRingHom.comp (algebraMap K L) = algebraMap K L := by
      ext r; exact σ⁻¹.commutes r
    rw [hcomp]
    exact hwFin v
  have hσ : FinPlace.comap σ.toRingHom w' = wFin v := by
    change FinPlace.comap σ.toRingHom (FinPlace.comap σ⁻¹.toRingHom (wFin v)) = wFin v
    rw [← finPlace_comap_comp']
    have hcomp : σ⁻¹.toRingHom.comp σ.toRingHom = RingHom.id L := by ext r; simp
    rw [hcomp, finPlace_comap_id']
  have h1 : finCoindEval K σ hσ
      (ideleToFinCoind K (wFin v) (assembleIdele K wInf hwInf wFin hwFin mInf mFin hfin)) =
      finCoindEval K σ hσ (mFin v) := by
    rw [finCoindEval_ideleToFinCoind, assembleIdele, fullIdeleProjFin_mkIdele]
    have haux : ∀ (v' : FinPlace K) (hv' : v' = v) (hσ' : FinPlace.comap σ.toRingHom w' = wFin v')
        (hex' : ∃ τ : Gal(L/K), FinPlace.comap τ.toRingHom w' = wFin v'),
        finCoindEval K (Classical.choose hex') (Classical.choose_spec hex') (mFin v') =
          finCoindEval K σ hσ' (mFin v') := by
      intro v' hv' hσ' hex'
      subst hv'
      exact finCoindEval_eq_of_eq K (Classical.choose_spec hex') hσ' (mFin v')
    have hres := haux (FinPlace.below K w') hw' (hw'.symm ▸ hσ)
      (exists_finPlace_comap_eq K (hwFin (FinPlace.below K w')).symm)
    refine hres.trans ?_
    have htrans : ∀ (v' : FinPlace K) (hv' : v' = v),
        finCoindEval K σ (hv'.symm ▸ hσ) (mFin v') = finCoindEval K σ hσ (mFin v) := by
      rintro _ rfl; rfl
    exact htrans _ hw'
  have h2 := congrArg Units.val h1
  change locMap σ.toRingHom hσ (Additive.toMul (α := (LocField (wFin v))ˣ)
      ((ideleToFinCoind K (wFin v) _).1 σ)).val =
    locMap σ.toRingHom hσ (Additive.toMul (α := (LocField (wFin v))ˣ)
      ((mFin v).1 σ)).val at h2
  apply (Additive.toMul (α := (LocField (wFin v))ˣ)).injective
  apply Units.ext
  exact (locMap σ.toRingHom hσ).injective h2

/-- Two full ideles `a, b : (fullIdeleModule K L).V` are equal if their `ideleToInfCoind` and
`ideleToFinCoind` images agree at one chosen place above each infinite and finite place of `K`. -/
private lemma eq_of_ideleToCoind_eq
    (wInf : InfinitePlace K → InfinitePlace L)
    (hwInf : ∀ v, (wInf v).comap (algebraMap K L) = v)
    (wFin : FinPlace K → FinPlace L)
    (hwFin : ∀ v, (wFin v).below K = v)
    {a b : (fullIdeleModule K L).V}
    (hInf : ∀ v, ideleToInfCoind K (wInf v) a = ideleToInfCoind K (wInf v) b)
    (hFin : ∀ v, ideleToFinCoind K (wFin v) a = ideleToFinCoind K (wFin v) b) :
    a = b := by
  apply (Additive.toMul (α := IdeleGroup (𝓞 L) L)).injective
  apply Units.ext
  apply Prod.ext
  · funext w
    let v := w.comap (algebraMap K L)
    obtain ⟨τ, hτ⟩ := exists_infPlace_comap_eq K (hwInf v).symm
    have h1 := congrArg (fun φ ↦ (infCoindEval K τ hτ φ).val) (hInf v)
    rw [infCoindEval_ideleToInfCoind, infCoindEval_ideleToInfCoind] at h1
    exact h1
  · apply Subtype.ext; funext w
    let v := FinPlace.below K w
    obtain ⟨τ, hτ⟩ := exists_finPlace_comap_eq K (hwFin v).symm
    have h1 := congrArg (fun φ ↦ (finCoindEval K τ hτ φ).val) (hFin v)
    rw [finCoindEval_ideleToFinCoind, finCoindEval_ideleToFinCoind] at h1
    exact h1

/-- **Shapiro vanishing for full ideles:** `H¹(Gal(L / K), IdeleGroup (𝓞 L) L) = 0` for every
finite Galois extension `L / K` of number fields. -/
theorem isTrivialH1_fullIdeleModule :
    IsTrivialH1 (fullIdeleModule K L).ρ := by
  classical
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  intro f
  choose wInf hwInf using fun v : InfinitePlace K ↦ exists_infPlace_above K (L := L) v
  choose wFin hwFin using fun v : FinPlace K ↦ FinPlace.comap_surjective (algebraMap K L) v
  have hex_inf (v : InfinitePlace K) :
      ∃ m : CoindSub (infDecompGal K (wInf v)) (infCompletionUnitsModule K (wInf v)).ρ,
        ∀ g : Gal(L/K), ideleToInfCoind K (wInf v) (f.1 g) =
          coindAct (infDecompGal K (wInf v)) (infCompletionUnitsModule K (wInf v)).ρ g m - m := by
    let fLoc : Z1 (infCompletionUnitsModule K (wInf v)).ρ :=
      ⟨fun σ ↦ fullIdeleProjInf K (wInf v) (f.1 σ.1), continuous_of_discreteTopology,
        fun σ₁ σ₂ ↦ by
          change fullIdeleProjInf K (wInf v) (f.1 (σ₁.1 * σ₂.1)) = _
          rw [f.2.2, map_add, fullIdeleProjInf_equivariant]⟩
    obtain ⟨m₀, hm₀⟩ := isTrivialH1_infCompletionUnitsModule K (wInf v) fLoc
    exact coind_H1_coboundary (infDecompGal K (wInf v)) (infCompletionUnitsModule K (wInf v)).ρ
      (fun g ↦ ideleToInfCoind K (wInf v) (f.1 g))
      (fun g₁ g₂ ↦ by rw [f.2.2, map_add, ideleToInfCoind_equiv])
      m₀ (fun h ↦ by
        change fullIdeleProjInf K (wInf v) ((fullIdeleModule K L).ρ (1 : Gal(L/K))⁻¹ (f.1 h.1)) = _
        rw [inv_one, map_one, one_apply_eq_self]
        exact hm₀ h)
  choose mInf hmInf using hex_inf
  let bad : Set (FinPlace K) :=
    {v : FinPlace K | ∃ w : FinPlace L, w.below K = v ∧
      (w.asIdeal.ramificationIdx (𝓞 K) ≠ 1 ∨
        ∃ g : Gal(L/K), Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L) (f.1 g)).val.2 w) ≠ 1)}
  have hfin_bad : bad.Finite := by
    have h1 := finite_ramified_finPlaces K (L := L)
    have h2 : (⋃ g : Gal(L/K), (FinPlace.below K) ''
        {w : FinPlace L | Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L) (f.1 g)).val.2 w) ≠ 1}).Finite :=
      Set.finite_iUnion fun g ↦
        (finite_setOf_valued_val_ne_one
          (Units.map (MonoidHom.snd (InfiniteAdeleRing L) (𝔸f L))
            (Additive.toMul (α := IdeleGroup (𝓞 L) L) (f.1 g)))).image _
    refine (h1.union h2).subset ?_
    rintro v ⟨w, rfl, hram | ⟨g, hg⟩⟩
    · exact Or.inl ⟨w, rfl, hram⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨g, w, hg, rfl⟩)
  have hex_fin (v : FinPlace K) :
      ∃ m : CoindSub (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ,
        (∀ g : Gal(L/K), ideleToFinCoind K (wFin v) (f.1 g) =
          coindAct (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ g m - m) ∧
        (v ∉ bad →
          ∀ g : Gal(L/K), Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ) (m.1 g)).val = 1) := by
    by_cases hv : v ∈ bad
    · let fLoc : Z1 (finCompletionUnitsModule K (wFin v)).ρ :=
        ⟨fun σ ↦ fullIdeleProjFin K (wFin v) (f.1 σ.1), continuous_of_discreteTopology,
          fun σ₁ σ₂ ↦ by
            change fullIdeleProjFin K (wFin v) (f.1 (σ₁.1 * σ₂.1)) = _
            rw [f.2.2, map_add, fullIdeleProjFin_equivariant]⟩
      obtain ⟨m₀, hm₀⟩ := isTrivialH1_finCompletionUnitsModule K (wFin v) fLoc
      obtain ⟨m, hm⟩ := coind_H1_coboundary (finDecompGal K (wFin v))
        (finCompletionUnitsModule K (wFin v)).ρ
        (fun g ↦ ideleToFinCoind K (wFin v) (f.1 g))
        (fun g₁ g₂ ↦ by rw [f.2.2, map_add, ideleToFinCoind_equiv])
        m₀ (fun h ↦ by
          change fullIdeleProjFin K (wFin v) ((fullIdeleModule K L).ρ (1 : Gal(L/K))⁻¹ (f.1 h.1)) = _
          rw [inv_one, map_one, one_apply_eq_self]
          exact hm₀ h)
      exact ⟨m, hm, fun hnv ↦ (hnv hv).elim⟩
    · have hunram : (wFin v).asIdeal.ramificationIdx (𝓞 K) = 1 := by
        by_contra hne; exact hv ⟨wFin v, hwFin v, Or.inl hne⟩
      have hint_all (w : FinPlace L) (hw : w.below K = v) (g : Gal(L/K)) :
          Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L) (f.1 g)).val.2 w) = 1 := by
        by_contra hne; exact hv ⟨w, hw, Or.inr ⟨g, hne⟩⟩
      have hunit_f (g : Gal(L/K)) :
          Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ)
            ((ideleToFinCoind K (wFin v) (f.1 g)).1 1)).val = 1 := by
        change Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L)
          ((fullIdeleModule K L).ρ (1 : Gal(L/K))⁻¹ (f.1 g))).val.2 (wFin v)) = 1
        rw [inv_one, map_one, one_apply_eq_self]
        exact hint_all (wFin v) (hwFin v) g
      let toInt (u : (LocField (wFin v))ˣ) (hu : Valued.v u.val = 1) : (LocInt (wFin v))ˣ :=
        { val := ⟨u.val, hu.le⟩
          inv := ⟨(u⁻¹).val, by change Valued.v (u⁻¹).val ≤ 1; rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]⟩
          val_inv := Subtype.ext u.val_inv
          inv_val := Subtype.ext u.inv_val }
      let fInt : Z1 (finCompletionIntUnitsModule K (wFin v)).ρ :=
        ⟨fun σ ↦ Additive.ofMul (toInt (Additive.toMul (fullIdeleProjFin K (wFin v) (f.1 σ.1)))
            (hint_all (wFin v) (hwFin v) σ.1)),
          continuous_of_discreteTopology,
          fun σ₁ σ₂ ↦ by
            apply (Additive.toMul (α := (LocInt (wFin v))ˣ)).injective
            apply Units.ext; apply Subtype.ext
            have h1 := congrArg (fun z : (finCompletionUnitsModule K (wFin v)).V ↦
              (Additive.toMul (α := (LocField (wFin v))ˣ) z).val)
              (by
                rw [f.2.2, map_add, fullIdeleProjFin_equivariant] :
                  fullIdeleProjFin K (wFin v) (f.1 (σ₁.1 * σ₂.1)) = _)
            exact h1⟩
      obtain ⟨mInt, hmInt⟩ := isTrivialH1_finCompletionIntUnitsModule K hunram fInt
      let m₀ : (finCompletionUnitsModule K (wFin v)).V :=
        Additive.ofMul (Units.map (LocInt (wFin v)).subtype.toMonoidHom
          (Additive.toMul (α := (LocInt (wFin v))ˣ) mInt))
      have hm₀_val : Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ) m₀).val = 1 := by
        let uu := Additive.toMul (α := (LocInt (wFin v))ˣ) mInt
        have hle : Valued.v uu.val.val ≤ 1 := uu.val.2
        have hmul : Valued.v uu.val.val * Valued.v uu.inv.val = 1 := by
          rw [← map_mul, show uu.val.val * uu.inv.val = 1 from congrArg Subtype.val uu.val_inv, map_one]
        have hge : 1 ≤ Valued.v uu.val.val := by
          calc (1 : WithZero (Multiplicative ℤ)) = Valued.v uu.val.val * Valued.v uu.inv.val := hmul.symm
            _ ≤ Valued.v uu.val.val * 1 := by gcongr; exact uu.inv.2
            _ = Valued.v uu.val.val := mul_one _
        exact le_antisymm hle hge
      have hm₀ (h : finDecompGal K (wFin v)) :
          (ideleToFinCoind K (wFin v) (f.1 h.1)).1 1 =
            (finCompletionUnitsModule K (wFin v)).ρ h m₀ - m₀ := by
        change fullIdeleProjFin K (wFin v) ((fullIdeleModule K L).ρ (1 : Gal(L/K))⁻¹ (f.1 h.1)) = _
        rw [inv_one, map_one, one_apply_eq_self]
        apply (Additive.toMul (α := (LocField (wFin v))ˣ)).injective
        apply Units.ext
        have h1 := congrArg (fun z : (finCompletionIntUnitsModule K (wFin v)).V ↦
          (Additive.toMul (α := (LocInt (wFin v))ˣ) z).val.val) (hmInt h)
        exact h1
      have hF_coc (g₁ g₂ : Gal(L/K)) :
          ideleToFinCoind K (wFin v) (f.1 (g₁ * g₂)) =
            ideleToFinCoind K (wFin v) (f.1 g₁) +
              coindAct (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ g₁
                (ideleToFinCoind K (wFin v) (f.1 g₂)) := by
        rw [f.2.2, map_add, ideleToFinCoind_equiv]
      have hm_mem : (fun x : Gal(L/K) ↦ m₀ + (ideleToFinCoind K (wFin v) (f.1 x⁻¹)).1 1) ∈
          CoindSub (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ := fun x h ↦ by
        have h1 := congrArg (fun φ : CoindSub (finDecompGal K (wFin v))
            (finCompletionUnitsModule K (wFin v)).ρ ↦ φ.1 1) (hF_coc h.1⁻¹ x⁻¹)
        rw [Submodule.coe_add, Pi.add_apply] at h1
        have h2 : (coindAct (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ h.1⁻¹
            (ideleToFinCoind K (wFin v) (f.1 x⁻¹))).1 1 =
            (ideleToFinCoind K (wFin v) (f.1 x⁻¹)).1 (1 * h.1) := by
          change (ideleToFinCoind K (wFin v) (f.1 x⁻¹)).1 (h.1⁻¹⁻¹ * 1) = _; simp
        rw [h2, (ideleToFinCoind K (wFin v) (f.1 x⁻¹)).2 1 h] at h1
        have h3 : (ideleToFinCoind K (wFin v) (f.1 (x * h.1)⁻¹)).1 1 =
            (ideleToFinCoind K (wFin v) (f.1 (h.1⁻¹ * x⁻¹))).1 1 := by rw [mul_inv_rev]
        change m₀ + (ideleToFinCoind K (wFin v) (f.1 (x * h.1)⁻¹)).1 1 =
          (finCompletionUnitsModule K (wFin v)).ρ h⁻¹
            (m₀ + (ideleToFinCoind K (wFin v) (f.1 x⁻¹)).1 1)
        rw [h3, h1, show (h.1⁻¹ : Gal(L/K)) = (h⁻¹ : finDecompGal K (wFin v)).1 from rfl,
          hm₀ h⁻¹, map_add]
        abel
      refine ⟨⟨fun x ↦ m₀ + (ideleToFinCoind K (wFin v) (f.1 x⁻¹)).1 1, hm_mem⟩, fun g ↦ ?_,
        fun _ x ↦ ?_⟩
      · apply Subtype.ext; funext x
        have h1 := congrArg (fun φ : CoindSub (finDecompGal K (wFin v))
            (finCompletionUnitsModule K (wFin v)).ρ ↦ φ.1 1) (hF_coc x⁻¹ g)
        rw [Submodule.coe_add, Pi.add_apply] at h1
        have h2 : (coindAct (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ x⁻¹
            (ideleToFinCoind K (wFin v) (f.1 g))).1 1 = (ideleToFinCoind K (wFin v) (f.1 g)).1 x := by
          change (ideleToFinCoind K (wFin v) (f.1 g)).1 (x⁻¹⁻¹ * 1) = _; simp
        rw [h2] at h1
        change (ideleToFinCoind K (wFin v) (f.1 g)).1 x =
          (m₀ + (ideleToFinCoind K (wFin v) (f.1 (g⁻¹ * x)⁻¹)).1 1) -
            (m₀ + (ideleToFinCoind K (wFin v) (f.1 x⁻¹)).1 1)
        rw [mul_inv_rev, inv_inv, h1]
        abel
      · change Valued.v ((Additive.toMul (α := (LocField (wFin v))ˣ) m₀).val *
            (Additive.toMul (α := (LocField (wFin v))ˣ)
              ((ideleToFinCoind K (wFin v) (f.1 x⁻¹)).1 1)).val) = 1
        rw [map_mul, hm₀_val, hunit_f x⁻¹, one_mul]
  choose mFin hmFin_cob hmFin_int using hex_fin
  have hfin_m : ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ g : Gal(L/K), Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ) ((mFin v).1 g)).val = 1 :=
    Filter.eventually_cofinite.2 (hfin_bad.subset fun v hv ↦ by
      by_contra hnv; exact hv (hmFin_int v hnv))
  let M := assembleIdele K wInf hwInf wFin hwFin mInf mFin hfin_m
  refine ⟨M, fun g ↦ eq_of_ideleToCoind_eq K wInf hwInf wFin hwFin (fun v ↦ ?_) (fun v ↦ ?_)⟩
  · rw [map_sub, ideleToInfCoind_equiv, ideleToInfCoind_assembleIdele]
    exact hmInf v g
  · rw [map_sub, ideleToFinCoind_equiv, ideleToFinCoind_assembleIdele]
    exact hmFin_cob v g

/-- **Finite support of local `H²` projections:** for every `α ∈ H²(Gal(L / K), IdeleGroup (𝓞 L) L)`,
only finitely many finite places `w` of `L` have `fullIdeleH2ProjFin K w α ≠ 0`. -/
theorem finite_support_fullIdeleH2ProjFin (α : (fullIdeleModule K L).H2) :
    {w : FinPlace L | fullIdeleH2ProjFin K w α ≠ 0}.Finite := by
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  induction α using QuotientAddGroup.induction_on with | H z =>
  let bad : Set (FinPlace K) :=
    {v : FinPlace K | ∃ w : FinPlace L, w.below K = v ∧
      (w.asIdeal.ramificationIdx (𝓞 K) ≠ 1 ∨
        ∃ p : Gal(L/K) × Gal(L/K),
          Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L) (z.1 p)).val.2 w) ≠ 1)}
  have hfin_bad : bad.Finite := by
    have h1 := finite_ramified_finPlaces K (L := L)
    have h2 : (⋃ p : Gal(L/K) × Gal(L/K), (FinPlace.below K) ''
        {w : FinPlace L | Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L) (z.1 p)).val.2 w) ≠ 1}).Finite :=
      Set.finite_iUnion fun p ↦
        (finite_setOf_valued_val_ne_one
          (Units.map (MonoidHom.snd (InfiniteAdeleRing L) (𝔸f L))
            (Additive.toMul (α := IdeleGroup (𝓞 L) L) (z.1 p)))).image _
    refine (h1.union h2).subset ?_
    rintro v ⟨w, rfl, hram | ⟨p, hp⟩⟩
    · exact Or.inl ⟨w, rfl, hram⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨p, w, hp, rfl⟩)
  have hpre : (FinPlace.below (L := L) K ⁻¹' bad).Finite := by
    have hT := tendsto_place_comap_cofinite (algebraMap K L) hfin_bad.compl_mem_cofinite
    simpa [Filter.mem_cofinite] using hT
  refine hpre.subset fun w hw ↦ ?_
  by_contra hnbad
  apply hw
  have hunram : w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    by_contra hne; exact hnbad ⟨w, rfl, Or.inl hne⟩
  have hint (p : Gal(L/K) × Gal(L/K)) :
      Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L) (z.1 p)).val.2 w) = 1 := by
    by_contra hne; exact hnbad ⟨w, rfl, Or.inr ⟨p, hne⟩⟩
  let toInt (u : (LocField w)ˣ) (hu : Valued.v u.val = 1) : (LocInt w)ˣ :=
    { val := ⟨u.val, hu.le⟩
      inv := ⟨(u⁻¹).val, by change Valued.v (u⁻¹).val ≤ 1; rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]⟩
      val_inv := Subtype.ext u.val_inv
      inv_val := Subtype.ext u.inv_val }
  let zInt : Z2 (finCompletionIntUnitsModule K w).ρ :=
    ⟨fun p ↦ Additive.ofMul (toInt (Additive.toMul (fullIdeleProjFin K w (z.1 (p.1.1, p.2.1))))
        (hint (p.1.1, p.2.1))),
      continuous_of_discreteTopology,
      fun g₁ g₂ g₃ ↦ by
        apply (Additive.toMul (α := (LocInt w)ˣ)).injective
        apply Units.ext; apply Subtype.ext
        have h1 := congrArg (fun x : (finCompletionUnitsModule K w).V ↦
          (Additive.toMul (α := (LocField w)ˣ) x).val)
          (by
            rw [z.2.2, map_add, map_sub, fullIdeleProjFin_equivariant] :
              fullIdeleProjFin K w (z.1 (g₁.1 * g₂.1, g₃.1)) = _)
        exact h1⟩
  have : Subsingleton (finCompletionIntUnitsModule K w).H2 :=
    subsingleton_H2_finCompletionIntUnitsModule K hunram
  have hzero : (Submodule.Quotient.mk zInt : (finCompletionIntUnitsModule K w).H2) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨cInt, -, hcInt⟩ := (Submodule.Quotient.mk_eq_zero _).1 hzero
  let c : finDecompGal K w → (finCompletionUnitsModule K w).V := fun σ ↦
    Additive.ofMul (Units.map (LocInt w).subtype.toMonoidHom
      (Additive.toMul (α := (LocInt w)ˣ) (cInt σ)))
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c, continuous_of_discreteTopology, fun σ₁ σ₂ ↦ by
    apply (Additive.toMul (α := (LocField w)ˣ)).injective
    apply Units.ext
    exact congrArg (fun x : (finCompletionIntUnitsModule K w).V ↦
      (Additive.toMul (α := (LocInt w)ˣ) x).val.val) (hcInt σ₁ σ₂)⟩

/-- **Joint injectivity of local projections on `H²(Gal(L / K), J_L)`:** a class in
`H²(Gal(L / K), IdeleGroup (𝓞 L) L)` is zero if and only if its local projections at all infinite
and finite places of `L` are zero. -/
theorem fullIdeleH2_eq_zero_iff (α : (fullIdeleModule K L).H2) :
    α = 0 ↔
      (∀ w : InfinitePlace L, fullIdeleH2ProjInf K w α = 0) ∧
      (∀ w : FinPlace L, fullIdeleH2ProjFin K w α = 0) := by
  constructor
  · rintro rfl; exact ⟨fun _ ↦ map_zero _, fun _ ↦ map_zero _⟩
  · rintro ⟨hInf, hFin⟩
    classical
    let : Fintype Gal(L/K) := Fintype.ofFinite _
    induction α using QuotientAddGroup.induction_on with | H z =>
    choose wInf hwInf using fun v : InfinitePlace K ↦ exists_infPlace_above K (L := L) v
    choose wFin hwFin using fun v : FinPlace K ↦ FinPlace.comap_surjective (algebraMap K L) v
    -- Infinite orbits: solve `d cInf = z` on each infinite orbit via `coind_H2_coboundary`.
    have hex_inf (v : InfinitePlace K) :
        ∃ c : Gal(L/K) → CoindSub (infDecompGal K (wInf v)) (infCompletionUnitsModule K (wInf v)).ρ,
          ∀ g₁ g₂, ideleToInfCoind K (wInf v) (z.1 (g₁, g₂)) =
            coindAct (infDecompGal K (wInf v)) (infCompletionUnitsModule K (wInf v)).ρ g₁ (c g₂) -
              c (g₁ * g₂) + c g₁ := by
      obtain ⟨c₀, -, hc₀⟩ := (Submodule.Quotient.mk_eq_zero _).1 (hInf (wInf v))
      exact coind_H2_coboundary (infDecompGal K (wInf v)) (infCompletionUnitsModule K (wInf v)).ρ
        (fun p ↦ ideleToInfCoind K (wInf v) (z.1 p))
        (fun g₁ g₂ g₃ ↦ by rw [z.2.2, map_add, map_sub, ideleToInfCoind_equiv])
        c₀ (fun h₁ h₂ ↦ by
          change fullIdeleProjInf K (wInf v) ((fullIdeleModule K L).ρ (1 : Gal(L/K))⁻¹
            (z.1 (h₁.1, h₂.1))) = _
          rw [inv_one, map_one, one_apply_eq_self]
          exact hc₀ h₁ h₂)
    choose cInf hcInf using hex_inf
    -- Finite set `bad` of places of `K` where `L/K` ramifies or `z` is not an integral unit.
    let bad : Set (FinPlace K) :=
      {v : FinPlace K | ∃ w : FinPlace L, w.below K = v ∧
        (w.asIdeal.ramificationIdx (𝓞 K) ≠ 1 ∨
          ∃ p : Gal(L/K) × Gal(L/K),
            Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L) (z.1 p)).val.2 w) ≠ 1)}
    have hfin_bad : bad.Finite := by
      have h1 := finite_ramified_finPlaces K (L := L)
      have h2 : (⋃ p : Gal(L/K) × Gal(L/K), (FinPlace.below K) ''
          {w : FinPlace L | Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L) (z.1 p)).val.2 w) ≠ 1}).Finite :=
        Set.finite_iUnion fun p ↦
          (finite_setOf_valued_val_ne_one
            (Units.map (MonoidHom.snd (InfiniteAdeleRing L) (𝔸f L))
              (Additive.toMul (α := IdeleGroup (𝓞 L) L) (z.1 p)))).image _
      refine (h1.union h2).subset ?_
      rintro v ⟨w, rfl, hram | ⟨p, hp⟩⟩
      · exact Or.inl ⟨w, rfl, hram⟩
      · exact Or.inr (Set.mem_iUnion.2 ⟨p, w, hp, rfl⟩)
    -- Finite orbits: solve `d cFin = z` integrally outside `bad` via `subsingleton_H2_finCompletionIntUnitsModule`!
    have hex_fin (v : FinPlace K) :
        ∃ c : Gal(L/K) → CoindSub (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ,
          (∀ g₁ g₂, ideleToFinCoind K (wFin v) (z.1 (g₁, g₂)) =
            coindAct (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ g₁ (c g₂) -
              c (g₁ * g₂) + c g₁) ∧
          (v ∉ bad → ∀ g x : Gal(L/K),
            Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ) ((c g).1 x)).val = 1) := by
      by_cases hv : v ∈ bad
      · obtain ⟨c₀, -, hc₀⟩ := (Submodule.Quotient.mk_eq_zero _).1 (hFin (wFin v))
        obtain ⟨c, hc⟩ := coind_H2_coboundary (finDecompGal K (wFin v))
          (finCompletionUnitsModule K (wFin v)).ρ
          (fun p ↦ ideleToFinCoind K (wFin v) (z.1 p))
          (fun g₁ g₂ g₃ ↦ by rw [z.2.2, map_add, map_sub, ideleToFinCoind_equiv])
          c₀ (fun h₁ h₂ ↦ by
            change fullIdeleProjFin K (wFin v) ((fullIdeleModule K L).ρ (1 : Gal(L/K))⁻¹
              (z.1 (h₁.1, h₂.1))) = _
            rw [inv_one, map_one, one_apply_eq_self]
            exact hc₀ h₁ h₂)
        exact ⟨c, hc, fun hnv ↦ (hnv hv).elim⟩
      · -- Unramified & integral: solve inside `CoindSub (finDecompGal K (wFin v)) (finCompletionIntUnitsModule K (wFin v)).ρ`!
        have hunram : (wFin v).asIdeal.ramificationIdx (𝓞 K) = 1 := by
          by_contra hne; exact hv ⟨wFin v, hwFin v, Or.inl hne⟩
        have hint_all (w : FinPlace L) (hw : w.below K = v) (p : Gal(L/K) × Gal(L/K)) :
            Valued.v ((Additive.toMul (α := IdeleGroup (𝓞 L) L) (z.1 p)).val.2 w) = 1 := by
          by_contra hne; exact hv ⟨w, hw, Or.inr ⟨p, hne⟩⟩
        have hint_coind (p : Gal(L/K) × Gal(L/K)) (x : Gal(L/K)) :
            Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ)
              ((ideleToFinCoind K (wFin v) (z.1 p)).1 x)).val = 1 := by
          change Valued.v (adeleMap x⁻¹.toRingHom
            (Additive.toMul (α := IdeleGroup (𝓞 L) L) (z.1 p)).val.2 (wFin v)) = 1
          rw [adeleMap_apply x⁻¹.toRingHom rfl,
            v_locMap_eq_of_surjective x⁻¹.toRingHom rfl x⁻¹.surjective]
          refine hint_all (FinPlace.comap x⁻¹.toRingHom (wFin v)) ?_ p
          change FinPlace.comap (algebraMap K L) (FinPlace.comap x⁻¹.toRingHom (wFin v)) = v
          rw [← finPlace_comap_comp']
          have hcomp : x⁻¹.toRingHom.comp (algebraMap K L) = algebraMap K L := by
            ext r; exact x⁻¹.commutes r
          rw [hcomp, hwFin v]
        let toInt (u : (LocField (wFin v))ˣ) (hu : Valued.v u.val = 1) : (LocInt (wFin v))ˣ :=
          { val := ⟨u.val, hu.le⟩
            inv := ⟨(u⁻¹).val, by change Valued.v (u⁻¹).val ≤ 1; rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]⟩
            val_inv := Subtype.ext u.val_inv
            inv_val := Subtype.ext u.inv_val }
        let FInt : Gal(L/K) × Gal(L/K) →
            CoindSub (finDecompGal K (wFin v)) (finCompletionIntUnitsModule K (wFin v)).ρ :=
          fun p ↦ ⟨fun x ↦ Additive.ofMul (toInt (Additive.toMul ((ideleToFinCoind K (wFin v) (z.1 p)).1 x))
            (hint_coind p x)), fun x h ↦ by
              apply (Additive.toMul (α := (LocInt (wFin v))ˣ)).injective
              apply Units.ext; apply Subtype.ext
              exact congrArg (fun y : (finCompletionUnitsModule K (wFin v)).V ↦
                (Additive.toMul (α := (LocField (wFin v))ˣ) y).val)
                ((ideleToFinCoind K (wFin v) (z.1 p)).2 x h)⟩
        let zInt : Z2 (finCompletionIntUnitsModule K (wFin v)).ρ :=
          ⟨fun p ↦ (FInt (p.1.1, p.2.1)).1 1, continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦ by
            apply (Additive.toMul (α := (LocInt (wFin v))ˣ)).injective
            apply Units.ext; apply Subtype.ext
            have h1 := congrArg (fun y : (finCompletionUnitsModule K (wFin v)).V ↦
              (Additive.toMul (α := (LocField (wFin v))ˣ) y).val)
              (by
                have hc := congrArg (fun φ : CoindSub (finDecompGal K (wFin v))
                    (finCompletionUnitsModule K (wFin v)).ρ ↦ φ.1 1)
                  (by rw [z.2.2, map_add, map_sub, ideleToFinCoind_equiv] :
                    ideleToFinCoind K (wFin v) (z.1 (g₁.1 * g₂.1, g₃.1)) =
                      ideleToFinCoind K (wFin v) (z.1 (g₁.1, g₂.1 * g₃.1)) -
                      ideleToFinCoind K (wFin v) (z.1 (g₁.1, g₂.1)) +
                      coindAct (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ g₁.1
                        (ideleToFinCoind K (wFin v) (z.1 (g₂.1, g₃.1))))
                have h2 : (coindAct (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ g₁.1
                    (ideleToFinCoind K (wFin v) (z.1 (g₂.1, g₃.1)))).1 1 =
                    (finCompletionUnitsModule K (wFin v)).ρ g₁
                      ((ideleToFinCoind K (wFin v) (z.1 (g₂.1, g₃.1))).1 1) := by
                  have heq : (coindAct (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ g₁.1
                      (ideleToFinCoind K (wFin v) (z.1 (g₂.1, g₃.1)))).1 1 =
                      (ideleToFinCoind K (wFin v) (z.1 (g₂.1, g₃.1))).1 (1 * (g₁⁻¹ : finDecompGal K (wFin v)).1) := by
                    change (ideleToFinCoind K (wFin v) (z.1 (g₂.1, g₃.1))).1 (g₁.1⁻¹ * 1) = _
                    simp
                  rw [heq, (ideleToFinCoind K (wFin v) (z.1 (g₂.1, g₃.1))).2 1 g₁⁻¹, inv_inv]
                  rfl
                simpa [h2] using hc)
            exact h1⟩
        have : Subsingleton (finCompletionIntUnitsModule K (wFin v)).H2 :=
          subsingleton_H2_finCompletionIntUnitsModule K hunram
        have hz0 : (Submodule.Quotient.mk zInt : (finCompletionIntUnitsModule K (wFin v)).H2) = 0 :=
          Subsingleton.elim _ _
        obtain ⟨c₀Int, -, hc₀Int⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz0
        obtain ⟨cInt, hcInt⟩ := coind_H2_coboundary (finDecompGal K (wFin v))
          (finCompletionIntUnitsModule K (wFin v)).ρ FInt
          (fun g₁ g₂ g₃ ↦ Subtype.ext <| funext fun x ↦ by
            apply (Additive.toMul (α := (LocInt (wFin v))ˣ)).injective
            apply Units.ext; apply Subtype.ext
            exact congrArg (fun φ : CoindSub (finDecompGal K (wFin v))
                (finCompletionUnitsModule K (wFin v)).ρ ↦
                (Additive.toMul (α := (LocField (wFin v))ˣ) (φ.1 x)).val)
              (by rw [z.2.2, map_add, map_sub, ideleToFinCoind_equiv] :
                ideleToFinCoind K (wFin v) (z.1 (g₁ * g₂, g₃)) = _))
          c₀Int hc₀Int
        let liftInt : CoindSub (finDecompGal K (wFin v)) (finCompletionIntUnitsModule K (wFin v)).ρ →
            CoindSub (finDecompGal K (wFin v)) (finCompletionUnitsModule K (wFin v)).ρ :=
          fun φ ↦ ⟨fun x ↦ Additive.ofMul (Units.map (LocInt (wFin v)).subtype.toMonoidHom
            (Additive.toMul (α := (LocInt (wFin v))ˣ) (φ.1 x))), fun x h ↦ by
              apply (Additive.toMul (α := (LocField (wFin v))ˣ)).injective
              apply Units.ext
              exact congrArg (fun y : (finCompletionIntUnitsModule K (wFin v)).V ↦
                (Additive.toMul (α := (LocInt (wFin v))ˣ) y).val.val) (φ.2 x h)⟩
        refine ⟨fun g ↦ liftInt (cInt g), fun g₁ g₂ ↦ ?_, fun _ g x ↦ ?_⟩
        · apply Subtype.ext; funext x
          apply (Additive.toMul (α := (LocField (wFin v))ˣ)).injective
          apply Units.ext
          exact congrArg (fun φ : CoindSub (finDecompGal K (wFin v))
              (finCompletionIntUnitsModule K (wFin v)).ρ ↦
              (Additive.toMul (α := (LocInt (wFin v))ˣ) (φ.1 x)).val.val) (hcInt g₁ g₂)
        · let uu := Additive.toMul (α := (LocInt (wFin v))ˣ) ((cInt g).1 x)
          change Valued.v uu.val.val = 1
          have hle : Valued.v uu.val.val ≤ 1 := uu.val.2
          have hmul : Valued.v uu.val.val * Valued.v uu.inv.val = 1 := by
            rw [← map_mul, show uu.val.val * uu.inv.val = 1 from congrArg Subtype.val uu.val_inv, map_one]
          have hge : 1 ≤ Valued.v uu.val.val := by
            calc (1 : WithZero (Multiplicative ℤ)) = Valued.v uu.val.val * Valued.v uu.inv.val := hmul.symm
              _ ≤ Valued.v uu.val.val * 1 := by gcongr; exact uu.inv.2
              _ = Valued.v uu.val.val := mul_one _
          exact le_antisymm hle hge
    choose cFin hcFin_cob hcFin_int using hex_fin
    have hfin_c (g : Gal(L/K)) : ∀ᶠ v : FinPlace K in Filter.cofinite,
        ∀ x : Gal(L/K), Valued.v (Additive.toMul (α := (LocField (wFin v))ˣ) ((cFin v g).1 x)).val = 1 :=
      Filter.eventually_cofinite.2 (hfin_bad.subset fun v hv ↦ by
        by_contra hnv; exact hv (hcFin_int v hnv g))
    let C : Gal(L/K) → (fullIdeleModule K L).V := fun g ↦
      assembleIdele K wInf hwInf wFin hwFin (fun v ↦ cInf v g) (fun v ↦ cFin v g) (hfin_c g)
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨C, continuous_of_discreteTopology, fun g₁ g₂ ↦
      eq_of_ideleToCoind_eq K wInf hwInf wFin hwFin (fun v ↦ ?_) (fun v ↦ ?_)⟩
    · rw [map_add, map_sub, ideleToInfCoind_equiv,
        ideleToInfCoind_assembleIdele, ideleToInfCoind_assembleIdele, ideleToInfCoind_assembleIdele]
      exact hcInf v g₁ g₂
    · rw [map_add, map_sub, ideleToFinCoind_equiv,
        ideleToFinCoind_assembleIdele, ideleToFinCoind_assembleIdele, ideleToFinCoind_assembleIdele]
      exact hcFin_cob v g₁ g₂

end IdeleShapiro

/-! ### Inner conjugation on `H²` and the global sum-of-invariants map `fullIdeleSumInv` -/

section GlobalSumInv

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- Inner conjugation `(g ↦ τ⁻¹ * g * τ, m ↦ ρ τ m)` acts as the identity on `H²(G, V)`. -/
private lemma pairMapH2_inner_conj_eq {G V : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    (ρ : Representation ℤ G V) (τ : G) (α : New.H2 ρ) :
    let conjG : G →ₜ* G :=
      { toFun := fun g ↦ τ⁻¹ * g * τ
        map_one' := by simp
        map_mul' := fun _ _ ↦ by group
        continuous_toFun := continuous_of_discreteTopology }
    pairMapH2 (ρ := ρ) (ρ' := ρ) conjG (ρ τ)
      (fun g m ↦ by
        change ρ τ (ρ (τ⁻¹ * g * τ) m) = ρ g (ρ τ m)
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
        congr 2; group) α = α := by
  intro conjG
  induction α using Submodule.Quotient.induction_on with | H z =>
  rw [← sub_eq_zero]
  apply (Submodule.Quotient.mk_eq_zero _).2
  let c : G → V := fun g ↦ z.1 (τ, τ⁻¹ * g * τ) - z.1 (g, τ)
  refine ⟨c, continuous_of_discreteTopology, fun g₁ g₂ ↦ ?_⟩
  change ρ τ (z.1 (τ⁻¹ * g₁ * τ, τ⁻¹ * g₂ * τ)) - z.1 (g₁, g₂) =
    ρ g₁ (c g₂) - c (g₁ * g₂) + c g₁
  have h1 := z.2.2 g₁ g₂ τ
  have h2 := z.2.2 g₁ τ (τ⁻¹ * g₂ * τ)
  have h3 := z.2.2 τ (τ⁻¹ * g₁ * τ) (τ⁻¹ * g₂ * τ)
  have hmul1 : τ * (τ⁻¹ * g₂ * τ) = g₂ * τ := by group
  have hmul2 : τ * (τ⁻¹ * g₁ * τ) = g₁ * τ := by group
  have hmul3 : (τ⁻¹ * g₁ * τ) * (τ⁻¹ * g₂ * τ) = τ⁻¹ * (g₁ * g₂) * τ := by group
  rw [hmul1] at h2
  rw [hmul2, hmul3] at h3
  dsimp only [c]
  rw [map_sub]
  have hA : ρ τ (z.1 (τ⁻¹ * g₁ * τ, τ⁻¹ * g₂ * τ)) =
      z.1 (g₁ * τ, τ⁻¹ * g₂ * τ) - z.1 (τ, τ⁻¹ * (g₁ * g₂) * τ) + z.1 (τ, τ⁻¹ * g₁ * τ) := by
    rw [h3]; abel
  have hB : z.1 (g₁, g₂) = z.1 (g₁, g₂ * τ) + ρ g₁ (z.1 (g₂, τ)) - z.1 (g₁ * g₂, τ) := by
    rw [h1]; abel
  rw [hA, h2, hB]
  abel

/-- For any two infinite places `w₁, w₂` of `L` above the same infinite place of `K`, the local
archimedean invariants of `fullIdeleH2ProjInf K w₁ α` and `fullIdeleH2ProjInf K w₂ α` coincide. -/
theorem localInfInv_fullIdeleH2ProjInf_eq {w₁ w₂ : InfinitePlace L}
    (h : w₁.comap (algebraMap K L) = w₂.comap (algebraMap K L))
    (α : (fullIdeleModule K L).H2) :
    localInfInv K w₁ (fullIdeleH2ProjInf K w₁ α) =
      localInfInv K w₂ (fullIdeleH2ProjInf K w₂ α) := by
  obtain ⟨τ, rfl⟩ := exists_infPlace_comap_eq K h
  rw [← localInfInv_conj K τ w₁ (fullIdeleH2ProjInf K (w₁.comap τ.toRingHom) α)]
  congr 1
  conv_lhs => rw [← pairMapH2_inner_conj_eq (fullIdeleModule K L).ρ τ α]
  induction α using QuotientAddGroup.induction_on with | H z =>
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext ⟨g₁, g₂⟩
  apply (Additive.toMul (α := w₁.Completionˣ)).injective
  apply Units.ext
  rfl

/-- For any two finite places `w₁, w₂` of `L` above the same finite place of `K`, the local
finite invariants of `fullIdeleH2ProjFin K w₁ α` and `fullIdeleH2ProjFin K w₂ α` coincide. -/
theorem localFinInv_fullIdeleH2ProjFin_eq {w₁ w₂ : FinPlace L}
    (h : w₁.below K = w₂.below K)
    (α : (fullIdeleModule K L).H2) :
    localFinInv K w₁ (fullIdeleH2ProjFin K w₁ α) =
      localFinInv K w₂ (fullIdeleH2ProjFin K w₂ α) := by
  obtain ⟨τ, rfl⟩ := exists_finPlace_comap_eq K h
  rw [← localFinInv_conj K τ w₁ (fullIdeleH2ProjFin K (FinPlace.comap τ.toRingHom w₁) α)]
  congr 1
  conv_lhs => rw [← pairMapH2_inner_conj_eq (fullIdeleModule K L).ρ τ α]
  induction α using QuotientAddGroup.induction_on with | H z =>
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext ⟨g₁, g₂⟩
  apply (Additive.toMul (α := (LocField w₁)ˣ)).injective
  apply Units.ext
  change adeleMap τ.toRingHom (Additive.toMul (α := IdeleGroup (𝓞 L) L)
      (z.1 (τ⁻¹ * g₁.1 * τ, τ⁻¹ * g₂.1 * τ))).val.2 w₁ =
    locMap τ.toRingHom rfl ((Additive.toMul (α := IdeleGroup (𝓞 L) L)
      (z.1 (τ⁻¹ * g₁.1 * τ, τ⁻¹ * g₂.1 * τ))).val.2 (FinPlace.comap τ.toRingHom w₁))
  exact adeleMap_apply τ.toRingHom rfl _

/-- Local archimedean invariant at a base infinite place `v : InfinitePlace K`. -/
def baseInfInv (v : InfinitePlace K) (α : (fullIdeleModule K L).H2) : QZ :=
  let w := Classical.choose (exists_infPlace_above K (L := L) v)
  localInfInv K w (fullIdeleH2ProjInf K w α)

/-- Local finite invariant at a base finite place `v : FinPlace K`. -/
def baseFinInv (v : FinPlace K) (α : (fullIdeleModule K L).H2) : QZ :=
  let w := Classical.choose (FinPlace.comap_surjective (algebraMap K L) v)
  localFinInv K w (fullIdeleH2ProjFin K w α)

lemma baseInfInv_eq_of_comap {v : InfinitePlace K} {w : InfinitePlace L}
    (hw : w.comap (algebraMap K L) = v) (α : (fullIdeleModule K L).H2) :
    baseInfInv K v α = localInfInv K w (fullIdeleH2ProjInf K w α) :=
  localInfInv_fullIdeleH2ProjInf_eq K
    ((Classical.choose_spec (exists_infPlace_above K (L := L) v)).trans hw.symm) α

lemma baseFinInv_eq_of_below {v : FinPlace K} {w : FinPlace L}
    (hw : w.below K = v) (α : (fullIdeleModule K L).H2) :
    baseFinInv K v α = localFinInv K w (fullIdeleH2ProjFin K w α) :=
  localFinInv_fullIdeleH2ProjFin_eq K
    ((Classical.choose_spec (FinPlace.comap_surjective (algebraMap K L) v)).trans hw.symm) α

lemma finite_support_baseFinInv (α : (fullIdeleModule K L).H2) :
    (Function.support fun v : FinPlace K ↦ baseFinInv K v α).Finite := by
  have hL := finite_support_fullIdeleH2ProjFin K α
  refine (hL.image (FinPlace.below K)).subset ?_
  intro v hv
  let w := Classical.choose (FinPlace.comap_surjective (algebraMap K L) v)
  have hw : w.below K = v := Classical.choose_spec (FinPlace.comap_surjective (algebraMap K L) v)
  refine ⟨w, fun h0 ↦ hv ?_, hw⟩
  change localFinInv K w (fullIdeleH2ProjFin K w α) = 0
  rw [h0, map_zero]

/-- **Global sum-of-local-invariants homomorphism**
`fullIdeleSumInv K L : H²(Gal(L / K), IdeleGroup (𝓞 L) L) →+ ℚ/ℤ`, summing `baseInfInv K v` over
all infinite places `v` of `K` and `baseFinInv K v` over all finite places `v` of `K`. -/
def fullIdeleSumInv (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (fullIdeleModule K L).H2 →+ QZ where
  toFun α := (∑ v : InfinitePlace K, baseInfInv K v α) + ∑ᶠ v : FinPlace K, baseFinInv K v α
  map_zero' := by
    have h1 : ∀ v : InfinitePlace K, baseInfInv K (L := L) v 0 = 0 := fun v ↦ by
      simp [baseInfInv]
    have h2 : ∀ v : FinPlace K, baseFinInv K (L := L) v 0 = 0 := fun v ↦ by
      simp [baseFinInv]
    simp [h1, h2]
  map_add' α β := by
    have h1 : ∀ v : InfinitePlace K, baseInfInv K v (α + β) = baseInfInv K v α + baseInfInv K v β :=
      fun v ↦ by simp [baseInfInv]
    have h2 : ∀ v : FinPlace K, baseFinInv K v (α + β) = baseFinInv K v α + baseFinInv K v β :=
      fun v ↦ by simp [baseFinInv]
    simp_rw [h1, h2, Finset.sum_add_distrib]
    rw [finsum_add_distrib (finite_support_baseFinInv K α) (finite_support_baseFinInv K β)]
    abel

/-- Single-place evaluation of `fullIdeleSumInv` at a finite place `w` when `w` is the unique
place of `L` above `w.below K` (e.g. over the decomposition field `L^{G_w}`). -/
theorem fullIdeleSumInv_finPlaceToIdele {w : FinPlace L}
    (hfull : finDecompGal K w = ⊤)
    (β : (finCompletionUnitsModule K w).H2) :
    let eG : Gal(L/K) →ₜ* finDecompGal K w :=
      { toFun := fun g ↦ ⟨g, hfull.symm ▸ Subgroup.mem_top g⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_of_discreteTopology }
    fullIdeleSumInv K L
        (pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ) (ρ' := (fullIdeleModule K L).ρ)
          eG (finPlaceToIdele K w)
          (fun g x ↦ finPlaceToIdele_equivariant K w ⟨g, hfull.symm ▸ Subgroup.mem_top g⟩ x) β) =
      localFinInv K w β := by
  intro eG
  set α : (fullIdeleModule K L).H2 :=
    pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ) (ρ' := (fullIdeleModule K L).ρ)
      eG (finPlaceToIdele K w)
      (fun g x ↦ finPlaceToIdele_equivariant K w ⟨g, hfull.symm ▸ Subgroup.mem_top g⟩ x) β
  have hinf0 (v : InfinitePlace K) : baseInfInv K v α = 0 := by
    let u := Classical.choose (exists_infPlace_above K (L := L) v)
    change localInfInv K u (fullIdeleH2ProjInf K u α) = 0
    have h0 : fullIdeleH2ProjInf K u α = 0 := by
      induction β using QuotientAddGroup.induction_on with | H z =>
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨0, continuous_const, fun g₁ g₂ ↦ ?_⟩
      change fullIdeleProjInf K u (finPlaceToIdele K w (z.1 (eG g₁.1, eG g₂.1))) =
        (infCompletionUnitsModule K u).ρ g₁ 0 - 0 + 0
      have h1 : fullIdeleProjInf K u (finPlaceToIdele K w (z.1 (eG g₁.1, eG g₂.1))) = 0 := by
        apply (Additive.toMul (α := u.Completionˣ)).injective
        apply Units.ext; rfl
      rw [h1]; simp
    rw [h0, map_zero]
  have hfin_ne (v : FinPlace K) (hv : v ≠ w.below K) : baseFinInv K v α = 0 := by
    let u := Classical.choose (FinPlace.comap_surjective (algebraMap K L) v)
    have hu : u.below K = v := Classical.choose_spec (FinPlace.comap_surjective (algebraMap K L) v)
    have huw : u ≠ w := fun heq ↦ hv (hu.symm.trans (heq ▸ rfl))
    change localFinInv K u (fullIdeleH2ProjFin K u α) = 0
    have h0 : fullIdeleH2ProjFin K u α = 0 := by
      induction β using QuotientAddGroup.induction_on with | H z =>
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨0, continuous_const, fun g₁ g₂ ↦ ?_⟩
      change fullIdeleProjFin K u (finPlaceToIdele K w (z.1 (eG g₁.1, eG g₂.1))) =
        (finCompletionUnitsModule K u).ρ g₁ 0 - 0 + 0
      have h1 : fullIdeleProjFin K u (finPlaceToIdele K w (z.1 (eG g₁.1, eG g₂.1))) = 0 := by
        apply (Additive.toMul (α := (LocField u)ˣ)).injective
        apply Units.ext
        exact locIdele_apply_of_ne huw _
      rw [h1]; simp
    rw [h0, map_zero]
  have hfin_eq : baseFinInv K (w.below K) α = localFinInv K w β := by
    rw [baseFinInv_eq_of_below K (w := w) rfl α]
    congr 1
    induction β using QuotientAddGroup.induction_on with | H z =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    funext ⟨g₁, g₂⟩
    apply (Additive.toMul (α := (LocField w)ˣ)).injective
    apply Units.ext
    change (locIdele w (Additive.toMul (α := (LocField w)ˣ) (z.1 (g₁, g₂)))).val w = _
    exact locIdele_apply_self w _
  change (∑ v : InfinitePlace K, baseInfInv K v α) + ∑ᶠ v : FinPlace K, baseFinInv K v α = _
  rw [Finset.sum_eq_zero (fun v _ ↦ hinf0 v), zero_add, finsum_eq_single _ (w.below K) hfin_ne]
  exact hfin_eq

/-- Single-place evaluation of `fullIdeleSumInv` at an infinite place `w` when `w` is the unique
place of `L` above `w.comap (algebraMap K L)` (e.g. over the decomposition field `L^{G_w}`). -/
theorem fullIdeleSumInv_infPlaceToIdele {w : InfinitePlace L}
    (hfull : infDecompGal K w = ⊤)
    (β : (infCompletionUnitsModule K w).H2) :
    let eG : Gal(L/K) →ₜ* infDecompGal K w :=
      { toFun := fun g ↦ ⟨g, hfull.symm ▸ Subgroup.mem_top g⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_of_discreteTopology }
    fullIdeleSumInv K L
        (pairMapH2 (ρ := (infCompletionUnitsModule K w).ρ) (ρ' := (fullIdeleModule K L).ρ)
          eG (infPlaceToIdele K w)
          (fun g x ↦ infPlaceToIdele_equivariant K w ⟨g, hfull.symm ▸ Subgroup.mem_top g⟩ x) β) =
      localInfInv K w β := by
  intro eG
  set α : (fullIdeleModule K L).H2 :=
    pairMapH2 (ρ := (infCompletionUnitsModule K w).ρ) (ρ' := (fullIdeleModule K L).ρ)
      eG (infPlaceToIdele K w)
      (fun g x ↦ infPlaceToIdele_equivariant K w ⟨g, hfull.symm ▸ Subgroup.mem_top g⟩ x) β
  have hfin0 (v : FinPlace K) : baseFinInv K v α = 0 := by
    let u := Classical.choose (FinPlace.comap_surjective (algebraMap K L) v)
    change localFinInv K u (fullIdeleH2ProjFin K u α) = 0
    have h0 : fullIdeleH2ProjFin K u α = 0 := by
      induction β using QuotientAddGroup.induction_on with | H z =>
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨0, continuous_const, fun g₁ g₂ ↦ ?_⟩
      change fullIdeleProjFin K u (infPlaceToIdele K w (z.1 (eG g₁.1, eG g₂.1))) =
        (finCompletionUnitsModule K u).ρ g₁ 0 - 0 + 0
      have h1 : fullIdeleProjFin K u (infPlaceToIdele K w (z.1 (eG g₁.1, eG g₂.1))) = 0 := by
        apply (Additive.toMul (α := (LocField u)ˣ)).injective
        apply Units.ext; rfl
      rw [h1]; simp
    rw [h0, map_zero]
  have hinf_ne (v : InfinitePlace K) (hv : v ≠ w.comap (algebraMap K L)) : baseInfInv K v α = 0 := by
    let u := Classical.choose (exists_infPlace_above K (L := L) v)
    have hu : u.comap (algebraMap K L) = v := Classical.choose_spec (exists_infPlace_above K (L := L) v)
    have huw : u ≠ w := fun heq ↦ hv (hu.symm.trans (heq ▸ rfl))
    change localInfInv K u (fullIdeleH2ProjInf K u α) = 0
    have h0 : fullIdeleH2ProjInf K u α = 0 := by
      induction β using QuotientAddGroup.induction_on with | H z =>
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨0, continuous_const, fun g₁ g₂ ↦ ?_⟩
      change fullIdeleProjInf K u (infPlaceToIdele K w (z.1 (eG g₁.1, eG g₂.1))) =
        (infCompletionUnitsModule K u).ρ g₁ 0 - 0 + 0
      have h1 : fullIdeleProjInf K u (infPlaceToIdele K w (z.1 (eG g₁.1, eG g₂.1))) = 0 := by
        classical
        apply (Additive.toMul (α := u.Completionˣ)).injective
        apply Units.ext
        exact Pi.mulSingle_eq_of_ne (M := InfinitePlace.Completion) huw _
      rw [h1]; simp
    rw [h0, map_zero]
  have hinf_eq : baseInfInv K (w.comap (algebraMap K L)) α = localInfInv K w β := by
    rw [baseInfInv_eq_of_comap K (w := w) rfl α]
    congr 1
    induction β using QuotientAddGroup.induction_on with | H z =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    funext ⟨g₁, g₂⟩
    classical
    apply (Additive.toMul (α := w.Completionˣ)).injective
    apply Units.ext
    exact Pi.mulSingle_eq_same (M := InfinitePlace.Completion) w _
  change (∑ v : InfinitePlace K, baseInfInv K v α) + ∑ᶠ v : FinPlace K, baseFinInv K v α = _
  rw [finsum_eq_zero_of_forall_eq_zero hfin0, add_zero,
    Finset.sum_eq_single (w.comap (algebraMap K L)) (fun v _ hv ↦ hinf_ne v hv)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  exact hinf_eq

/-- Canonical restriction `Gal(L / M) →ₜ* Gal(L / K)` for a tower `K ⊆ M ⊆ L`. -/
def galTowerIncl (K M L : Type) [Field K] [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] :
    Gal(L/M) →ₜ* Gal(L/K) where
  toFun σ := σ.restrictScalars K
  map_one' := AlgEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ rfl
  continuous_toFun := continuous_of_discreteTopology

/-- **Tower restriction compatibility for `fullIdeleSumInv`:** for any tower `K ⊆ M ⊆ L` with
`L / K` and `L / M` Galois, restricting a class in `H²(Gal(L / K), J_L)` to `Gal(L / M)`
multiplies its sum of invariants by `[M : K]`. -/
theorem fullIdeleSumInv_res_tower (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K L] [IsGalois M L] (α : (fullIdeleModule K L).H2) :
    fullIdeleSumInv M L
        (pairMapH2 (ρ := (fullIdeleModule K L).ρ) (ρ' := (fullIdeleModule M L).ρ)
          (galTowerIncl K M L) LinearMap.id (fun _ _ ↦ rfl) α) =
      Module.finrank K M • fullIdeleSumInv K L α := by
  classical
  set αM : (fullIdeleModule M L).H2 :=
    pairMapH2 (ρ := (fullIdeleModule K L).ρ) (ρ' := (fullIdeleModule M L).ρ)
      (galTowerIncl K M L) LinearMap.id (fun _ _ ↦ rfl) α
  have hfiber_fin (v : FinPlace K) : {u : FinPlace M | u.below K = v}.Finite := by
    have hT : (FinPlace.comap (algebraMap K M) ⁻¹' {v}).Finite := by
      simpa [Filter.mem_cofinite] using
        tendsto_place_comap_cofinite (algebraMap K M) (Set.finite_singleton v).compl_mem_cofinite
    exact hT
  have hfin_fiber (v : FinPlace K) :
      ∑ᶠ u ∈ {u : FinPlace M | u.below K = v}, baseFinInv M u αM =
        Module.finrank K M • baseFinInv K v α := by
    have hterm (u : FinPlace M) (hu : u.below K = v) :
        baseFinInv M u αM =
          (u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K)) • baseFinInv K v α := by
      obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap M L) u
      have hwK : w.below K = v := by
        rw [← hu, ← hw]
        change FinPlace.comap (algebraMap K L) w = FinPlace.comap (algebraMap K M) (FinPlace.comap (algebraMap M L) w)
        rw [← finPlace_comap_comp']
        congr 1; ext x; exact IsScalarTower.algebraMap_apply K M L x
      rw [baseFinInv_eq_of_below M hw αM, baseFinInv_eq_of_below K hwK α]
      have hproj : fullIdeleH2ProjFin M w αM =
          pairMapH2 (ρ := (finCompletionUnitsModule K w).ρ) (ρ' := (finCompletionUnitsModule M w).ρ)
            (finDecompGalTowerIncl K M w) LinearMap.id (fun _ _ ↦ rfl)
            (fullIdeleH2ProjFin K w α) := by
        induction α using QuotientAddGroup.induction_on with | H z => rfl
      rw [hproj, localFinInv_res_tower K M w]
      have hw' : w.below M = u := hw
      rw [hw']
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfiber_fin v)]
    have hsum_eq : ∑ u ∈ (hfiber_fin v).toFinset, baseFinInv M u αM =
        (∑ u ∈ (hfiber_fin v).toFinset, u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K)) •
          baseFinInv K v α := by
      calc ∑ u ∈ (hfiber_fin v).toFinset, baseFinInv M u αM
          = ∑ u ∈ (hfiber_fin v).toFinset,
              ((u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℤ) •
                baseFinInv K v α := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [natCast_zsmul]
            exact hterm u ((hfiber_fin v).mem_toFinset.1 hu)
        _ = (∑ u ∈ (hfiber_fin v).toFinset,
              ((u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℤ)) •
              baseFinInv K v α := (Finset.sum_smul ..).symm
        _ = (∑ u ∈ (hfiber_fin v).toFinset,
              u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K)) •
              baseFinInv K v α := by
            rw [← Nat.cast_sum, natCast_zsmul]
    rw [hsum_eq]
    congr 1
    have := v.isPrime
    rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 M) M,
      ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 M)]
    have hbij : ∑ u ∈ (hfiber_fin v).toFinset, u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K) =
        ∑ P : Ideal.primesOver v.asIdeal (𝓞 M),
          P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) := by
      let toU (P : Ideal.primesOver v.asIdeal (𝓞 M)) : FinPlace M :=
        ⟨P.1, P.2.1, fun hbot ↦ v.ne_bot (by
          have hlo : v.asIdeal = P.1.comap (algebraMap (𝓞 K) (𝓞 M)) := P.2.2.over
          rw [hlo, hbot]
          exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)))⟩
      symm
      refine Finset.sum_nbij toU ?_ ?_ ?_ ?_
      · intro P _
        rw [(hfiber_fin v).mem_toFinset]
        exact HeightOneSpectrum.ext P.2.2.over.symm
      · intro P₁ _ P₂ _ h
        exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
      · intro u hu
        have hu' : u.below K = v := (hfiber_fin v).mem_toFinset.1 hu
        exact ⟨⟨u.asIdeal, u.isPrime, ⟨congrArg HeightOneSpectrum.asIdeal hu'.symm⟩⟩,
          Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
      · intro _ _; rfl
    exact hbij
  have hinf_fiber (v : InfinitePlace K) :
      ∑ u ∈ Finset.univ.filter (fun u : InfinitePlace M ↦ u.comap (algebraMap K M) = v),
          baseInfInv M u αM =
        Module.finrank K M • baseInfInv K v α := by
    have hterm (u : InfinitePlace M) (hu : u.comap (algebraMap K M) = v) :
        baseInfInv M u αM =
          (if u.IsComplex ∧ v.IsReal then 2 else 1) • baseInfInv K v α := by
      obtain ⟨w, hw⟩ := exists_infPlace_above M (L := L) u
      have hwK : w.comap (algebraMap K L) = v := by
        rw [← hu, ← hw, ← InfinitePlace.comap_comp]
        congr 1; ext x; exact IsScalarTower.algebraMap_apply K M L x
      rw [baseInfInv_eq_of_comap M hw αM, baseInfInv_eq_of_comap K hwK α]
      have hproj : fullIdeleH2ProjInf M w αM =
          pairMapH2 (ρ := (infCompletionUnitsModule K w).ρ) (ρ' := (infCompletionUnitsModule M w).ρ)
            (infDecompGalTowerIncl K M w) LinearMap.id (fun _ _ ↦ rfl)
            (fullIdeleH2ProjInf K w α) := by
        induction α using QuotientAddGroup.induction_on with | H z => rfl
      rw [hproj, localInfInv_res_tower K M w, hw, hwK]
    have hsum_eq :
        ∑ u ∈ Finset.univ.filter (fun u : InfinitePlace M ↦ u.comap (algebraMap K M) = v),
            baseInfInv M u αM =
        (∑ u ∈ Finset.univ.filter (fun u : InfinitePlace M ↦ u.comap (algebraMap K M) = v),
            if u.IsComplex ∧ v.IsReal then 2 else 1) • baseInfInv K v α := by
      calc ∑ u ∈ Finset.univ.filter (fun u : InfinitePlace M ↦ u.comap (algebraMap K M) = v),
              baseInfInv M u αM
          = ∑ u ∈ Finset.univ.filter (fun u : InfinitePlace M ↦ u.comap (algebraMap K M) = v),
              ((if u.IsComplex ∧ v.IsReal then 2 else 1 : ℕ) : ℤ) • baseInfInv K v α := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [natCast_zsmul]
            exact hterm u (Finset.mem_filter.1 hu).2
        _ = (∑ u ∈ Finset.univ.filter (fun u : InfinitePlace M ↦ u.comap (algebraMap K M) = v),
              ((if u.IsComplex ∧ v.IsReal then 2 else 1 : ℕ) : ℤ)) • baseInfInv K v α :=
            (Finset.sum_smul ..).symm
        _ = (∑ u ∈ Finset.univ.filter (fun u : InfinitePlace M ↦ u.comap (algebraMap K M) = v),
              if u.IsComplex ∧ v.IsReal then 2 else 1) • baseInfInv K v α := by
            rw [← Nat.cast_sum, natCast_zsmul]
    rw [hsum_eq]
    congr 1
    let : Algebra K ℂ := v.embedding.toAlgebra
    have hcard_alg : (Finset.univ : Finset (M →ₐ[K] ℂ)).card = Module.finrank K M := by
      rw [Finset.card_univ]; exact AlgHom.card K M ℂ
    rw [← hcard_alg]
    let toPlace : (M →ₐ[K] ℂ) → InfinitePlace M := fun φ ↦ InfinitePlace.mk φ.toRingHom
    have hmaps : ∀ φ ∈ (Finset.univ : Finset (M →ₐ[K] ℂ)),
        toPlace φ ∈ Finset.univ.filter (fun u : InfinitePlace M ↦ u.comap (algebraMap K M) = v) := by
      intro φ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (InfinitePlace.mk φ.toRingHom).comap (algebraMap K M) = v
      rw [InfinitePlace.comap_mk, show φ.toRingHom.comp (algebraMap K M) = v.embedding from
        φ.comp_algebraMap, InfinitePlace.mk_embedding]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huv : u.comap (algebraMap K M) = v := (Finset.mem_filter.1 hu).2
    have hex_emb : ∃ φ₀ : M →ₐ[K] ℂ, toPlace φ₀ = u := by
      have hmk : InfinitePlace.mk (u.embedding.comp (algebraMap K M)) = InfinitePlace.mk v.embedding := by
        rw [InfinitePlace.mk_embedding]
        conv_lhs => rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
        exact huv
      rcases InfinitePlace.mk_eq_iff.1 hmk with heq | hconj
      · exact ⟨{ toRingHom := u.embedding, commutes' := fun r ↦ RingHom.congr_fun heq r },
          InfinitePlace.mk_embedding u⟩
      · refine ⟨{ toRingHom := star u.embedding, commutes' := fun r ↦ ?_ }, ?_⟩
        · have hx := RingHom.congr_fun hconj r
          change (starRingEnd ℂ) (u.embedding (algebraMap K M r)) = v.embedding r
          simpa [ComplexEmbedding.conjugate_coe_eq] using hx
        · conv_rhs => rw [← InfinitePlace.mk_embedding u]
          exact InfinitePlace.mk_eq_iff.2 (Or.inr (by ext x; simp))
    obtain ⟨φ₀, hφ₀⟩ := hex_emb
    by_cases hcr : u.IsComplex ∧ v.IsReal
    · rw [ite_eq_left hcr]
      let φ₁ : M →ₐ[K] ℂ :=
        { toRingHom := star φ₀.toRingHom
          commutes' := fun r ↦ by
            change star (φ₀ (algebraMap K M r)) = v.embedding r
            rw [φ₀.commutes]
            exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hcr.2)) r }
      have hne : φ₀ ≠ φ₁ := by
        intro heq
        have hreal : ComplexEmbedding.IsReal φ₀.toRingHom := by
          rw [ComplexEmbedding.isReal_iff]
          ext x; exact (AlgHom.congr_fun heq x).symm
        have hu_real : u.IsReal := by
          rw [← hφ₀]; exact InfinitePlace.isReal_mk_iff.2 hreal
        exact InfinitePlace.not_isReal_iff_isComplex.2 hcr.1 hu_real
      have hset : Finset.univ.filter (fun φ : M →ₐ[K] ℂ ↦ toPlace φ = u) = {φ₀, φ₁} := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hφ₀, toPlace, InfinitePlace.mk_eq_iff]
        constructor
        · rintro (h1 | h1)
          · exact Or.inl (AlgHom.ext fun x ↦ RingHom.congr_fun h1 x)
          · refine Or.inr (AlgHom.ext fun x ↦ ?_)
            have hx := congrArg (starRingEnd ℂ) (RingHom.congr_fun h1 x)
            simpa [φ₁, ComplexEmbedding.conjugate_coe_eq] using hx
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · refine Or.inr (RingHom.ext fun x ↦ ?_)
            simp [φ₁]
      rw [hset, Finset.card_pair hne]
    · rw [ite_eq_right hcr]
      have hset : Finset.univ.filter (fun φ : M →ₐ[K] ℂ ↦ toPlace φ = u) = {φ₀} := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          ← hφ₀, toPlace, InfinitePlace.mk_eq_iff]
        constructor
        · rintro (h1 | h1)
          · exact AlgHom.ext fun x ↦ RingHom.congr_fun h1 x
          · by_cases hu_real : u.IsReal
            · have hreal : ComplexEmbedding.IsReal φ₀.toRingHom := by
                rw [← InfinitePlace.isReal_mk_iff]
                change (toPlace φ₀).IsReal
                rw [hφ₀]
                exact hu_real
              refine AlgHom.ext fun x ↦ ?_
              have hx := congrArg (starRingEnd ℂ) (RingHom.congr_fun h1 x)
              have hstar : (starRingEnd ℂ) (φ₀ x) = φ₀ x :=
                RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) x
              simpa [ComplexEmbedding.conjugate_coe_eq, hstar] using hx
            · exfalso
              have hv_real : v.IsReal := by
                have hreal : ComplexEmbedding.IsReal v.embedding := by
                  rw [ComplexEmbedding.isReal_iff]
                  ext r
                  have hx := RingHom.congr_fun h1 (algebraMap K M r)
                  change star (φ (algebraMap K M r)) = φ₀ (algebraMap K M r) at hx
                  rw [φ.commutes, φ₀.commutes] at hx
                  exact hx
                exact InfinitePlace.isReal_iff.2 hreal
              exact hcr ⟨InfinitePlace.not_isReal_iff_isComplex.1 hu_real, hv_real⟩
        · rintro rfl; exact Or.inl rfl
      rw [hset, Finset.card_singleton]
  change (∑ u : InfinitePlace M, baseInfInv M u αM) + ∑ᶠ u : FinPlace M, baseFinInv M u αM =
    Module.finrank K M • ((∑ v : InfinitePlace K, baseInfInv K v α) + ∑ᶠ v : FinPlace K, baseFinInv K v α)
  rw [smul_add, Finset.smul_sum]
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : InfinitePlace M ↦ u.comap (algebraMap K M))
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun v _ ↦ hinf_fiber v
  · have hsuppM := finite_support_baseFinInv M αM
    have hsuppK := finite_support_baseFinInv K α
    let S : Finset (FinPlace K) := hsuppK.toFinset ∪ (hsuppM.toFinset.image (FinPlace.below K))
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv ↦ Finset.mem_union_left _ (hsuppK.mem_toFinset.2 hv)),
      Finset.smul_sum]
    have hS_M : ∀ u : FinPlace M, baseFinInv M u αM ≠ 0 → u.below K ∈ S := fun u hu ↦
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hsuppM.mem_toFinset.2 hu))
    let T : Finset (FinPlace M) := S.biUnion fun v ↦ (hfiber_fin v).toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := T) (fun u hu ↦ by
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨u.below K, hS_M u hu, (hfiber_fin (u.below K)).mem_toFinset.2 rfl⟩)]
    rw [Finset.sum_biUnion (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.2 fun u h₁ h₂ ↦
      hne (((hfiber_fin v₁).mem_toFinset.1 h₁).symm.trans ((hfiber_fin v₂).mem_toFinset.1 h₂)))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← finsum_mem_eq_finite_toFinset_sum _ (hfiber_fin v)]
    exact hfin_fiber v

end GlobalSumInv

end New
