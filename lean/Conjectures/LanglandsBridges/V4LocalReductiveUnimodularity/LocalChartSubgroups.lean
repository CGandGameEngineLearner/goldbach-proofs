import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalHaarHelpers

/-!
Construct the congruence subgroups `Km = U_M` and `L = U_{M + 2s'}` from coordinate bounds
around `1 ∈ Kv` and deduce local commensurability via `LocalHaarHelpers.commensurable_of_coord_chart`.
-/

namespace V4LRU.LocalChartSubgroups
noncomputable section

open scoped BigOperators Classical

private lemma val_sum_le {R Γ α : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) (S : Finset α) (f : α → R) (B : Γ)
    (hf : ∀ x ∈ S, v (f x) ≤ B) : v (∑ x ∈ S, f x) ≤ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact (v.map_add _ _).trans (max_le (hf x (Finset.mem_insert_self x S))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy)))

/-- Given coordinate maps `uOf : H → Fin r' → K` and `wOf : H → Fin m ⊕ Fin m → K`
with `uOf x i = wOf x (zOf i)`, quadratic multiplication/inversion/conjugation error bounds,
and `det MgK = 1`, prove `[Kv : Kv ∩ g Kv g⁻¹] = [g Kv g⁻¹ : Kv ∩ g Kv g⁻¹]`. -/
theorem commensurable_of_bounds {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))] {r' m : ℕ}
    (π : Kˣ) (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (hfin_res : Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring))
    (Kv : Subgroup H) (hKv_comp : IsCompact (Kv : Set H)) (g : H)
    (zOf : Fin r' → Fin m ⊕ Fin m)
    (uOf : H → Fin r' → K) (wOf : H → Fin m ⊕ Fin m → K)
    (hu_def : ∀ x i, uOf x i = wOf x (zOf i))
    (hcont_u : ∀ i, Continuous (fun x => uOf x i))
    (hcont_w : ∀ z, Continuous (fun x => wOf x z))
    (M_base s' C_v C_Q C_inv C_lip C_g : ℕ)
    (MgK : (Matrix (Fin r') (Fin r') K)ˣ)
    (hdet : Valued.v MgK.val.det = 1)
    (hMg_bd : ∀ i j, Valued.v (MgK.val i j) ≤ WithZero.exp (s' : ℤ) ∧
      Valued.v (MgK.inv i j) ≤ WithZero.exp (s' : ℤ))
    (h1_w : ∀ z, wOf 1 z = 0)
    (h_le_Kv : ∀ x : H, (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M_base : ℤ))) → x ∈ Kv)
    (hw_le_u : ∀ x : H, ∀ M : ℕ, M_base ≤ M →
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M_base : ℤ))) →
      (∀ i, Valued.v (uOf x i) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-((M : ℤ) - C_v)))
    (hw_mul : ∀ x y : H, ∀ M : ℕ, M_base ≤ M →
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (wOf y z) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ z, Valued.v (wOf (x * y) z - wOf x z - wOf y z) ≤ WithZero.exp (-((M : ℤ) * 2 - C_Q)))
    (hw_inv : ∀ x : H, ∀ M : ℕ, M_base ≤ M →
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ z, Valued.v (wOf x⁻¹ z + wOf x z) ≤ WithZero.exp (-((M : ℤ) * 2 - C_inv)))
    (hdiff_xy : ∀ x y : H, ∀ M : ℕ, M_base ≤ M →
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (wOf y z) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ Δu : WithZero (Multiplicative ℤ),
      (∀ i, Valued.v (uOf y i - uOf x i) ≤ Δu) →
      ∀ z, Valued.v (wOf (x⁻¹ * y) z - (wOf y z - wOf x z)) ≤
        WithZero.exp (-((M : ℤ) - C_Q - C_lip)) * Δu)
    (hconj_g : ∀ x : H, ∀ M : ℕ, M_base ≤ M →
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (wOf (MulAut.conj g x) z) ≤ WithZero.exp (-((M : ℤ) - C_g))) ∧
      (∀ i, Valued.v (uOf (MulAut.conj g x) i - MgK.val.mulVec (uOf x) i) ≤
        WithZero.exp (-((M : ℤ) * 2 - C_g))))
    (hconj_ginv : ∀ x : H, ∀ M : ℕ, M_base ≤ M →
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (wOf (MulAut.conj g⁻¹ x) z) ≤ WithZero.exp (-((M : ℤ) - C_g))) ∧
      (∀ i, Valued.v (uOf (MulAut.conj g⁻¹ x) i - MgK.inv.mulVec (uOf x) i) ≤
        WithZero.exp (-((M : ℤ) * 2 - C_g))))
    (hxOf_surj : ∀ u : Fin r' → K, ∀ M : ℕ, M_base + C_v ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      ∃ x : H, uOf x = u ∧ ∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M_base : ℤ))) :
    let Kg : Subgroup H := Kv.map (MulAut.conj g).toMonoidHom
    Nat.card (↥Kv ⧸ (Kv ⊓ Kg).subgroupOf Kv) =
    Nat.card (↥Kg ⧸ (Kv ⊓ Kg).subgroupOf Kg) := by
  let M : ℕ := 3 * s' + M_base + 3 * C_v + 2 * C_Q + C_inv + C_lip + C_g + 10
  have hmk_sub : ∀ k : ℕ, M ≤ k →
      ∃ Uk : Subgroup H,
        (∀ x : H, x ∈ Uk ↔ (∀ i, Valued.v (uOf x i) ≤ WithZero.exp (-(k : ℤ))) ∧
          (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M_base : ℤ)))) := fun k hk => by
    have hw_bd : ∀ x : H, (∀ i, Valued.v (uOf x i) ≤ WithZero.exp (-(k : ℤ))) →
        (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M_base : ℤ))) →
        ∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(((k - C_v : ℕ) : ℤ))) := fun x hu hw z =>
      (hw_le_u x k (by omega) hw hu z).trans (WithZero.exp_le_exp.mpr (by omega))
    refine ⟨{
      carrier := {x | (∀ i, Valued.v (uOf x i) ≤ WithZero.exp (-(k : ℤ))) ∧
        (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M_base : ℤ)))}
      one_mem' := ⟨fun i => by simp [hu_def, h1_w], fun z => by simp [h1_w]⟩
      mul_mem' := fun {x y} hx hy => by
        have hwx := hw_bd x hx.1 hx.2
        have hwy := hw_bd y hy.1 hy.2
        have hqm := hw_mul x y (k - C_v) (by omega) hwx hwy
        refine ⟨fun i => ?_, fun z => ?_⟩
        · rw [hu_def, show wOf (x * y) (zOf i) =
              (wOf (x * y) (zOf i) - wOf x (zOf i) - wOf y (zOf i)) + uOf x i + uOf y i by
            rw [hu_def, hu_def]; ring]
          exact (Valued.v.map_add _ _).trans (max_le
            ((Valued.v.map_add _ _).trans (max_le
              ((hqm (zOf i)).trans (WithZero.exp_le_exp.mpr (by omega))) (hx.1 i))) (hy.1 i))
        · rw [show wOf (x * y) z = (wOf (x * y) z - wOf x z - wOf y z) + wOf x z + wOf y z by ring]
          exact (Valued.v.map_add _ _).trans (max_le
            ((Valued.v.map_add _ _).trans (max_le
              ((hqm z).trans (WithZero.exp_le_exp.mpr (by omega))) (hx.2 z))) (hy.2 z))
      inv_mem' := fun {x} hx => by
        have hwx := hw_bd x hx.1 hx.2
        have hi := hw_inv x (k - C_v) (by omega) hwx
        refine ⟨fun i => ?_, fun z => ?_⟩
        · rw [hu_def, show wOf x⁻¹ (zOf i) = (wOf x⁻¹ (zOf i) + wOf x (zOf i)) - uOf x i by
            rw [hu_def]; ring]
          exact (Valued.v.map_sub _ _).trans (max_le
            ((hi (zOf i)).trans (WithZero.exp_le_exp.mpr (by omega))) (hx.1 i))
        · rw [show wOf x⁻¹ z = (wOf x⁻¹ z + wOf x z) - wOf x z by ring]
          exact (Valued.v.map_sub _ _).trans (max_le
            ((hi z).trans (WithZero.exp_le_exp.mpr (by omega))) (hx.2 z))
    }, fun _ => Iff.rfl⟩
  obtain ⟨Km, hKm⟩ := hmk_sub M le_rfl
  obtain ⟨L, hL⟩ := hmk_sub (M + 2 * s') (by omega)
  have hKm_le : Km ≤ Kv := fun x hx => h_le_Kv x ((hKm x).mp hx).2
  have hL_Km : L ≤ Km := fun x hx => by
    obtain ⟨hu, hw⟩ := (hL x).mp hx
    exact (hKm x).mpr ⟨fun i => (hu i).trans (WithZero.exp_le_exp.mpr (by omega)), hw⟩
  have hmulVec_bd : ∀ (A : Matrix (Fin r') (Fin r') K) (c : ℤ),
      (∀ i j, Valued.v (A i j) ≤ WithZero.exp c) →
      ∀ (v : Fin r' → K) (d : ℤ), (∀ j, Valued.v (v j) ≤ WithZero.exp d) →
      ∀ i, Valued.v (A.mulVec v i) ≤ WithZero.exp (c + d) := fun A c hA v d hv i => by
    simp only [Matrix.mulVec, dotProduct]
    refine val_sum_le Valued.v _ _ _ fun j _ => ?_
    rw [map_mul]
    exact (mul_le_mul' (hA i j) (hv j)).trans_eq (WithZero.exp_add c d).symm
  have hL_Kmg : L ≤ Km.map (MulAut.conj g).toMonoidHom := fun z hz => by
    obtain ⟨hu, hw⟩ := (hL z).mp hz
    have hwz : ∀ w, Valued.v (wOf z w) ≤ WithZero.exp (-(((M + 2 * s' - C_v : ℕ) : ℤ))) := fun w =>
      (hw_le_u z (M + 2 * s') (by omega) hw hu w).trans (WithZero.exp_le_exp.mpr (by omega))
    obtain ⟨hbw, hbu⟩ := hconj_ginv z (M + 2 * s' - C_v) (by omega) hwz
    refine ⟨MulAut.conj g⁻¹ z, (hKm _).mpr ⟨fun i => ?_, fun w => ?_⟩, by
      simp [MulAut.conj_apply, mul_assoc]⟩
    · rw [show uOf (MulAut.conj g⁻¹ z) i =
          (uOf (MulAut.conj g⁻¹ z) i - MgK.inv.mulVec (uOf z) i) + MgK.inv.mulVec (uOf z) i by ring]
      exact (Valued.v.map_add _ _).trans (max_le
        ((hbu i).trans (WithZero.exp_le_exp.mpr (by omega)))
        ((hmulVec_bd MgK.inv (s' : ℤ) (fun i j => (hMg_bd i j).2) (uOf z) (-((M + 2 * s' : ℕ) : ℤ)) hu i).trans
          (WithZero.exp_le_exp.mpr (by omega))))
    · exact (hbw w).trans (WithZero.exp_le_exp.mpr (by omega))
  -- Openness of Km: {x | ∀ i, v (uOf x i) ≤ exp (-M)} ∩ {x | ∀ z, v (wOf x z) ≤ exp (-M_base)}
  have hisOpen_ball : ∀ k : ℕ, IsOpen {a : K | Valued.v a ≤ WithZero.exp (-(k : ℤ))} := fun k => by
    have hlt : {a : K | Valued.v a ≤ WithZero.exp (-(k : ℤ))} =
        {a : K | Valued.v a < WithZero.exp (-(k : ℤ) + 1)} := by
      ext a; simp only [Set.mem_setOf_eq]
      cases hv : Valued.v a with
      | zero => exact ⟨fun _ => WithZero.exp_pos, fun _ => bot_le⟩
      | coe g0 =>
        change WithZero.exp (Multiplicative.toAdd g0) ≤ WithZero.exp (-(k : ℤ)) ↔
          WithZero.exp (Multiplicative.toAdd g0) < WithZero.exp (-(k : ℤ) + 1)
        rw [WithZero.exp_le_exp, WithZero.exp_lt_exp]; omega
    rw [hlt]
    exact isOpen_iff_mem_nhds.mpr fun a ha => by
      have hsub : (fun b => a + b) '' {b : K | Valued.v b < WithZero.exp (-(k : ℤ) + 1)} ⊆
          {x : K | Valued.v x < WithZero.exp (-(k : ℤ) + 1)} := by
        rintro _ ⟨b, hb, rfl⟩
        exact (Valued.v.map_add a b).trans_lt (max_lt ha hb)
      let m_e : ℤ := -(k : ℤ) + 1
      let δ : (Valued.v (R := K)).ValueGroup₀ˣ :=
        Units.mk0 ((Valued.v (R := K)).restrict (π.val ^ (-m_e)))
          ((Valuation.ne_zero_iff _).mpr (zpow_ne_zero (-m_e) π.ne_zero))
      have hemb : MonoidWithZeroHom.ValueGroup₀.embedding δ.val = WithZero.exp m_e := by
        rw [show δ.val = (Valued.v (R := K)).restrict (π.val ^ (-m_e)) from rfl,
          Valuation.embedding_restrict, map_zpow₀, hπ, ← WithZero.exp_zsmul]
        congr 1; simp [zsmul_eq_mul]
      have h0 : {b : K | Valued.v b < WithZero.exp m_e} ∈ nhds (0 : K) :=
        Filter.mem_of_superset (Valued.mem_nhds_zero.mpr ⟨δ, Set.Subset.rfl⟩) fun w hw =>
          ((Valuation.restrict_lt_iff_lt_embedding _).mp hw).trans_eq hemb
      have ha_nhds : (fun b => a + b) '' {b : K | Valued.v b < WithZero.exp m_e} ∈ nhds a := by
        have h1 : (fun x => x - a) ⁻¹' {b : K | Valued.v b < WithZero.exp m_e} ∈ nhds a :=
          (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using h0)
        refine Filter.mem_of_superset h1 fun x hx => ⟨x - a, hx, by ring⟩
      exact Filter.mem_of_superset ha_nhds hsub
  have hKm_open : IsOpen (Km : Set H) := by
    have heq : (Km : Set H) =
        (⋂ i : Fin r', (fun x => uOf x i) ⁻¹' {a : K | Valued.v a ≤ WithZero.exp (-(M : ℤ))}) ∩
        (⋂ z : Fin m ⊕ Fin m, (fun x => wOf x z) ⁻¹' {a : K | Valued.v a ≤ WithZero.exp (-(M_base : ℤ))}) := by
      ext x; simp [hKm]
    rw [heq]
    exact (isOpen_iInter_of_finite fun i => (hisOpen_ball M).preimage (hcont_u i)).inter
      (isOpen_iInter_of_finite fun z => (hisOpen_ball M_base).preimage (hcont_w z))
  -- Scale helpers for π⁻¹ ^ M
  have hπ_invM : Valued.v (π.val⁻¹ ^ M) = WithZero.exp (M : ℤ) := by
    rw [map_pow, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  have hπ_M : Valued.v (π.val ^ M) = WithZero.exp (-(M : ℤ)) := by
    rw [map_pow, hπ, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  have hval_scale_iff : ∀ (a : K) (d : ℤ),
      Valued.v (π.val⁻¹ ^ M * a) ≤ WithZero.exp d ↔ Valued.v a ≤ WithZero.exp (d - M) := fun a d => by
    rw [map_mul, hπ_invM]
    constructor
    · intro h
      calc Valued.v a = WithZero.exp (-(M : ℤ)) * (WithZero.exp (M : ℤ) * Valued.v a) := by
            rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
        _ ≤ WithZero.exp (-(M : ℤ)) * WithZero.exp d := mul_le_mul' le_rfl h
        _ = WithZero.exp (d - M) := by rw [← WithZero.exp_add]; congr 1; ring
    · intro h
      exact (mul_le_mul' le_rfl h).trans_eq (by rw [← WithZero.exp_add]; congr 1; ring)
  -- Ultrametric contraction for uOf (x⁻¹ * y) - (uOf y - uOf x)
  have hdiff_u : ∀ x y : ↥Km, ∀ Δu : WithZero (Multiplicative ℤ),
      (∀ i, Valued.v (uOf y.val i - uOf x.val i) ≤ Δu) →
      ∀ i, Valued.v (uOf (x.val⁻¹ * y.val) i - (uOf y.val i - uOf x.val i)) ≤
        WithZero.exp (-((M - C_v - C_Q - C_lip : ℕ) : ℤ)) * Δu := fun x y Δu hdu i => by
    have hx := (hKm x.val).mp x.property
    have hy := (hKm y.val).mp y.property
    have hwx : ∀ z, Valued.v (wOf x.val z) ≤ WithZero.exp (-(((M - C_v : ℕ) : ℤ))) := fun z =>
      (hw_le_u x.val M (by omega) hx.2 hx.1 z).trans (WithZero.exp_le_exp.mpr (by omega))
    have hwy : ∀ z, Valued.v (wOf y.val z) ≤ WithZero.exp (-(((M - C_v : ℕ) : ℤ))) := fun z =>
      (hw_le_u y.val M (by omega) hy.2 hy.1 z).trans (WithZero.exp_le_exp.mpr (by omega))
    have h := hdiff_xy x.val y.val (M - C_v) (by omega) hwx hwy Δu hdu (zOf i)
    rw [hu_def, hu_def, hu_def]
    exact h.trans (mul_le_mul' (WithZero.exp_le_exp.mpr (by omega)) le_rfl)
  -- Call LocalHaarHelpers.commensurable_of_coord_chart!
  refine V4LRU.LocalHaarHelpers.commensurable_of_coord_chart π hπ hfin_res Kv hKv_comp g Km L
    hKm_le hL_Km hL_Kmg hKm_open uOf M s' MgK hdet ?_ ?_ ?_ ?_ ?_
  · -- hsub_L2
    intro y hy
    refine ⟨MgK.inv.mulVec y, fun i => ?_, by
      rw [Matrix.mulVec_mulVec, MgK.val_inv, Matrix.one_mulVec]⟩
    exact (hmulVec_bd MgK.inv (s' : ℤ) (fun i j => (hMg_bd i j).2) y (-((2 * s' : ℕ) : ℤ)) hy i).trans
      (WithZero.exp_le_exp.mpr (by omega))
  · -- hφ1
    intro x i
    change Valued.v (π.val⁻¹ ^ M * uOf x.val i) ≤ WithZero.exp 0
    exact (hval_scale_iff _ 0).mpr (by simpa using ((hKm x.val).mp x.property).1 i)
  · -- hφ1_iff
    intro x y
    have hmem : x⁻¹ * y ∈ L.subgroupOf Km ↔ ∀ i, Valued.v (uOf (x.val⁻¹ * y.val) i) ≤ WithZero.exp (-((M + 2 * s' : ℕ) : ℤ)) := by
      change x.val⁻¹ * y.val ∈ L ↔ _
      rw [hL]
      exact ⟨And.left, fun hu => ⟨hu, ((hKm _).mp (Km.mul_mem (Km.inv_mem x.property) y.property)).2⟩⟩
    rw [hmem]
    have hiff_u : (∀ i, Valued.v (uOf (x.val⁻¹ * y.val) i) ≤ WithZero.exp (-((M + 2 * s' : ℕ) : ℤ))) ↔
        ∀ i, Valued.v (uOf y.val i - uOf x.val i) ≤ WithZero.exp (-((M + 2 * s' : ℕ) : ℤ)) := by
      by_cases hr0 : r' = 0
      · subst hr0; exact ⟨fun _ i => absurd i.isLt (by omega), fun _ i => absurd i.isLt (by omega)⟩
      haveI : Nonempty (Fin r') := ⟨⟨0, Nat.pos_of_ne_zero hr0⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
        (fun i => Valued.v (uOf y.val i - uOf x.val i)) Finset.univ_nonempty
      set Δ := Valued.v (uOf y.val i₀ - uOf x.val i₀)
      have herr := hdiff_u x y Δ (fun i => hi₀ i (Finset.mem_univ i))
      have hcontr : ∀ i, Valued.v (uOf (x.val⁻¹ * y.val) i - (uOf y.val i - uOf x.val i)) ≤
          WithZero.exp (-1 : ℤ) * Δ := fun i =>
        (herr i).trans (mul_le_mul' (WithZero.exp_le_exp.mpr (by omega)) le_rfl)
      constructor
      · intro hu
        have hle : Δ ≤ max (WithZero.exp (-((M + 2 * s' : ℕ) : ℤ))) (WithZero.exp (-1 : ℤ) * Δ) := by
          have : uOf y.val i₀ - uOf x.val i₀ =
              uOf (x.val⁻¹ * y.val) i₀ - (uOf (x.val⁻¹ * y.val) i₀ - (uOf y.val i₀ - uOf x.val i₀)) := by ring
          calc Δ = Valued.v (uOf y.val i₀ - uOf x.val i₀) := rfl
            _ = _ := congrArg Valued.v this
            _ ≤ max (Valued.v (uOf (x.val⁻¹ * y.val) i₀))
                    (Valued.v (uOf (x.val⁻¹ * y.val) i₀ - (uOf y.val i₀ - uOf x.val i₀))) :=
                Valued.v.map_sub _ _
            _ ≤ _ := max_le_max (hu i₀) (hcontr i₀)
        have hΔ_bd : Δ ≤ WithZero.exp (-((M + 2 * s' : ℕ) : ℤ)) := by
          rcases le_max_iff.mp hle with h1 | h2
          · exact h1
          · by_cases hΔ0 : Δ = 0
            · rw [hΔ0]; exact bot_le
            · have hlt : WithZero.exp (-1 : ℤ) * Δ < Δ := by
                calc WithZero.exp (-1 : ℤ) * Δ < 1 * Δ :=
                      mul_lt_mul_of_pos_right (by
                        rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from rfl, WithZero.exp_lt_exp]
                        omega) (zero_lt_iff.mpr hΔ0)
                  _ = Δ := one_mul Δ
              exact absurd h2 hlt.not_ge
        exact fun i => (hi₀ i (Finset.mem_univ i)).trans hΔ_bd
      · intro hd i
        have hΔ_bd : Δ ≤ WithZero.exp (-((M + 2 * s' : ℕ) : ℤ)) := hd i₀
        rw [show uOf (x.val⁻¹ * y.val) i =
            (uOf (x.val⁻¹ * y.val) i - (uOf y.val i - uOf x.val i)) + (uOf y.val i - uOf x.val i) by ring]
        exact (Valued.v.map_add _ _).trans (max_le
          ((hcontr i).trans ((mul_le_mul' (WithZero.exp_le_exp.mpr (show (-1 : ℤ) ≤ 0 by omega)) hΔ_bd).trans
            (by rw [WithZero.exp_zero, one_mul])))
          (hd i))
    rw [hiff_u]
    refine forall_congr' fun i => ?_
    rw [hval_scale_iff]
    rw [show -((2 * s' : ℕ) : ℤ) - (M : ℤ) = -((M + 2 * s' : ℕ) : ℤ) by omega]
  · -- hφ1_surj
    intro z hz
    let u : Fin r' → K := fun i => π.val ^ M * z i
    have hu : ∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ)) := fun i => by
      dsimp [u]; rw [map_mul, hπ_M]
      exact (mul_le_mul' le_rfl (hz i)).trans_eq (mul_one _)
    obtain ⟨x, hxu, hxw⟩ := hxOf_surj u M (by omega) hu
    refine ⟨⟨x, (hKm x).mpr ⟨by rwa [hxu], hxw⟩⟩, fun i => ?_⟩
    rw [hxu]; dsimp [u]; rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ π.ne_zero, one_pow, one_mul]
  · -- hφ2_iff
    intro x y
    set z : H := x.val⁻¹ * y.val
    have hzK : z ∈ Km := Km.mul_mem (Km.inv_mem x.property) y.property
    have hz := (hKm z).mp hzK
    have hwz : ∀ w, Valued.v (wOf z w) ≤ WithZero.exp (-(((M - C_v : ℕ) : ℤ))) := fun w =>
      (hw_le_u z M (by omega) hz.2 hz.1 w).trans (WithZero.exp_le_exp.mpr (by omega))
    obtain ⟨hbw, hbu⟩ := hconj_g z (M - C_v) (by omega) hwz
    have hconj_eq : (MulAut.conj g x.val)⁻¹ * (MulAut.conj g y.val) = MulAut.conj g z := by
      simp [z, MulAut.conj_apply, mul_assoc]
    rw [hconj_eq, hL]
    have hLHS : ((∀ i, Valued.v (uOf (MulAut.conj g z) i) ≤ WithZero.exp (-((M + 2 * s' : ℕ) : ℤ))) ∧
        (∀ w, Valued.v (wOf (MulAut.conj g z) w) ≤ WithZero.exp (-(M_base : ℤ)))) ↔
        ∀ i, Valued.v (MgK.val.mulVec (uOf z) i) ≤ WithZero.exp (-((M + 2 * s' : ℕ) : ℤ)) := by
      constructor
      · rintro ⟨hu, _⟩ i
        rw [show MgK.val.mulVec (uOf z) i = uOf (MulAut.conj g z) i -
            (uOf (MulAut.conj g z) i - MgK.val.mulVec (uOf z) i) by ring]
        exact (Valued.v.map_sub _ _).trans (max_le (hu i)
          ((hbu i).trans (WithZero.exp_le_exp.mpr (by omega))))
      · intro hu
        refine ⟨fun i => ?_, fun w => (hbw w).trans (WithZero.exp_le_exp.mpr (by omega))⟩
        rw [show uOf (MulAut.conj g z) i =
            (uOf (MulAut.conj g z) i - MgK.val.mulVec (uOf z) i) + MgK.val.mulVec (uOf z) i by ring]
        exact (Valued.v.map_add _ _).trans (max_le
          ((hbu i).trans (WithZero.exp_le_exp.mpr (by omega))) (hu i))
    rw [hLHS]
    have herr_M : ∀ i, Valued.v (MgK.val.mulVec (uOf z) i - MgK.val.mulVec (uOf y.val - uOf x.val) i) ≤
        WithZero.exp (-((M + 2 * s' : ℕ) : ℤ)) := fun i => by
      have hdu : ∀ j, Valued.v (uOf y.val j - uOf x.val j) ≤ WithZero.exp (-(M : ℤ)) := fun j =>
        (Valued.v.map_sub _ _).trans (max_le (((hKm y.val).mp y.property).1 j) (((hKm x.val).mp x.property).1 j))
      have hd := hdiff_u x y (WithZero.exp (-(M : ℤ))) hdu
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
      exact (hmulVec_bd MgK.val (s' : ℤ) (fun a b => (hMg_bd a b).1) _
        (-((M - C_v - C_Q - C_lip : ℕ) : ℤ) + -(M : ℤ))
        (fun j => (hd j).trans_eq (WithZero.exp_add _ _).symm) i).trans (WithZero.exp_le_exp.mpr (by omega))
    have hswap : (∀ i, Valued.v (MgK.val.mulVec (uOf z) i) ≤ WithZero.exp (-((M + 2 * s' : ℕ) : ℤ))) ↔
        ∀ i, Valued.v (MgK.val.mulVec (uOf y.val - uOf x.val) i) ≤ WithZero.exp (-((M + 2 * s' : ℕ) : ℤ)) := by
      constructor
      · intro h i
        rw [show MgK.val.mulVec (uOf y.val - uOf x.val) i = MgK.val.mulVec (uOf z) i -
            (MgK.val.mulVec (uOf z) i - MgK.val.mulVec (uOf y.val - uOf x.val) i) by ring]
        exact (Valued.v.map_sub _ _).trans (max_le (h i) (herr_M i))
      · intro h i
        rw [show MgK.val.mulVec (uOf z) i =
            (MgK.val.mulVec (uOf z) i - MgK.val.mulVec (uOf y.val - uOf x.val) i) +
            MgK.val.mulVec (uOf y.val - uOf x.val) i by ring]
        exact (Valued.v.map_add _ _).trans (max_le (herr_M i) (h i))
    rw [hswap]
    refine forall_congr' fun i => ?_
    have hsc : MgK.val.mulVec (fun j => π.val⁻¹ ^ M * (uOf y.val j - uOf x.val j)) i =
        π.val⁻¹ ^ M * MgK.val.mulVec (uOf y.val - uOf x.val) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.sub_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsc, hval_scale_iff]
    rw [show -((2 * s' : ℕ) : ℤ) - (M : ℤ) = -((M + 2 * s' : ℕ) : ℤ) by omega]

end
end V4LRU.LocalChartSubgroups
