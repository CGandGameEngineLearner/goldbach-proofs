-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1ExistenceKummer.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 e0f75aa4ea62063292d5978cbe4d7df0192a05c6dbe21698016d5aecf7f87972.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalAndReduction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PicardAndSUnits
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ReciprocityBridge
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1NormAndReciprocity
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PrimeNorm

/-!
GL1 existence theorem in the prime Kummer case (`ℓ ≠ p`) and shared CFT infrastructure:
1. `exists_place_not_mem` and `exists_trivial_pic_set_disjoint`: constructing
   `Pic(O_S) = 0` sets disjoint from a given finite set outside `R` (for two-set
   `S₁ ∩ S₂ = Uᶜ` patching!).
2. `card_hom_le_card_of_prime_exp`: for any finite abelian group `Q` of prime
   exponent `ℓ`, `Nat.card (Q →* ℂˣ) ≤ Nat.card Q`.
3. `exists_prim_root_finite` and `exists_prim_root_algClosed_charZero`: primitive
   `ℓ`-th roots of unity in finite fields (`ℓ ∣ |k₀ˣ|`) and alg-closed char-0 fields.
4. `gl1_existence_prime_ne_char_roots`: Kummer existence when `ℓ ∣ |k₀ˣ|`, via
   `kummerChar` + `K_{S,ℓ} = (O_Sˣ)^ℓ` + `O_Sˣ / (O_Sˣ)^ℓ ≃ Hom(Q_S, μ_ℓ)` + two-set patching.
-/

namespace GL1ExistenceKummer
noncomputable section

open Filter Topology
open scoped Classical
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldWeakApproximation
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open GL1LocalAndReduction
open GL1PicardAndSUnits
open GL1LocalFiltration
open GL1ReciprocityBridge
open GL1NormAndReciprocity
open GL1PrimeNorm
open V4WTDU.GlobalNormCenter

section SharedCFTInfra

/-- Any global function field has infinitely many places (outside any finite set `B`). -/
theorem exists_place_not_mem (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {k₀ : Type} [Field k₀] [Algebra k₀ F] [Algebra (RatFunc k₀) F]
    (h : IsGlobalFunctionField k₀ F) (B : Finset (GlobalFunctionFieldPlace k₀ F)) :
    ∃ v : GlobalFunctionFieldPlace k₀ F, v ∉ B := by
  have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
  let B' : Finset {v : ValuationSubring F // IsDiscreteValuationRing v} := B.image (placeEquiv h)
  obtain ⟨pv, hpv_not, _, _, _⟩ := hcheb.2.1 F (1 : F ≃ₐ[F] F) B' 0
  refine ⟨(placeEquiv h).symm pv, fun hmem => hpv_not ?_⟩
  exact Finset.mem_image.mpr ⟨(placeEquiv h).symm pv, hmem, (placeEquiv h).apply_symm_apply pv⟩

/-- For any finite sets `R ⊆ B` of places, there is a nonempty finite set `S ⊇ R`
with `S ∩ B = R` and `Pic(O_S) = 0`. -/
theorem exists_trivial_pic_set_disjoint (p : ℕ) [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {k₀ : Type} [Field k₀] [Algebra k₀ F] [Algebra (RatFunc k₀) F]
    (h : IsGlobalFunctionField k₀ F) (R B : Finset (GlobalFunctionFieldPlace k₀ F))
    (_hRB : R ⊆ B) :
    ∃ S : Finset (GlobalFunctionFieldPlace k₀ F),
      S.Nonempty ∧ R ⊆ S ∧ (∀ v ∈ S, v ∈ B → v ∈ R) ∧
      ∀ D : GlobalFunctionFieldPlace k₀ F →₀ ℤ,
        ∃ x : Fˣ, ∀ v ∉ S, divisor h (diagonalUnitsEmbedding h x) v = D v := by
  obtain ⟨S₀, _, _, hS₀_pic⟩ := exists_trivial_pic_set h ∅
  -- For each `v₀ ∈ S₀ ∩ (B \ R)`, use Weak Approximation to move `Finsupp.single v₀ 1` off `B`!
  let bad : Finset (GlobalFunctionFieldPlace k₀ F) := S₀.filter (fun v => v ∈ B ∧ v ∉ R)
  have hmove (v₀ : GlobalFunctionFieldPlace k₀ F) (hv₀ : v₀ ∈ bad) :
      ∃ x : Fˣ, ordAt h v₀ (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h x) v₀) = 1 ∧
        ∀ v ∈ B, v ≠ v₀ → ordAt h v (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h x) v) = 0 := by
    let target : ∀ v : B, v.val.localFieldˣ := fun v =>
      if v.val = v₀ then uniformizerAt h v.val else 1
    let W_op : Set (∀ v : B, v.val.localFieldˣ) :=
      Set.univ.pi fun v =>
        if v.val = v₀ then
          (fun u => u * (uniformizerAt h v.val)⁻¹) ⁻¹' (localUnits v.val : Set v.val.localFieldˣ)
        else
          (localUnits v.val : Set v.val.localFieldˣ)
    have hW_open : IsOpen W_op := by
      refine isOpen_set_pi Set.finite_univ fun v _ => ?_
      have hlu_open : IsOpen (localUnits v.val : Set v.val.localFieldˣ) := by
        have heq : (congSubgroup h v.val 0 : Set v.val.localFieldˣ) = (localUnits v.val : Set v.val.localFieldˣ) := by
          ext u; simp [congSubgroup]
        rw [← heq]; exact congSubgroup_open h v.val 0
      split_ifs
      · exact hlu_open.preimage (continuous_id.mul continuous_const)
      · exact hlu_open
    have htarget_mem : target ∈ W_op := by
      intro v _
      dsimp only [target, W_op]
      split_ifs
      · change uniformizerAt h v.val * (uniformizerAt h v.val)⁻¹ ∈ localUnits v.val
        rw [mul_inv_cancel]; exact (localUnits v.val).one_mem
      · exact (localUnits v.val).one_mem
    have hdense := dense_diagonalUnits (fun v : B => v.val) h Subtype.val_injective
    obtain ⟨_, hmemW, x, rfl⟩ := (mem_closure_iff.mp (hdense target)) W_op hW_open htarget_mem
    refine ⟨x, ?_, fun v hvB hne => ?_⟩
    · have hv₀B : v₀ ∈ B := (Finset.mem_filter.mp hv₀).2.1
      have h1 := hmemW ⟨v₀, hv₀B⟩ (Set.mem_univ _)
      dsimp only [W_op] at h1
      rw [ite_eq_left rfl] at h1
      have h0 := (ordAt_eq_zero_iff h v₀ _).mpr h1
      rw [ordAt_mul, ordAt_inv_eq h v₀, ordAt_uniformizerAt] at h0
      change ordAt h v₀ (diagonalUnits (fun w : B => w.val) x ⟨v₀, hv₀B⟩) + -1 = 0 at h0
      have hdiag : ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h x) v₀ =
          diagonalUnits (fun w : B => w.val) x ⟨v₀, hv₀B⟩ := rfl
      rw [hdiag]; omega
    · have h1 := hmemW ⟨v, hvB⟩ (Set.mem_univ _)
      dsimp only [W_op] at h1
      rw [ite_eq_right_iff.mpr fun heq => (hne heq).elim] at h1
      have hdiag : ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h x) v =
          diagonalUnits (fun w : B => w.val) x ⟨v, hvB⟩ := rfl
      rw [hdiag]
      exact (ordAt_eq_zero_iff h v _).mpr h1
  choose x_mv hx_mv_self hx_mv_other using fun v₀ : bad => hmove v₀.val v₀.property
  let supp_mv : Finset (GlobalFunctionFieldPlace k₀ F) :=
    bad.attach.biUnion fun v₀ => (divisor h (diagonalUnitsEmbedding h (x_mv v₀))).support.erase v₀.val
  obtain ⟨v_ext, hv_ext⟩ := exists_place_not_mem p h B
  let S : Finset (GlobalFunctionFieldPlace k₀ F) := insert v_ext (R ∪ (S₀ \ B) ∪ supp_mv)
  have hS_ne : S.Nonempty := ⟨v_ext, Finset.mem_insert_self _ _⟩
  have hRS : R ⊆ S := fun v hv => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
  have hSB : ∀ v ∈ S, v ∈ B → v ∈ R := by
    intro v hvS hvB
    rcases Finset.mem_insert.mp hvS with rfl | hv1
    · exact (hv_ext hvB).elim
    · rcases Finset.mem_union.mp hv1 with hv2 | hv3
      · rcases Finset.mem_union.mp hv2 with hvR | hvS0
        · exact hvR
        · exact ((Finset.mem_sdiff.mp hvS0).2 hvB).elim
      · obtain ⟨v₀, _, hv_supp⟩ := Finset.mem_biUnion.mp hv3
        have hne : v ≠ v₀.val := (Finset.mem_erase.mp hv_supp).1
        have hne0 : divisor h (diagonalUnitsEmbedding h (x_mv v₀)) v ≠ 0 :=
          Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hv_supp).2
        rw [divisor_apply] at hne0
        exact (hne0 (hx_mv_other v₀ v hvB hne)).elim
  refine ⟨S, hS_ne, hRS, hSB, fun D => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS₀_pic (-D)
  let x_adj : Fˣ := ∏ v₀ ∈ bad.attach, (x_mv v₀) ^ (D v₀.val - divisor h (diagonalUnitsEmbedding h x₀) v₀.val)
  refine ⟨x₀ * x_adj, fun v hvS => ?_⟩
  have hdiv_adj : divisor h (diagonalUnitsEmbedding h x_adj) v =
      ∑ v₀ ∈ bad.attach, (D v₀.val - divisor h (diagonalUnitsEmbedding h x₀) v₀.val) *
        divisor h (diagonalUnitsEmbedding h (x_mv v₀)) v := by
    have hpow_div (y : Fˣ) (m : ℤ) :
        divisor h (diagonalUnitsEmbedding h (y ^ m)) v = m * divisor h (diagonalUnitsEmbedding h y) v := by
      rw [map_zpow, divisor_apply, map_zpow]
      change ordAt h v ((ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h y) v) ^ m) = _
      rw [ordAt_zpow, divisor_apply]
    have hprod_div : ∀ (T : Finset bad),
        divisor h (diagonalUnitsEmbedding h (∏ v₀ ∈ T, (x_mv v₀) ^ (D v₀.val - divisor h (diagonalUnitsEmbedding h x₀) v₀.val))) v =
          ∑ v₀ ∈ T, (D v₀.val - divisor h (diagonalUnitsEmbedding h x₀) v₀.val) *
            divisor h (diagonalUnitsEmbedding h (x_mv v₀)) v := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [divisor_one]
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul, divisor_mul, Finsupp.add_apply,
          hpow_div, ih]
    exact hprod_div bad.attach
  rw [map_mul, divisor_mul, Finsupp.add_apply, hdiv_adj]
  by_cases hv_bad : v ∈ bad
  · rw [Finset.sum_eq_single ⟨v, hv_bad⟩]
    · simp_rw [divisor_apply]; rw [hx_mv_self ⟨v, hv_bad⟩, mul_one]; ring
    · intro v₀ _ hne
      have hne' : v ≠ v₀.val := fun h => hne (Subtype.ext h.symm)
      simp_rw [divisor_apply]; rw [hx_mv_other v₀ v (Finset.mem_filter.mp hv_bad).2.1 hne', mul_zero]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  · have hsum0 : ∑ v₀ ∈ bad.attach, (D v₀.val - divisor h (diagonalUnitsEmbedding h x₀) v₀.val) *
        divisor h (diagonalUnitsEmbedding h (x_mv v₀)) v = 0 := by
      apply Finset.sum_eq_zero
      intro v₀ _
      have hne : v ≠ v₀.val := fun heq => hv_bad (heq ▸ v₀.property)
      have hzero : divisor h (diagonalUnitsEmbedding h (x_mv v₀)) v = 0 := by
        by_contra hne0
        apply hvS
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨v₀, Finset.mem_attach _ _,
          Finset.mem_erase.mpr ⟨hne, Finsupp.mem_support_iff.mpr hne0⟩⟩
      rw [hzero, mul_zero]
    rw [hsum0, add_zero]
    have h1 := hx₀ v (fun hvS₀ => by
      by_cases hvB : v ∈ B
      · by_cases hvR : v ∈ R
        · exact hvS (hRS hvR)
        · exact hv_bad (Finset.mem_filter.mpr ⟨hvS₀, hvB, hvR⟩)
      · exact hvS (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hvS₀, hvB⟩)))))
    simp only [Finsupp.add_apply, Finsupp.neg_apply] at h1
    omega

/-- For any finite abelian group `Q` of prime exponent `ℓ` (`∀ x : Q, x ^ ℓ = 1`),
the character group `Q →* ℂˣ` is finite of cardinality `≤ Nat.card Q`. -/
theorem card_hom_le_card_of_prime_exp.{u} {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    {Q : Type u} [CommGroup Q] [Finite Q] (hexp : ∀ x : Q, x ^ ℓ = 1) :
    Finite (Q →* ℂˣ) ∧ Nat.card (Q →* ℂˣ) ≤ Nat.card Q := by
  classical
  suffices H : ∀ (n : ℕ) (G : Type u) [CommGroup G] [Finite G],
      Nat.card G = n → (∀ x : G, x ^ ℓ = 1) →
      Finite (G →* ℂˣ) ∧ Nat.card (G →* ℂˣ) ≤ n by
    exact H (Nat.card Q) Q rfl hexp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hcard hexpG
    have hpos : 0 < n := hcard ▸ Nat.card_pos
    by_cases hn1 : n = 1
    · have hsub : Subsingleton G := (Nat.card_eq_one_iff_exists.mp (hcard.trans hn1)) |> fun ⟨a, ha⟩ =>
        ⟨fun x y => (ha x).trans (ha y).symm⟩
      have hsub_hom : Subsingleton (G →* ℂˣ) :=
        ⟨fun f g => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_eq_one_iff_exists.mpr ⟨1, fun f => Subsingleton.elim f 1⟩, hn1]
    · have hgt1 : 1 < n := by omega
      have hnt : Nontrivial G := by
        rw [← Finite.one_lt_card_iff_nontrivial]; rwa [hcard]
      obtain ⟨x, hx1⟩ := exists_ne (1 : G)
      let H : Subgroup G := Subgroup.zpowers x
      have hord_x : orderOf x = ℓ := by
        rcases (Nat.dvd_prime hℓ).mp (orderOf_dvd_of_pow_eq_one (hexpG x)) with h1 | hℓ'
        · exact (hx1 (orderOf_eq_one_iff.mp h1)).elim
        · exact hℓ'
      have hcard_H : Nat.card H = ℓ := by rw [Nat.card_zpowers, hord_x]
      have hmul_card : Nat.card (G ⧸ H) * ℓ = n := by
        rw [← hcard, ← hcard_H, mul_comm]
        exact Subgroup.card_mul_index H
      have hq_lt : Nat.card (G ⧸ H) < n := by
        have hpos_q : 0 < Nat.card (G ⧸ H) := Nat.card_pos
        have h2 : 2 ≤ ℓ := hℓ.two_le
        nlinarith
      have hquot_exp : ∀ q : G ⧸ H, q ^ ℓ = 1 := by
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
        rw [← map_pow, hexpG g, map_one]
      obtain ⟨hfin_q, hcard_q⟩ := ih (Nat.card (G ⧸ H)) hq_lt (G ⧸ H) rfl hquot_exp
      -- Restrict `G →* ℂˣ` to `x ↦ φ x` (lying in `ℓ`-th roots of unity in `ℂˣ`, of size `≤ ℓ`)!
      let roots : Finset ℂ := (Polynomial.X ^ ℓ - 1 : Polynomial ℂ).roots.toFinset
      have hroots_card : roots.card ≤ ℓ := by
        have hdeg : (Polynomial.X ^ ℓ - 1 : Polynomial ℂ).natDegree = ℓ := by
          have hlt : (1 : Polynomial ℂ).natDegree < (Polynomial.X ^ ℓ : Polynomial ℂ).natDegree := by
            rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hℓ.pos
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg.le)
      have heval_mem (φ : G →* ℂˣ) : (φ x).val ∈ roots := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
          intro h0
          have hc := congrArg (fun P : Polynomial ℂ => P.coeff ℓ) h0
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
            Polynomial.coeff_zero, ↓reduceIte, ite_eq_right_iff.mpr fun h => (hℓ.ne_zero h).elim, sub_zero] at hc
          exact one_ne_zero hc)]
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hexpG x, map_one, Units.val_one]
      let res : (G →* ℂˣ) →* ℂˣ := MonoidHom.eval x
      have hker_eqv : (res.ker : Type _) ≃ ((G ⧸ H) →* ℂˣ) :=
        { toFun := fun φ => QuotientGroup.lift H φ.val fun g hg => by
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
            change φ.val (x ^ k) = 1
            rw [map_zpow, show φ.val x = 1 from φ.property, one_zpow]
          invFun := fun ψ => ⟨ψ.comp (QuotientGroup.mk' H), by
            change ψ (QuotientGroup.mk' H x) = 1
            rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_zpowers x), map_one]⟩
          left_inv := fun φ => Subtype.ext (MonoidHom.ext fun g => rfl)
          right_inv := fun ψ => MonoidHom.ext fun q => by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q; rfl }
      have hfin_ker : Finite res.ker := Finite.of_equiv _ hker_eqv.symm
      have hcard_ker : Nat.card res.ker = Nat.card ((G ⧸ H) →* ℂˣ) := Nat.card_congr hker_eqv
      have hfin_rng : Finite res.range := by
        refine Finite.of_injective (fun y : res.range => (⟨y.val.val, by
          obtain ⟨φ, hφ⟩ := y.property; rw [← hφ]; exact heval_mem φ⟩ : roots)) ?_
        intro a b hab
        exact Subtype.ext (Units.ext (congrArg Subtype.val hab))
      have hcard_rng : Nat.card res.range ≤ ℓ := by
        have hinj : Function.Injective (fun y : res.range => (⟨y.val.val, by
          obtain ⟨φ, hφ⟩ := y.property; rw [← hφ]; exact heval_mem φ⟩ : roots)) :=
          fun a b hab => Subtype.ext (Units.ext (congrArg Subtype.val hab))
        have h1 := Nat.card_le_card_of_injective _ hinj
        have h2 : Nat.card roots = roots.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        exact (h1.trans h2.le).trans hroots_card
      have hquot_rng : ((G →* ℂˣ) ⧸ res.ker) ≃* res.range :=
        QuotientGroup.quotientKerEquivRange res
      have hfin_quot : Finite ((G →* ℂˣ) ⧸ res.ker) := Finite.of_equiv _ hquot_rng.symm.toEquiv
      have hfin_G : Finite (G →* ℂˣ) :=
        Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := res.ker)).symm
      refine ⟨hfin_G, ?_⟩
      have hmul_hom : Nat.card (G →* ℂˣ) = Nat.card res.ker * Nat.card res.range := by
        rw [← Subgroup.card_mul_index res.ker, ← Nat.card_congr hquot_rng.toEquiv]
        rfl
      rw [hmul_hom, hcard_ker, ← hmul_card]
      exact Nat.mul_le_mul hcard_q hcard_rng

/-- Primitive `ℓ`-th root of unity in a finite field `k₀` when `ℓ ∣ Nat.card k₀ˣ`. -/
theorem exists_prim_root_finite {k₀ : Type*} [Field k₀] [Finite k₀] {ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hdvd : ℓ ∣ Nat.card k₀ˣ) :
    ∃ ζ : k₀ˣ, orderOf ζ = ℓ := by
  have : Fintype k₀ˣ := Fintype.ofFinite _
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [Nat.card_eq_fintype_card] at hdvd
  exact exists_prime_orderOf_dvd_card ℓ hdvd

/-- Primitive `ℓ`-th root of unity in an algebraically closed field of characteristic `0`. -/
theorem exists_prim_root_algClosed_charZero {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    ∃ ζ : Kˣ, orderOf ζ = ℓ := by
  let Q : Polynomial K := ∑ i ∈ Finset.range ℓ, Polynomial.X ^ i
  have hQ_deg : Q.degree ≠ 0 := by
    have hcoeff : Q.coeff (ℓ - 1) = 1 := by
      change (Polynomial.lcoeff K (ℓ - 1)) (∑ i ∈ Finset.range ℓ, Polynomial.X ^ i) = 1
      rw [map_sum]
      rw [Finset.sum_eq_single (ℓ - 1)]
      · change (Polynomial.X ^ (ℓ - 1) : Polynomial K).coeff (ℓ - 1) = 1
        rw [Polynomial.coeff_X_pow, ite_eq_left rfl]
      · intro b _ hb
        change (Polynomial.X ^ b : Polynomial K).coeff (ℓ - 1) = 0
        rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun e => (hb.symm e).elim]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.sub_lt hℓ.pos Nat.zero_lt_one))).elim
    have hle : ℓ - 1 ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    have hpos : 0 < Q.natDegree := lt_of_lt_of_le (Nat.sub_pos_of_lt hℓ.one_lt) hle
    intro h0
    have hnd0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q hQ_deg
  have hz_eval : ∑ i ∈ Finset.range ℓ, z ^ i = 0 := by
    have h1 : (Polynomial.evalRingHom z) Q = 0 := hz
    simpa only [Q, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X] using h1
  have hz_ne1 : z ≠ 1 := by
    intro h1
    rw [h1] at hz_eval
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hz_eval
    exact (Nat.cast_ne_zero.mpr hℓ.ne_zero) hz_eval
  have hz_pow : z ^ ℓ = 1 := by
    have hgeom : (z - 1) * ∑ i ∈ Finset.range ℓ, z ^ i = z ^ ℓ - 1 := by
      simpa [mul_comm] using geom_sum_mul z ℓ
    rw [hz_eval, mul_zero] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hz0 : z ≠ 0 := fun h0 => one_ne_zero (by rw [← hz_pow, h0, zero_pow hℓ.ne_zero])
  let ζ : Kˣ := Units.mk0 z hz0
  have hζ_pow : ζ ^ ℓ = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz_pow)
  have hζ_ne1 : ζ ≠ 1 := fun h1 => hz_ne1 (congrArg Units.val h1)
  refine ⟨ζ, ?_⟩
  rcases (Nat.dvd_prime hℓ).mp (orderOf_dvd_of_pow_eq_one hζ_pow) with h1 | hℓ'
  · exact (hζ_ne1 (orderOf_eq_one_iff.mp h1)).elim
  · exact hℓ'

end SharedCFTInfra

section KummerExistence

set_option maxHeartbeats 1200000 in
/-- Kummer existence when `ℓ ∣ Nat.card k₀ˣ` (base field already contains `μ_ℓ`):
every locally constant idele class character `χ` of exponent `ℓ` unramified on cofinite `U`
arises from a Kummer Galois character `η : Aut F →* k_algˣ` unramified on all of `U`. -/
theorem gl1_existence_prime_ne_char_roots
    (p l ℓ : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime]
    (hp_ne_l : p ≠ l) (hℓ : Nat.Prime ℓ) (hp_ne_ℓ : p ≠ ℓ)
    (F k_alg : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k_alg] [NormedAlgebra (Padic l) k_alg] [Algebra.IsAlgebraic (Padic l) k_alg]
    [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ)
    {k₀ : Type} [Field k₀] [Algebra k₀ F] [Algebra (RatFunc k₀) F]
    (h : IsGlobalFunctionField k₀ F)
    (hdvd_k₀ : ℓ ∣ Nat.card k₀ˣ)
    (W : PlaceF F → ValuationSubring (BF F))
    (hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
    (U : Set (GlobalFunctionFieldPlace k₀ F)) (hUc : Uᶜ.Finite)
    (χ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
    (hχ_lc : IsLocallyConstant χ)
    (hχ_prin : ∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = 1)
    (hχ_unram : ∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k₀ F v u) = 1)
    (hχ_pow : ∀ a : (FunctionFieldAdeleRing k₀ F)ˣ, χ a ^ ℓ = 1) :
    ∃ (L : IntermediateField F (BF F)) (_ : FiniteDimensional F L) (_ : IsGalois F L)
      (η : (BF F ≃ₐ[F] BF F) →* k_algˣ),
      (∀ g, g ∈ L.fixingSubgroup → η g = 1) ∧
      (∀ g, η g ^ ℓ = 1) ∧
      (∀ v ∈ U, ∀ s ∈ (W (placeEquiv h v)).inertiaSubgroup F, η s.val = 1) ∧
      (∀ v ∈ U, ∀ γ : (W (placeEquiv h v)).decompositionSubgroup F,
        (∀ x : W (placeEquiv h v), (W (placeEquiv h v)).valuation
          ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
        χ (ideleSingle k₀ F v (uniformizerAt h v)) = Units.map ι.toMonoidHom (η γ.val)) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have : CharP k₀ p :=
    ⟨fun n => by
      rw [← (algebraMap k₀ F).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff F p]⟩
  have : CharP (BF F) p := charP_of_injective_algebraMap (algebraMap F (BF F)).injective p
  have : Finite k₀ := h.1
  have : CharZero k_alg := RingHom.charZero ι.toRingHom
  obtain ⟨ζ_F, hζF_ord⟩ := exists_prim_root_finite hℓ hdvd_k₀
  obtain ⟨ζ_k, hζk_ord⟩ := exists_prim_root_algClosed_charZero (K := k_alg) hℓ
  have hζF_pow : ζ_F ^ ℓ = 1 := by rw [← hζF_ord]; exact pow_orderOf_eq_one ζ_F
  have hζk_pow : ζ_k ^ ℓ = 1 := by rw [← hζk_ord]; exact pow_orderOf_eq_one ζ_k
  -- Every `ℓ`-th root of unity in `BF F` is `algebraMap k₀ (BF F) (ζ_F ^ j)` for a unique `j : ZMod ℓ`!
  let embk : k₀ →+* BF F := (algebraMap F (BF F)).comp (algebraMap k₀ F)
  have hembk_inj : Function.Injective embk :=
    (algebraMap F (BF F)).injective.comp (algebraMap k₀ F).injective
  have hroot_mem (r : BF F) (hr : r ^ ℓ = 1) :
      ∃! j : ZMod ℓ, r = embk (ζ_F.val ^ j.val) := by
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let P : Polynomial (BF F) := Polynomial.X ^ ℓ - 1
    have hP_deg : P.natDegree = ℓ := by
      have hlt : (1 : Polynomial (BF F)).natDegree < (Polynomial.X ^ ℓ : Polynomial (BF F)).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hℓ.pos
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := fun h0 => hℓ.ne_zero (by rw [← hP_deg, h0, Polynomial.natDegree_zero])
    let fZ : ZMod ℓ → BF F := fun j => embk (ζ_F.val ^ j.val)
    have hfZ_inj : Function.Injective fZ := by
      intro a b hab
      have h1 : ζ_F ^ a.val = ζ_F ^ b.val := Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact hembk_inj hab)
      have h2 := pow_inj_mod.mp h1
      rw [hζF_ord] at h2
      exact (ZMod.val_injective ℓ) (by
        rw [Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at h2; exact h2)
    let S_r : Finset (BF F) := Finset.univ.image fZ
    have hSr_card : S_r.card = ℓ := by
      rw [Finset.card_image_of_injective _ hfZ_inj, Finset.card_univ, ZMod.card]
    have hSr_sub : ∀ e ∈ S_r, e ∈ P.roots := by
      intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, fZ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, hζF_pow, Units.val_one, one_pow, map_one]
    have hr_root : r ∈ P.roots := by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simpa [P] using sub_eq_zero.mpr hr
    have hr_in : r ∈ S_r := by
      by_contra hnot
      have hsub : (insert r S_r).val ≤ P.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro e he
        rcases Finset.mem_insert.mp he with rfl | hS'
        · exact hr_root
        · exact hSr_sub e hS'
      have hcard := (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)
      rw [Finset.insert_val_of_notMem hnot, Multiset.card_cons, Finset.card_val, hSr_card, hP_deg] at hcard
      omega
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr_in
    exact ⟨j, hj.symm, fun j' hj' => hfZ_inj (hj'.symm.trans hj.symm)⟩
  -- Build the Kummer character `kummer b : Aut F →* k_algˣ` for every `b : Fˣ`!
  have hkummer_build (b : Fˣ) :
      ∃ (L_b : IntermediateField F (BF F)) (_ : FiniteDimensional F L_b) (_ : IsGalois F L_b)
        (η_b : (BF F ≃ₐ[F] BF F) →* k_algˣ),
        (∀ g, g ∈ L_b.fixingSubgroup → η_b g = 1) ∧
        (∀ g, η_b g ^ ℓ = 1) ∧
        (∀ α : BF F, α ^ ℓ = algebraMap F (BF F) b.val →
          ∀ g : BF F ≃ₐ[F] BF F, ∀ j : ZMod ℓ, g α = embk (ζ_F.val ^ j.val) * α → η_b g = ζ_k ^ j.val) ∧
        (∀ v : GlobalFunctionFieldPlace k₀ F, b.val ∈ v.valSubring ∧ b⁻¹.val ∈ v.valSubring →
          ∀ s ∈ (W (placeEquiv h v)).inertiaSubgroup F, η_b s.val = 1) ∧
        (∀ v : GlobalFunctionFieldPlace k₀ F,
          (∃ c : v.localFieldˣ, c ^ ℓ = Units.map (algebraMap F v.localField).toMonoidHom b) →
          ∀ g : (W (placeEquiv h v)).decompositionSubgroup F, η_b g.val = 1) := by
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let P_b : Polynomial (BF F) := Polynomial.X ^ ℓ - Polynomial.C (algebraMap F (BF F) b.val)
    have hPb_deg : P_b.degree ≠ 0 := by
      have hlt : (Polynomial.C (algebraMap F (BF F) b.val)).natDegree < (Polynomial.X ^ ℓ : Polynomial (BF F)).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hℓ.pos
      have hnd : P_b.natDegree = ℓ := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
      have hpos := hℓ.pos
      omega
    obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root P_b hPb_deg
    have hα_pow : α ^ ℓ = algebraMap F (BF F) b.val := by
      simpa [P_b, Polynomial.IsRoot.def, sub_eq_zero] using hα_root
    have hα0 : α ≠ 0 := fun h0 => b.ne_zero ((algebraMap F (BF F)).injective (by
      rw [← hα_pow, h0, zero_pow hℓ.ne_zero, map_zero]))
    have hratio_pow (g : BF F ≃ₐ[F] BF F) : (g α / α) ^ ℓ = 1 := by
      rw [div_pow, ← map_pow, hα_pow, g.commutes, div_self ((map_ne_zero _).mpr b.ne_zero)]
    let expOf (g : BF F ≃ₐ[F] BF F) : ZMod ℓ := (hroot_mem (g α / α) (hratio_pow g)).choose
    have hexp_spec (g : BF F ≃ₐ[F] BF F) : g α = embk (ζ_F.val ^ (expOf g).val) * α := by
      have h1 : g α / α = embk (ζ_F.val ^ (expOf g).val) :=
        (hroot_mem (g α / α) (hratio_pow g)).choose_spec.1
      rw [← h1, div_mul_cancel₀ _ hα0]
    have hexp_add (g₁ g₂ : BF F ≃ₐ[F] BF F) : expOf (g₁ * g₂) = expOf g₁ + expOf g₂ := by
      symm
      apply (hroot_mem ((g₁ * g₂) α / α) (hratio_pow (g₁ * g₂))).choose_spec.2
      change g₁ (g₂ α) / α = embk (ζ_F.val ^ (expOf g₁ + expOf g₂).val)
      rw [hexp_spec g₂, map_mul, show g₁ (embk (ζ_F.val ^ (expOf g₂).val)) = embk (ζ_F.val ^ (expOf g₂).val) from
        g₁.commutes (algebraMap k₀ F (ζ_F.val ^ (expOf g₂).val)), hexp_spec g₁,
        ← mul_assoc, mul_div_cancel_right₀ _ hα0, ← map_mul, ← pow_add]
      congr 1
      have hmod : (expOf g₁).val + (expOf g₂).val ≡ (expOf g₁ + expOf g₂).val [MOD ℓ] := by
        rw [ZMod.val_add]; exact (Nat.mod_modEq _ _).symm
      have hpow_eq : ζ_F ^ ((expOf g₂).val + (expOf g₁).val) = ζ_F ^ (expOf g₁ + expOf g₂).val := by
        rw [add_comm, pow_inj_mod, hζF_ord]; exact hmod
      simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hpow_eq
    let η_b : (BF F ≃ₐ[F] BF F) →* k_algˣ :=
      { toFun := fun g => ζ_k ^ (expOf g).val
        map_one' := by
          have h0 : expOf 1 = 0 := by
            symm
            apply (hroot_mem ((1 : BF F ≃ₐ[F] BF F) α / α) (hratio_pow 1)).choose_spec.2
            simp [div_self hα0]
          rw [h0, ZMod.val_zero, pow_zero]
        map_mul' := fun g₁ g₂ => by
          rw [hexp_add, ← pow_add]
          have hmod : (expOf g₁ + expOf g₂).val ≡ (expOf g₁).val + (expOf g₂).val [MOD ℓ] := by
            rw [ZMod.val_add]; exact Nat.mod_modEq _ _
          rw [pow_inj_mod, hζk_ord]; exact hmod }
    let L_b : IntermediateField F (BF F) := IntermediateField.adjoin F ({α} : Set (BF F))
    have hLb_fd : FiniteDimensional F L_b :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
    have hα_sep : IsSeparable F α := by
      -- `X^ℓ - b` has derivative `ℓ * X^{ℓ-1}`, nonzero at `α` since `ℓ ≠ p` and `α ≠ 0`!
      have hℓ_ne_F : (ℓ : F) ≠ 0 := by
        intro h0
        have hdvd := (CharP.cast_eq_zero_iff F p ℓ).mp h0
        rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | heq
        · exact hp.out.ne_one h1
        · exact hp_ne_ℓ heq
      let Q_F : Polynomial F := Polynomial.X ^ ℓ - Polynomial.C b.val
      have hQF_eval : Polynomial.aeval α Q_F = 0 := by
        simp [Q_F, hα_pow]
      have hQF_sep : Q_F.Separable := by
        have hderiv : Polynomial.derivative Q_F = Polynomial.C (ℓ : F) * Polynomial.X ^ (ℓ - 1) := by
          simp [Q_F, Polynomial.derivative_X_pow]
        rw [Polynomial.Separable, hderiv]
        refine ⟨-Polynomial.C (b.val⁻¹), Polynomial.C ((ℓ : F)⁻¹ * b.val⁻¹) * Polynomial.X, ?_⟩
        have h1 : Polynomial.C ((ℓ : F)⁻¹ * b.val⁻¹) * Polynomial.X * (Polynomial.C (ℓ : F) * Polynomial.X ^ (ℓ - 1)) =
            Polynomial.C b.val⁻¹ * Polynomial.X ^ ℓ := by
          have hpow : Polynomial.X * Polynomial.X ^ (ℓ - 1) = (Polynomial.X : Polynomial F) ^ ℓ := by
            rw [← pow_succ', Nat.sub_add_cancel hℓ.pos]
          calc Polynomial.C ((ℓ : F)⁻¹ * b.val⁻¹) * Polynomial.X * (Polynomial.C (ℓ : F) * Polynomial.X ^ (ℓ - 1))
              = (Polynomial.C ((ℓ : F)⁻¹ * b.val⁻¹) * Polynomial.C (ℓ : F)) * (Polynomial.X * Polynomial.X ^ (ℓ - 1)) := by ring
            _ = Polynomial.C b.val⁻¹ * Polynomial.X ^ ℓ := by
                rw [hpow, ← map_mul, mul_right_comm, inv_mul_cancel₀ hℓ_ne_F, one_mul]
        rw [h1]
        simp only [Q_F, neg_mul, mul_sub, ← map_mul, inv_mul_cancel₀ b.ne_zero, map_one]
        ring
      exact hQF_sep.of_dvd (minpoly.dvd F α hQF_eval)
    have hLb_sep : Algebra.IsSeparable F L_b :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F (BF F)).mpr hα_sep
    have hLb_norm : Normal F L_b := by
      rw [IntermediateField.normal_iff_forall_map_le]
      intro σ
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      rw [Set.mem_singleton_iff.mp hx]
      have hrat : (σ α / α) ^ ℓ = 1 := by
        rw [div_pow, ← map_pow, hα_pow, σ.commutes, div_self ((map_ne_zero _).mpr b.ne_zero)]
      obtain ⟨j, hj, _⟩ := hroot_mem (σ α / α) hrat
      have hσα : σ α = embk (ζ_F.val ^ j.val) * α := by rw [← hj, div_mul_cancel₀ _ hα0]
      rw [hσα]
      exact mul_mem (IntermediateField.algebraMap_mem L_b (algebraMap k₀ F (ζ_F.val ^ j.val)))
        (IntermediateField.subset_adjoin F {α} rfl)
    have hLb_gal : IsGalois F L_b := ⟨⟩
    refine ⟨L_b, hLb_fd, hLb_gal, η_b, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      have hgα : g α = α := (IntermediateField.mem_fixingSubgroup_iff L_b g).mp hg α
        (IntermediateField.subset_adjoin F {α} rfl)
      have h0 : expOf g = 0 := by
        symm
        apply (hroot_mem (g α / α) (hratio_pow g)).choose_spec.2
        simp [hgα, div_self hα0]
      change ζ_k ^ (expOf g).val = 1
      rw [h0, ZMod.val_zero, pow_zero]
    · intro g
      change (ζ_k ^ (expOf g).val) ^ ℓ = 1
      rw [← pow_mul, mul_comm, pow_mul, hζk_pow, one_pow]
    · intro α' hα'_pow g j hj
      have hrat_pow : (α' / α) ^ ℓ = 1 := by
        rw [div_pow, hα'_pow, hα_pow, div_self ((map_ne_zero _).mpr b.ne_zero)]
      obtain ⟨m, hm, _⟩ := hroot_mem (α' / α) hrat_pow
      have hα'_eq : α' = embk (ζ_F.val ^ m.val) * α := by rw [← hm, div_mul_cancel₀ _ hα0]
      have hgα' : g α' = embk (ζ_F.val ^ m.val) * g α := by
        rw [hα'_eq, map_mul]
        dsimp only [embk]
        rw [RingHom.comp_apply, g.commutes (algebraMap k₀ F (ζ_F.val ^ m.val))]
      have hgj : g α = embk (ζ_F.val ^ j.val) * α := by
        have hne : embk (ζ_F.val ^ m.val) ≠ 0 :=
          (map_ne_zero embk).mpr (pow_ne_zero _ ζ_F.ne_zero)
        apply mul_left_cancel₀ hne
        rw [← hgα', hj, hα'_eq, mul_left_comm]
      have heq_j : expOf g = j := by
        symm
        apply (hroot_mem (g α / α) (hratio_pow g)).choose_spec.2
        rw [hgj, mul_div_cancel_right₀ _ hα0]
      change ζ_k ^ (expOf g).val = ζ_k ^ j.val
      rw [heq_j]
    · intro v ⟨hb_mem, hbi_mem⟩ s hs
      let V := W (placeEquiv h v)
      have hb_val : V.valuation (algebraMap F (BF F) b.val) = 1 := by
        have hle1 : V.valuation (algebraMap F (BF F) b.val) ≤ 1 := by
          rw [V.valuation_le_one_iff]
          change b.val ∈ (placeEquiv h v).val at hb_mem
          rw [← hW (placeEquiv h v)] at hb_mem; exact hb_mem
        have hle2 : V.valuation (algebraMap F (BF F) b.val)⁻¹ ≤ 1 := by
          rw [← map_inv₀, V.valuation_le_one_iff]
          change b⁻¹.val ∈ (placeEquiv h v).val at hbi_mem
          rw [Units.val_inv_eq_inv_val, ← hW (placeEquiv h v)] at hbi_mem; exact hbi_mem
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr b.ne_zero)))] at hle2
        exact le_antisymm hle1 hle2
      have hα_val : V.valuation α = 1 := by
        have h1 : V.valuation α ^ ℓ = 1 := by rw [← map_pow, hα_pow, hb_val]
        exact (pow_eq_one_iff_of_nonneg zero_le hℓ.ne_zero).mp h1
      have hα_mem : α ∈ V := (V.valuation_le_one_iff α).mp hα_val.le
      have hs_lt : V.valuation (s.val α - α) < 1 := by
        have hr : IsLocalRing.residue V (s • ⟨α, hα_mem⟩) = IsLocalRing.residue V ⟨α, hα_mem⟩ := by
          have h1 : MulSemiringAction.toRingAut (V.decompositionSubgroup F) (IsLocalRing.ResidueField V) s = 1 := hs
          exact congrArg (fun f : IsLocalRing.ResidueField V ≃+* IsLocalRing.ResidueField V =>
            f (IsLocalRing.residue V ⟨α, hα_mem⟩)) h1
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff] at hr
        exact hr
      have hexp0 : expOf s.val = 0 := by
        by_contra hne
        have hζ_ne1 : ζ_F.val ^ (expOf s.val).val ≠ 1 := by
          intro h1
          have h2 : ζ_F ^ (expOf s.val).val = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h1)
          have hdvd := orderOf_dvd_of_pow_eq_one h2
          rw [hζF_ord] at hdvd
          have hlt := (expOf s.val).val_lt
          have h0 : (expOf s.val).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
          exact hne ((ZMod.val_eq_zero _).mp h0)
        have hdiff_val : V.valuation (s.val α - α) = 1 := by
          rw [hexp_spec s.val, show embk (ζ_F.val ^ (expOf s.val).val) * α - α =
            embk (ζ_F.val ^ (expOf s.val).val - 1) * α by rw [map_sub, map_one]; ring,
            map_mul, hα_val, mul_one]
          have hne0 : ζ_F.val ^ (expOf s.val).val - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne1
          have htriv : v.valSubring.valuation (algebraMap k₀ F (ζ_F.val ^ (expOf s.val).val - 1)) = 1 :=
            v.isTrivialOn.eq_one _ hne0
          have hle1 : V.valuation (embk (ζ_F.val ^ (expOf s.val).val - 1)) ≤ 1 := by
            rw [V.valuation_le_one_iff]
            have hm : algebraMap k₀ F (ζ_F.val ^ (expOf s.val).val - 1) ∈ (placeEquiv h v).val :=
              (v.valSubring.valuation_le_one_iff _).mp htriv.le
            rw [← hW (placeEquiv h v)] at hm; exact hm
          have hle2 : V.valuation (embk (ζ_F.val ^ (expOf s.val).val - 1))⁻¹ ≤ 1 := by
            rw [← map_inv₀, V.valuation_le_one_iff]
            have hm : (algebraMap k₀ F (ζ_F.val ^ (expOf s.val).val - 1))⁻¹ ∈ (placeEquiv h v).val := by
              change (algebraMap k₀ F (ζ_F.val ^ (expOf s.val).val - 1))⁻¹ ∈ v.valSubring
              rw [← v.valSubring.valuation_le_one_iff, map_inv₀, htriv, inv_one]
            rw [← hW (placeEquiv h v)] at hm
            change algebraMap F (BF F) ((algebraMap k₀ F (ζ_F.val ^ (expOf s.val).val - 1))⁻¹) ∈ V at hm
            rwa [← map_inv₀] at hm
          rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero embk).mpr hne0)))] at hle2
          exact le_antisymm hle1 hle2
        exact hs_lt.ne hdiff_val
      change ζ_k ^ (expOf s.val).val = 1
      rw [hexp0, ZMod.val_zero, pow_zero]
    · intro v ⟨c, hc⟩ g
      let pv := placeEquiv h v
      let V := W pv
      obtain ⟨ι_v, hιv_cont, hιv_alg, _, _, hιv_base⟩ := exists_localEmbed_self h v V (hW pv)
      have hpow_V : (ι_v c.val) ^ ℓ = (incV V α) ^ ℓ := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hc]
        change ι_v (algebraMap F v.localField b.val) = (LB4.inc V α) ^ ℓ
        rw [hιv_alg b.val, ← map_pow, hα_pow]; rfl
      have hrat_V : (incV V α / ι_v c.val) ^ ℓ = 1 := by
        rw [div_pow, ← hpow_V, div_self (pow_ne_zero ℓ ((map_ne_zero ι_v).mpr c.ne_zero))]
      -- `incV V α / ι_v c.val` is an `ℓ`-th root of unity in `Ev V`, hence equals `incV V (embk (ζ_F ^ m))`!
      have hroot_V : ∃ m : ZMod ℓ, incV V α / ι_v c.val = incV V (embk (ζ_F.val ^ m.val)) := by
        let P : Polynomial (Ev V) := Polynomial.X ^ ℓ - 1
        have hP_deg : P.natDegree = ℓ := by
          have hlt : (1 : Polynomial (Ev V)).natDegree < (Polynomial.X ^ ℓ : Polynomial (Ev V)).natDegree := by
            rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hℓ.pos
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
        have hP_ne : P ≠ 0 := fun h0 => hℓ.ne_zero (by rw [← hP_deg, h0, Polynomial.natDegree_zero])
        let fE : ZMod ℓ → Ev V := fun j => incV V (embk (ζ_F.val ^ j.val))
        have hfE_inj : Function.Injective fE := fun a b hab => by
          have h1 : ζ_F ^ a.val = ζ_F ^ b.val := Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
            exact hembk_inj ((LB4.inc V).injective hab))
          have h2 := pow_inj_mod.mp h1
          rw [hζF_ord] at h2
          exact (ZMod.val_injective ℓ) (by
            rw [Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at h2; exact h2)
        let S_e : Finset (Ev V) := Finset.univ.image fE
        have hSe_card : S_e.card = ℓ := by
          rw [Finset.card_image_of_injective _ hfE_inj, Finset.card_univ, ZMod.card]
        have hr_in : incV V α / ι_v c.val ∈ S_e := by
          by_contra hnot
          have hsub : (insert (incV V α / ι_v c.val) S_e).val ≤ P.roots := by
            rw [Multiset.le_iff_subset (Finset.nodup _)]
            intro e he
            rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
            rcases Finset.mem_insert.mp he with rfl | hS'
            · simpa [P] using sub_eq_zero.mpr hrat_V
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS'
              simp only [P, fE, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
              change (LB4.inc V (embk (ζ_F.val ^ j.val))) ^ ℓ = 1
              rw [← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val,
                hζF_pow, Units.val_one, one_pow, map_one, map_one]
          have hcard := (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)
          rw [Finset.insert_val_of_notMem hnot, Multiset.card_cons, Finset.card_val, hSe_card, hP_deg] at hcard
          omega
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hr_in
        exact ⟨m, hm.symm⟩
      obtain ⟨m, hm⟩ := hroot_V
      have hα_in_base : incV V α ∈ closure (Set.range fun t : F => incV V (algebraMap F (BF F) t)) := by
        have h1 : incV V α = ι_v (algebraMap F v.localField (algebraMap k₀ F (ζ_F.val ^ m.val)) * c.val) := by
          rw [map_mul, hιv_alg]
          have hhm : incV V α = incV V (embk (ζ_F.val ^ m.val)) * ι_v c.val := by
            rw [← hm, div_mul_cancel₀ _ ((map_ne_zero ι_v).mpr c.ne_zero)]
          exact hhm
        rw [h1]; exact hιv_base _
      obtain ⟨τ, hτ_cont, hτ_eq⟩ := TorD.compDec (v := pv) (V := V) (hW pv) g
      have hτ_fix_base : ∀ z ∈ closure (Set.range fun t : F => incV V (algebraMap F (BF F) t)), τ z = z := by
        intro z hz
        have hcl : IsClosed {w : Ev V | τ w = w} := isClosed_eq hτ_cont continuous_id
        refine closure_minimal ?_ hcl hz
        rintro _ ⟨t, rfl⟩
        change τ (TMA.coeV V (algebraMap F (BF F) t)) = TMA.coeV V (algebraMap F (BF F) t)
        rw [hτ_eq (algebraMap F (BF F) t), g.val.commutes t]
      have hα_fix : g.val α = α := by
        apply (LB4.inc V).injective
        change TMA.coeV V (g.val α) = TMA.coeV V α
        rw [← hτ_eq α]
        exact hτ_fix_base (incV V α) hα_in_base
      have h0 : expOf g.val = 0 := by
        symm
        apply (hroot_mem (g.val α / α) (hratio_pow g.val)).choose_spec.2
        simp [hα_fix, div_self hα0]
      change ζ_k ^ (expOf g.val).val = 1
      rw [h0, ZMod.val_zero, pow_zero]
  choose L_k hLk_fd hLk_gal η_k hηk_fac hηk_pow hηk_char hηk_unram hηk_split using hkummer_build
  have hηk_mul (b₁ b₂ : Fˣ) (g : BF F ≃ₐ[F] BF F) : η_k (b₁ * b₂) g = η_k b₁ g * η_k b₂ g := by
    have hex (b : Fˣ) : ∃ α : BF F, α ^ ℓ = algebraMap F (BF F) b.val := by
      let P : Polynomial (BF F) := Polynomial.X ^ ℓ - Polynomial.C (algebraMap F (BF F) b.val)
      have hdeg : P.degree ≠ 0 := by
        have hlt : (Polynomial.C (algebraMap F (BF F) b.val)).natDegree < (Polynomial.X ^ ℓ : Polynomial (BF F)).natDegree := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hℓ.pos
        have hnd : P.natDegree = ℓ := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
        intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; have hpos := hℓ.pos; omega
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg
      exact ⟨α, by simpa [P, Polynomial.IsRoot.def, sub_eq_zero] using hα⟩
    obtain ⟨α₁, hα₁⟩ := hex b₁
    obtain ⟨α₂, hα₂⟩ := hex b₂
    have hα₁0 : α₁ ≠ 0 := fun h0 => b₁.ne_zero ((algebraMap F (BF F)).injective (by rw [← hα₁, h0, zero_pow hℓ.ne_zero, map_zero]))
    have hα₂0 : α₂ ≠ 0 := fun h0 => b₂.ne_zero ((algebraMap F (BF F)).injective (by rw [← hα₂, h0, zero_pow hℓ.ne_zero, map_zero]))
    have hr₁ : (g α₁ / α₁) ^ ℓ = 1 := by rw [div_pow, ← map_pow, hα₁, g.commutes, div_self ((map_ne_zero _).mpr b₁.ne_zero)]
    have hr₂ : (g α₂ / α₂) ^ ℓ = 1 := by rw [div_pow, ← map_pow, hα₂, g.commutes, div_self ((map_ne_zero _).mpr b₂.ne_zero)]
    obtain ⟨j₁, hj₁, _⟩ := hroot_mem _ hr₁
    obtain ⟨j₂, hj₂, _⟩ := hroot_mem _ hr₂
    have hg₁ : g α₁ = embk (ζ_F.val ^ j₁.val) * α₁ := by rw [← hj₁, div_mul_cancel₀ _ hα₁0]
    have hg₂ : g α₂ = embk (ζ_F.val ^ j₂.val) * α₂ := by rw [← hj₂, div_mul_cancel₀ _ hα₂0]
    have hα₁₂ : (α₁ * α₂) ^ ℓ = algebraMap F (BF F) (b₁ * b₂).val := by rw [mul_pow, hα₁, hα₂, Units.val_mul, map_mul]
    have hg₁₂ : g (α₁ * α₂) = embk (ζ_F.val ^ (j₁ + j₂).val) * (α₁ * α₂) := by
      have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      rw [map_mul, hg₁, hg₂, mul_mul_mul_comm, ← map_mul, ← pow_add]
      congr 2
      have hmod : j₁.val + j₂.val ≡ (j₁ + j₂).val [MOD ℓ] := by rw [ZMod.val_add]; exact (Nat.mod_modEq _ _).symm
      have hpow_eq : ζ_F ^ (j₁.val + j₂.val) = ζ_F ^ (j₁ + j₂).val := by rw [pow_inj_mod, hζF_ord]; exact hmod
      simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hpow_eq
    rw [hηk_char b₁ α₁ hα₁ g j₁ hg₁, hηk_char b₂ α₂ hα₂ g j₂ hg₂, hηk_char (b₁ * b₂) (α₁ * α₂) hα₁₂ g (j₁ + j₂) hg₁₂, ← pow_add]
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hmod : (j₁ + j₂).val ≡ j₁.val + j₂.val [MOD ℓ] := by rw [ZMod.val_add]; exact Nat.mod_modEq _ _
    rw [pow_inj_mod, hζk_ord]; exact hmod
  -- Core counting lemma for ANY nonempty `S ⊇ Uᶜ` with `Pic(O_S) = 0`:
  -- produces `b ∈ sUnits h S` whose Kummer character `η_k b` matches `χ` on `Sᶜ`!
  have hsolve_S (S : Finset (GlobalFunctionFieldPlace k₀ F))
      (hS_ne : S.Nonempty) (hUcS : Uᶜ ⊆ (S : Set (GlobalFunctionFieldPlace k₀ F)))
      (hS_pic : ∀ D : GlobalFunctionFieldPlace k₀ F →₀ ℤ,
        ∃ x : Fˣ, ∀ v ∉ S, divisor h (diagonalUnitsEmbedding h x) v = D v) :
      ∃ b : sUnits h S,
        ∀ v ∉ S, ∀ γ : (W (placeEquiv h v)).decompositionSubgroup F,
          (∀ x : W (placeEquiv h v), (W (placeEquiv h v)).valuation
            ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
          χ (ideleSingle k₀ F v (uniformizerAt h v)) = Units.map ι.toMonoidHom (η_k b.val γ.val) := by
    let Sc : Set (GlobalFunctionFieldPlace k₀ F) := (S : Set (GlobalFunctionFieldPlace k₀ F))ᶜ
    have hSc_fin : Scᶜ.Finite := by rw [compl_compl]; exact S.finite_toSet
    -- For each `b : sUnits h S`, `η_k b.val` is unramified on `Sc`, so get its reciprocity char `χ_b`!
    have hrec_b (b : sUnits h S) :=
      reciprocityChar_of_finite_galois p l hp_ne_l F k_alg ι h (L_k b.val) W hW Sc hSc_fin (η_k b.val)
        (hηk_fac b.val) (fun v hv s hs => by
          have hv0 : ordAt h v (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v) = 0 := b.property v hv
          have hlu : ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v ∈ localUnits v :=
            (ordAt_eq_zero_iff h v _).mp hv0
          exact hηk_unram b.val v ⟨(v.mem_localIntegers_iff b.val.val).mp hlu.1,
            (v.mem_localIntegers_iff b.val⁻¹.val).mp hlu.2⟩ s hs)
    choose χ_b hχb_lc hχb_prin hχb_unram hχb_frob using hrec_b
    -- `χ_b b` has exponent `ℓ` (by Weak Approximation on `Sc`!)
    have hχb_pow (b : sUnits h S) (a : (FunctionFieldAdeleRing k₀ F)ˣ) : χ_b b a ^ ℓ = 1 := by
      let ψ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ :=
        { toFun := fun x => χ_b b x ^ ℓ
          map_one' := by simp
          map_mul' := fun x y => by rw [map_mul, mul_pow] }
      exact idele_char_eq_one_of_cofinite_vanish (χ := ψ) h hSc_fin
        ((hχb_lc b).comp (fun z : ℂˣ => z ^ ℓ))
        (fun x => by change χ_b b (diagonalUnitsEmbedding h x) ^ ℓ = 1; rw [hχb_prin b x, one_pow])
        (fun v hvSc u => by
          let k_ord := ordAt h v u
          let u0 : v.localFieldˣ := u * ((uniformizerAt h v) ^ k_ord)⁻¹
          have hu0 : u0 ∈ localUnits v := by
            rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
          have hsplit : u = (uniformizerAt h v) ^ k_ord * u0 := by simp [u0]
          change χ_b b (ideleSingle k₀ F v u) ^ ℓ = 1
          rw [hsplit, map_mul, map_zpow, map_mul, map_zpow, hχb_unram b v hvSc u0 hu0, mul_one]
          have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
          obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv h v)
          obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv h v)) (hW _)
          let sD : (W (placeEquiv h v)).decompositionSubgroup F :=
            ⟨s, TorD.preservesVal fun x hx => (hs_stab x).mpr hx⟩
          have hsD_frob : ∀ x : W (placeEquiv h v), (W (placeEquiv h v)).valuation
              ((sD⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1 := by
            intro x
            have h1 := hs_frob (s.symm x.val) (by
              have h2 := hs_stab (s.symm x.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp x.property)
            rw [AlgEquiv.apply_symm_apply] at h1
            change (W (placeEquiv h v)).valuation (s.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1
            rw [← Valuation.map_neg, neg_sub]; exact h1
          rw [hχb_frob b v hvSc sD hsD_frob, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
            zpow_natCast, ← map_pow, hηk_pow b.val sD.val, map_one, one_zpow]) a
    -- Define `I_S := level S ⊤` and quotient `Q_S := (∀ v : S, v.localFieldˣ ⧸ P_v) ⧸ img(O_Sˣ)`!
    let P_loc (v : GlobalFunctionFieldPlace k₀ F) : Subgroup v.localFieldˣ :=
      (powMonoidHom ℓ : v.localFieldˣ →* v.localFieldˣ).range
    let ProdQ := ∀ v : S, v.val.localFieldˣ ⧸ P_loc v.val
    let : CommGroup ProdQ := Pi.commGroup
    have hProdQ_fin : Finite ProdQ := by
      have : ∀ v : S, Finite (v.val.localFieldˣ ⧸ P_loc v.val) := fun v => by
        have hcard := (local_kummer_quotient_card h hℓ hp_ne_ℓ hdvd_k₀ v.val).2
        exact (Nat.card_pos_iff.mp (hcard.symm ▸ pow_pos hℓ.pos 2)).2
      exact Pi.finite
    have hProdQ_card : Nat.card ProdQ = ℓ ^ (2 * S.card) := by
      rw [Nat.card_pi]
      have hfac (v : S) : Nat.card (v.val.localFieldˣ ⧸ P_loc v.val) = ℓ ^ 2 :=
        (local_kummer_quotient_card h hℓ hp_ne_ℓ hdvd_k₀ v.val).2
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
    let diagQ : sUnits h S →* ProdQ :=
      { toFun := fun b v => QuotientGroup.mk' (P_loc v.val) (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v.val)
        map_one' := by funext v; simp only [Subgroup.coe_one, map_one]; rfl
        map_mul' := fun b₁ b₂ => by
          funext v
          rw [Subgroup.coe_mul, map_mul, map_mul]
          exact map_mul (QuotientGroup.mk' (P_loc v.val)) _ _ }
    -- Prove `diagQ.ker = (powMonoidHom ℓ : sUnits h S →* sUnits h S).range` (`K_{S,ℓ} = (O_Sˣ)^ℓ`)!!
    let PS : Subgroup (sUnits h S) := (powMonoidHom ℓ : sUnits h S →* sUnits h S).range
    have hdiagQ_ker : diagQ.ker = PS := by
      apply le_antisymm
      · intro b hb
        -- For every `v ∈ S`, `b.val` is an `ℓ`-th power in `v.localFieldˣ`, so `η_k b.val` vanishes on `D_v`!
        have hb_split (v : GlobalFunctionFieldPlace k₀ F) (hvS : v ∈ S) :
            ∃ c : v.localFieldˣ, c ^ ℓ = Units.map (algebraMap F v.localField).toMonoidHom b.val := by
          have h1 := congrFun hb ⟨v, hvS⟩
          change QuotientGroup.mk' (P_loc v) (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v) = 1 at h1
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
          exact h1
        -- So `η_k b.val` is unramified EVERYWHERE (`U = univ`), and vanishes on `D_v` for all `v ∈ S`!
        -- Therefore `χ_b b` is unramified on `Sc` AND vanishes on `v.localFieldˣ` for all `v ∈ S`!
        -- Wait: `χ_b b` equals `χ_b_univ` (from `reciprocityChar_of_finite_galois` with `U = univ`)!
        obtain ⟨χ_u, hχu_lc, hχu_prin, hχu_unram, hχu_frob⟩ :=
          reciprocityChar_of_finite_galois p l hp_ne_l F k_alg ι h (L_k b.val) W hW Set.univ
            (by simp) (η_k b.val) (hηk_fac b.val) (fun v _ s hs => by
              by_cases hvS : v ∈ S
              · exact hηk_split b.val v (hb_split v hvS) s
              · have hv0 : ordAt h v (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v) = 0 := b.property v hvS
                have hlu := (ordAt_eq_zero_iff h v _).mp hv0
                exact hηk_unram b.val v ⟨(v.mem_localIntegers_iff b.val.val).mp hlu.1,
                  (v.mem_localIntegers_iff b.val⁻¹.val).mp hlu.2⟩ s hs)
        -- `χ_u` vanishes on ALL of `I_S` (`localUnits` outside `S`, and ALL of `v.localFieldˣ` for `v ∈ S`)!
        have hχu_S (v : GlobalFunctionFieldPlace k₀ F) (hvS : v ∈ S) (u : v.localFieldˣ) :
            χ_u (ideleSingle k₀ F v u) = 1 := by
          let k_ord := ordAt h v u
          let u0 : v.localFieldˣ := u * ((uniformizerAt h v) ^ k_ord)⁻¹
          have hu0 : u0 ∈ localUnits v := by
            rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
          have hsplit : u = (uniformizerAt h v) ^ k_ord * u0 := by simp [u0]
          rw [hsplit, map_mul, map_zpow, map_mul, map_zpow, hχu_unram v (Set.mem_univ v) u0 hu0, mul_one]
          have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
          obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv h v)
          obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv h v)) (hW _)
          let sD : (W (placeEquiv h v)).decompositionSubgroup F :=
            ⟨s, TorD.preservesVal fun x hx => (hs_stab x).mpr hx⟩
          have hsD_frob : ∀ x : W (placeEquiv h v), (W (placeEquiv h v)).valuation
              ((sD⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1 := by
            intro x
            have h1 := hs_frob (s.symm x.val) (by
              have h2 := hs_stab (s.symm x.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp x.property)
            rw [AlgEquiv.apply_symm_apply] at h1
            change (W (placeEquiv h v)).valuation (s.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1
            rw [← Valuation.map_neg, neg_sub]; exact h1
          rw [hχu_frob v (Set.mem_univ v) sD hsD_frob, hηk_split b.val v (hb_split v hvS) sD, map_one, one_zpow]
        -- Since `Pic(O_S) = 0`, `A_Fˣ = Fˣ · I_S`, and `χ_u` vanishes on `Fˣ` and on `I_S`, so `χ_u = 1`!
        have hχu_one (a : (FunctionFieldAdeleRing k₀ F)ˣ) : χ_u a = 1 := by
          obtain ⟨x, hx⟩ := hS_pic (divisor h a)
          let a₁ := a * (diagonalUnitsEmbedding h x)⁻¹
          have hχ_eq : χ_u a₁ = χ_u a := by rw [map_mul, map_inv, hχu_prin x, inv_one, mul_one]
          let a₂ := a₁ * (∏ v ∈ S, ideleSingle k₀ F v (ideleGroupEquiv k₀ F a₁ v))⁻¹
          have hχ_eq2 : χ_u a₂ = χ_u a₁ := by
            rw [map_mul, map_inv, map_prod, Finset.prod_eq_one fun v hv => hχu_S v hv _, inv_one, mul_one]
          have ha₂_lu : ∀ v, ideleGroupEquiv k₀ F a₂ v ∈ localUnits v := by
            intro v
            have hdiv := idele_div_finset_prod S a₁
            by_cases hvS : v ∈ S
            · rw [hdiv.1 v hvS]; exact (localUnits v).one_mem
            · rw [hdiv.2 v hvS, ← ordAt_eq_zero_iff h v]
              change ordAt h v (ideleGroupEquiv k₀ F a v * (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h x) v)⁻¹) = 0
              rw [ordAt_mul, ordAt_inv_eq h v, ← divisor_apply, ← divisor_apply, hx v hvS, add_neg_cancel]
          -- `a₂ ∈ integralUnits k₀ F`: vanish on `a₂` using `exists_cong_kernel_of_locallyConstant` with `U = univ`!
          obtain ⟨n, hn, _, hvan⟩ := exists_cong_kernel_of_locallyConstant h hχu_lc
            (fun v _ u hu => hχu_unram v (Set.mem_univ v) u hu)
          rw [← hχ_eq, ← hχ_eq2]
          apply hvan a₂
          intro v
          rw [hn v (Set.mem_univ v)]
          exact ⟨ha₂_lu v, fun h0 => (Nat.not_lt_zero 0 h0).elim⟩
        -- By Chebotarev faithfulness, `η_k b.val = 1`!
        have hη_one : ∀ g : BF F ≃ₐ[F] BF F, η_k b.val g = 1 :=
          galois_char_eq_one_of_frob_one p F k_alg (L_k b.val) W hW Set.univ (by simp) (η_k b.val)
            (hηk_fac b.val) fun pv _ γ hγ => by
              revert γ hγ
              rw [← (placeEquiv h).apply_symm_apply pv]
              intro γ hγ
              have h1 := hχu_frob ((placeEquiv h).symm pv) (Set.mem_univ _) γ hγ
              rw [hχu_one] at h1
              exact Units.ext (ι.injective (by
                have h2 := congrArg Units.val h1.symm
                simpa using h2))
        -- Hence `b.val` is an `ℓ`-th power in `Fˣ`, hence in `sUnits h S`!
        let P : Polynomial (BF F) := Polynomial.X ^ ℓ - Polynomial.C (algebraMap F (BF F) b.val.val)
        have hdeg : P.degree ≠ 0 := by
          have hlt : (Polynomial.C (algebraMap F (BF F) b.val.val)).natDegree < (Polynomial.X ^ ℓ : Polynomial (BF F)).natDegree := by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hℓ.pos
          have hnd : P.natDegree = ℓ := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
          intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; have hpos := hℓ.pos; omega
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg
        have hα_pow : α ^ ℓ = algebraMap F (BF F) b.val.val := by
          simpa [P, Polynomial.IsRoot.def, sub_eq_zero] using hα
        have hα0 : α ≠ 0 := fun h0 => b.val.ne_zero ((algebraMap F (BF F)).injective (by rw [← hα_pow, h0, zero_pow hℓ.ne_zero, map_zero]))
        have hα_fix : ∀ g : BF F ≃ₐ[F] BF F, g α = α := by
          intro g
          have hr : (g α / α) ^ ℓ = 1 := by rw [div_pow, ← map_pow, hα_pow, g.commutes, div_self ((map_ne_zero _).mpr b.val.ne_zero)]
          obtain ⟨j, hj, _⟩ := hroot_mem _ hr
          have hgj : g α = embk (ζ_F.val ^ j.val) * α := by rw [← hj, div_mul_cancel₀ _ hα0]
          have hζ1 : ζ_k ^ j.val = 1 := by rw [← hηk_char b.val α hα_pow g j hgj, hη_one g]
          have : NeZero ℓ := ⟨hℓ.ne_zero⟩
          have hdvd := orderOf_dvd_of_pow_eq_one hζ1
          rw [hζk_ord] at hdvd
          have hj0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd j.val_lt
          rw [hgj, hj0, pow_zero, map_one, one_mul]
        have hα_sep : IsSeparable F α := by
          have hℓ_ne_F : (ℓ : F) ≠ 0 := by
            intro h0
            rcases (Nat.dvd_prime hℓ).mp ((CharP.cast_eq_zero_iff F p ℓ).mp h0) with h1 | heq
            · exact hp.out.ne_one h1
            · exact hp_ne_ℓ heq
          let Q_F : Polynomial F := Polynomial.X ^ ℓ - Polynomial.C b.val.val
          have hQF_sep : Q_F.Separable := by
            rw [Polynomial.Separable, show Polynomial.derivative Q_F = Polynomial.C (ℓ : F) * Polynomial.X ^ (ℓ - 1) by simp [Q_F, Polynomial.derivative_X_pow]]
            refine ⟨-Polynomial.C b.val.val⁻¹, Polynomial.C ((ℓ : F)⁻¹ * b.val.val⁻¹) * Polynomial.X, ?_⟩
            have hpow : Polynomial.X * Polynomial.X ^ (ℓ - 1) = (Polynomial.X : Polynomial F) ^ ℓ := by
              rw [← pow_succ', Nat.sub_add_cancel hℓ.pos]
            have h1 : Polynomial.C ((ℓ : F)⁻¹ * b.val.val⁻¹) * Polynomial.X * (Polynomial.C (ℓ : F) * Polynomial.X ^ (ℓ - 1)) =
                Polynomial.C b.val.val⁻¹ * Polynomial.X ^ ℓ := by
              calc _ = (Polynomial.C ((ℓ : F)⁻¹ * b.val.val⁻¹) * Polynomial.C (ℓ : F)) * (Polynomial.X * Polynomial.X ^ (ℓ - 1)) := by ring
                _ = Polynomial.C b.val.val⁻¹ * Polynomial.X ^ ℓ := by
                    rw [hpow, ← map_mul, mul_right_comm, inv_mul_cancel₀ hℓ_ne_F, one_mul]
            rw [h1]; simp only [Q_F, neg_mul, mul_sub, ← map_mul, inv_mul_cancel₀ b.val.ne_zero, map_one]; ring
          exact hQF_sep.of_dvd (minpoly.dvd F α (by simp [Q_F, hα_pow]))
        have hα_in_F : α ∈ (⊥ : IntermediateField F (BF F)) :=
          TorD.intoField hα_sep (fun g _ => hα_fix g)
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hα_in_F
        have hc0 : c ≠ 0 := fun h0 => hα0 (by rw [← hc, h0, map_zero])
        let cu : Fˣ := Units.mk0 c hc0
        have hcu_pow : cu ^ ℓ = b.val := Units.ext ((algebraMap F (BF F)).injective (by
          rw [Units.val_pow_eq_pow_val, map_pow]; exact hc.symm ▸ hα_pow))
        have hcu_mem : cu ∈ sUnits h S := by
          intro v hvS
          have h0 := b.property v hvS
          rw [divisor_apply, ← hcu_pow, map_pow, map_pow] at h0
          change ordAt h v ((ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h cu) v) ^ ℓ) = 0 at h0
          rw [← zpow_natCast, ordAt_zpow] at h0
          exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hℓ.ne_zero)
        exact ⟨⟨cu, hcu_mem⟩, Subtype.ext hcu_pow⟩
      · rintro b ⟨c, rfl⟩
        ext v
        change QuotientGroup.mk' (P_loc v.val) (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h (c.val ^ ℓ)) v.val) = 1
        rw [map_pow, map_pow]
        change QuotientGroup.mk' (P_loc v.val) ((ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h c.val) v.val) ^ ℓ) = 1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨_, rfl⟩
    -- Compute `Nat.card (ProdQ ⧸ diagQ.range) = ℓ ^ S.card`!
    let Q_S := ProdQ ⧸ diagQ.range
    have hcard_OS : Nat.card (sUnits h S ⧸ PS) = ℓ ^ S.card :=
      sUnits_pow_quotient_card_kummer h hℓ hdvd_k₀ S hS_ne
    have hcard_im : Nat.card diagQ.range = ℓ ^ S.card := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange diagQ).toEquiv, hdiagQ_ker, hcard_OS]
    have hcard_QS : Nat.card Q_S = ℓ ^ S.card := by
      have hmul := Subgroup.card_mul_index diagQ.range
      change Nat.card diagQ.range * Nat.card Q_S = Nat.card ProdQ at hmul
      rw [hProdQ_card, hcard_im, show 2 * S.card = S.card + S.card by ring, pow_add] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hℓ.pos S.card) hmul
    have hQS_exp : ∀ q : Q_S, q ^ ℓ = 1 := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective diagQ.range q
      rw [← map_pow]
      suffices hx : x ^ ℓ = 1 by rw [hx, map_one]
      ext v
      obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (P_loc v.val) (x v)
      change (x v) ^ ℓ = 1
      rw [← hu, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨u, rfl⟩
    obtain ⟨hfin_hom, hcard_hom⟩ := card_hom_le_card_of_prime_exp hℓ hQS_exp
    -- Any locally constant idele class character `ψ` unramified on `Sc` with `ψ^ℓ = 1`
    -- induces a character `toQHom ψ : Q_S →* ℂˣ`, and `toQHom` is injective!
    let toQHom (ψ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
        (hψ_lc : IsLocallyConstant ψ)
        (hψ_prin : ∀ x : Fˣ, ψ (diagonalUnitsEmbedding h x) = 1)
        (hψ_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ (ideleSingle k₀ F v u) = 1)
        (hψ_pow : ∀ a, ψ a ^ ℓ = 1) : Q_S →* ℂˣ :=
      let prodMap : ProdQ →* ℂˣ :=
        { toFun := fun x => ∏ v : S,
            (QuotientGroup.lift (P_loc v.val) (ψ.comp (ideleSingle k₀ F v.val))
              (fun _ ⟨w, hw⟩ => by
                rw [← hw, powMonoidHom_apply, MonoidHom.mem_ker]
                change ψ (ideleSingle k₀ F v.val (w ^ ℓ)) = 1
                rw [map_pow, map_pow, hψ_pow])) (x v)
          map_one' := by
            change ∏ v : S, (QuotientGroup.lift (P_loc v.val) (ψ.comp (ideleSingle k₀ F v.val)) _) (1 : v.val.localFieldˣ ⧸ P_loc v.val) = 1
            exact Finset.prod_eq_one fun v _ => map_one _
          map_mul' := fun x y => by
            change ∏ v : S, (QuotientGroup.lift (P_loc v.val) (ψ.comp (ideleSingle k₀ F v.val)) _) (x v * y v) =
              (∏ v : S, (QuotientGroup.lift (P_loc v.val) (ψ.comp (ideleSingle k₀ F v.val)) _) (x v)) *
              (∏ v : S, (QuotientGroup.lift (P_loc v.val) (ψ.comp (ideleSingle k₀ F v.val)) _) (y v))
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun v _ => map_mul _ (x v) (y v) }
      QuotientGroup.lift diagQ.range prodMap fun _ ⟨b, hb⟩ => by
        rw [← hb]
        change ∏ v : S, ψ (ideleSingle k₀ F v.val (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v.val)) = 1
        rw [Finset.prod_coe_sort S (fun v => ψ (ideleSingle k₀ F v (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v))),
          ← map_prod]
        let rem := diagonalUnitsEmbedding h b.val *
          (∏ v ∈ S, ideleSingle k₀ F v (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v))⁻¹
        have hrem_one : ψ rem = 1 := by
          obtain ⟨n, hnSc, _, hvan⟩ := exists_cong_kernel_of_locallyConstant (U := Sc) h hψ_lc hψ_unram
          apply hvan rem
          intro v
          have hdiv := idele_div_finset_prod S (diagonalUnitsEmbedding h b.val)
          by_cases hvS : v ∈ S
          · rw [hdiv.1 v hvS]; exact (congSubgroup h v (n v)).one_mem
          · rw [hdiv.2 v hvS, hnSc v hvS]
            exact ⟨(ordAt_eq_zero_iff h v _).mp (b.property v hvS), fun h0 => (Nat.not_lt_zero 0 h0).elim⟩
        have heq_b : diagonalUnitsEmbedding h b.val =
            rem * ∏ v ∈ S, ideleSingle k₀ F v (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v) := by
          simp [rem]
        have h1 := hψ_prin b.val
        rw [heq_b, map_mul, hrem_one, one_mul] at h1
        exact h1
    have htoQHom_eq (ψ₁ ψ₂ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
        (h₁_lc : IsLocallyConstant ψ₁) (h₁_prin : ∀ x : Fˣ, ψ₁ (diagonalUnitsEmbedding h x) = 1)
        (h₁_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ₁ (ideleSingle k₀ F v u) = 1) (h₁_pow : ∀ a, ψ₁ a ^ ℓ = 1)
        (h₂_lc : IsLocallyConstant ψ₂) (h₂_prin : ∀ x : Fˣ, ψ₂ (diagonalUnitsEmbedding h x) = 1)
        (h₂_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ₂ (ideleSingle k₀ F v u) = 1) (h₂_pow : ∀ a, ψ₂ a ^ ℓ = 1)
        (heq : toQHom ψ₁ h₁_lc h₁_prin h₁_unram h₁_pow = toQHom ψ₂ h₂_lc h₂_prin h₂_unram h₂_pow) :
        ∀ a : (FunctionFieldAdeleRing k₀ F)ˣ, ψ₁ a = ψ₂ a := by
      -- On `v ∈ S`, `ψ₁ (ideleSingle v u) = ψ₂ (ideleSingle v u)`!
      have hS_eq (v : GlobalFunctionFieldPlace k₀ F) (hvS : v ∈ S) (u : v.localFieldˣ) :
          ψ₁ (ideleSingle k₀ F v u) = ψ₂ (ideleSingle k₀ F v u) := by
        let xQ : ProdQ := fun w => if hw : w.val = v then QuotientGroup.mk' (P_loc w.val) (hw ▸ u) else 1
        have h1 := congrArg (fun f : Q_S →* ℂˣ => f (QuotientGroup.mk' diagQ.range xQ)) heq
        have heval (ψ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
            (h_lc : IsLocallyConstant ψ) (h_prin : ∀ x : Fˣ, ψ (diagonalUnitsEmbedding h x) = 1)
            (h_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ (ideleSingle k₀ F v u) = 1) (h_pow : ∀ a, ψ a ^ ℓ = 1) :
            toQHom ψ h_lc h_prin h_unram h_pow (QuotientGroup.mk' diagQ.range xQ) = ψ (ideleSingle k₀ F v u) := by
          change ∏ w : S, (QuotientGroup.lift (P_loc w.val) (ψ.comp (ideleSingle k₀ F w.val)) _) (xQ w) = _
          rw [Finset.prod_eq_single ⟨v, hvS⟩]
          · simp only [xQ, dite_eq_left rfl]; rfl
          · intro w _ hne
            have hne' : w.val ≠ v := fun h => hne (Subtype.ext h)
            simp only [xQ, dite_eq_right_iff.mpr fun h => (hne' h).elim, map_one]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [heval ψ₁ h₁_lc h₁_prin h₁_unram h₁_pow, heval ψ₂ h₂_lc h₂_prin h₂_unram h₂_pow] at h1
        exact h1
      -- Since `Pic(O_S) = 0`, any `a` equals `x * (∏ v ∈ S, a_v) * rem` where `rem` is `1` on `S` and `localUnits` outside `S`!
      intro a
      obtain ⟨x, hx⟩ := hS_pic (divisor h a)
      let a₁ := a * (diagonalUnitsEmbedding h x)⁻¹
      let prodS := ∏ v ∈ S, ideleSingle k₀ F v (ideleGroupEquiv k₀ F a₁ v)
      let rem := a₁ * prodS⁻¹
      have hrem_lu (v : GlobalFunctionFieldPlace k₀ F) :
          (v ∈ S → ideleGroupEquiv k₀ F rem v = 1) ∧ (v ∉ S → ideleGroupEquiv k₀ F rem v ∈ localUnits v) := by
        have hdiv := idele_div_finset_prod S a₁
        refine ⟨hdiv.1 v, fun hvS => ?_⟩
        rw [hdiv.2 v hvS, ← ordAt_eq_zero_iff h v]
        change ordAt h v (ideleGroupEquiv k₀ F a v * (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h x) v)⁻¹) = 0
        rw [ordAt_mul, ordAt_inv_eq h v, ← divisor_apply, ← divisor_apply, hx v hvS, add_neg_cancel]
      have hrem_van (ψ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
          (h_lc : IsLocallyConstant ψ)
          (h_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ (ideleSingle k₀ F v u) = 1) : ψ rem = 1 := by
        obtain ⟨n, hnSc, _, hvan⟩ := exists_cong_kernel_of_locallyConstant (U := Sc) h h_lc h_unram
        apply hvan rem
        intro v
        by_cases hvS : v ∈ S
        · rw [(hrem_lu v).1 hvS]; exact (congSubgroup h v (n v)).one_mem
        · rw [hnSc v hvS]; exact ⟨(hrem_lu v).2 hvS, fun h0 => (Nat.not_lt_zero 0 h0).elim⟩
      have ha_eq : a = diagonalUnitsEmbedding h x * (rem * prodS) := by simp [rem, a₁]
      rw [ha_eq]
      simp only [map_mul, h₁_prin x, h₂_prin x,
        hrem_van ψ₁ h₁_lc h₁_unram, hrem_van ψ₂ h₂_lc h₂_unram, one_mul]
      simp only [prodS, map_prod]
      exact Finset.prod_congr rfl fun v hvS => hS_eq v hvS _
    -- Define the injective map `recMap : (sUnits h S ⧸ PS) → (Q_S →* ℂˣ)`!
    have hχb_mul (b₁ b₂ : sUnits h S) (a : (FunctionFieldAdeleRing k₀ F)ˣ) :
        χ_b (b₁ * b₂) a = χ_b b₁ a * χ_b b₂ a := by
      let δ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ :=
        { toFun := fun x => χ_b (b₁ * b₂) x * (χ_b b₁ x * χ_b b₂ x)⁻¹
          map_one' := by simp
          map_mul' := fun x y => by simp only [map_mul, mul_inv]; ac_rfl }
      have hδ1 : δ a = 1 := by
        exact idele_char_eq_one_of_cofinite_vanish (χ := δ) h hSc_fin
          ((hχb_lc (b₁ * b₂)).prodMk ((hχb_lc b₁).prodMk (hχb_lc b₂)) |>.comp
            (fun p : ℂˣ × ℂˣ × ℂˣ => p.1 * (p.2.1 * p.2.2)⁻¹))
          (fun x => by change χ_b (b₁ * b₂) _ * (χ_b b₁ _ * χ_b b₂ _)⁻¹ = 1; rw [hχb_prin, hχb_prin, hχb_prin]; simp)
          (fun v hvSc u => by
            let k_ord := ordAt h v u
            let u0 : v.localFieldˣ := u * ((uniformizerAt h v) ^ k_ord)⁻¹
            have hu0 : u0 ∈ localUnits v := by
              rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
            have hsplit : u = (uniformizerAt h v) ^ k_ord * u0 := by simp [u0]
            change χ_b (b₁ * b₂) (ideleSingle k₀ F v u) * (χ_b b₁ (ideleSingle k₀ F v u) * χ_b b₂ (ideleSingle k₀ F v u))⁻¹ = 1
            rw [hsplit]
            simp only [map_mul, map_zpow,
              hχb_unram (b₁ * b₂) v hvSc u0 hu0, hχb_unram b₁ v hvSc u0 hu0, hχb_unram b₂ v hvSc u0 hu0, mul_one]
            have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
            obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv h v)
            obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv h v)) (hW _)
            let sD : (W (placeEquiv h v)).decompositionSubgroup F :=
              ⟨s, TorD.preservesVal fun x hx => (hs_stab x).mpr hx⟩
            have hsD_frob : ∀ x : W (placeEquiv h v), (W (placeEquiv h v)).valuation
                ((sD⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1 := by
              intro x
              have h1 := hs_frob (s.symm x.val) (by
                have h2 := hs_stab (s.symm x.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp x.property)
              rw [AlgEquiv.apply_symm_apply] at h1
              change (W (placeEquiv h v)).valuation (s.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1
              rw [← Valuation.map_neg, neg_sub]; exact h1
            rw [hχb_frob (b₁ * b₂) v hvSc sD hsD_frob, hχb_frob b₁ v hvSc sD hsD_frob,
              hχb_frob b₂ v hvSc sD hsD_frob, ← mul_zpow, ← map_mul]
            have hmul : η_k (b₁ * b₂).val sD.val = η_k b₁.val sD.val * η_k b₂.val sD.val := hηk_mul b₁.val b₂.val sD.val
            rw [hmul, mul_inv_cancel]) a
      exact mul_inv_eq_one.mp hδ1
    let recHom : sUnits h S →* (Q_S →* ℂˣ) :=
      { toFun := fun b => toQHom (χ_b b) (hχb_lc b) (hχb_prin b) (hχb_unram b) (hχb_pow b)
        map_one' := by
          have h1 (a : (FunctionFieldAdeleRing k₀ F)ˣ) : χ_b 1 a = 1 := by
            have hm := hχb_mul 1 1 a
            rw [one_mul] at hm
            exact mul_left_cancel (a := χ_b 1 a) (by rw [mul_one]; exact hm.symm)
          apply MonoidHom.ext; intro q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective diagQ.range q
          change ∏ v : S, _ = 1
          apply Finset.prod_eq_one
          intro v _
          obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (P_loc v.val) (x v)
          rw [← hu]; exact h1 _
        map_mul' := fun b₁ b₂ => by
          apply MonoidHom.ext; intro q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective diagQ.range q
          rw [MonoidHom.mul_apply]
          change ∏ v : S, _ = (∏ v : S, _) * (∏ v : S, _)
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ => ?_
          obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (P_loc v.val) (x v)
          rw [← hu]; exact hχb_mul b₁ b₂ _ }
    have hrecHom_ker : recHom.ker = PS := by
      apply le_antisymm
      · intro b hb
        have hχ1 : ∀ a : (FunctionFieldAdeleRing k₀ F)ˣ, χ_b b a = 1 := by
          have htriv : toQHom (1 : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
              (IsLocallyConstant.const 1) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => one_pow ℓ) = 1 := by
            apply MonoidHom.ext; intro q
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective diagQ.range q
            change ∏ v : S, _ = 1
            apply Finset.prod_eq_one; intro v _
            obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (P_loc v.val) (x v)
            rw [← hu]; rfl
          exact htoQHom_eq (χ_b b) 1 (hχb_lc b) (hχb_prin b) (hχb_unram b) (hχb_pow b)
            (IsLocallyConstant.const 1) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => one_pow ℓ)
            (hb.trans htriv.symm)
        have hη1 : ∀ g : BF F ≃ₐ[F] BF F, η_k b.val g = 1 :=
          galois_char_eq_one_of_frob_one p F k_alg (L_k b.val) W hW
            ((S.image (placeEquiv h) : Finset _) : Set _)ᶜ
            (by rw [compl_compl]; exact (S.image (placeEquiv h)).finite_toSet) (η_k b.val)
            (hηk_fac b.val) fun pv hpv γ hγ => by
              let v := (placeEquiv h).symm pv
              have hpv_eq : placeEquiv h v = pv := (placeEquiv h).apply_symm_apply pv
              have hvSc : v ∉ S := fun hvS => hpv (Finset.mem_image.mpr ⟨v, hvS, hpv_eq⟩)
              revert γ hγ
              rw [← hpv_eq]
              intro γ hγ
              have h1 := hχb_frob b v hvSc γ hγ
              rw [hχ1] at h1
              exact Units.ext (ι.injective (by simpa using congrArg Units.val h1.symm))
        -- Same `intoField` extraction as above: `η_k b.val = 1 → b ∈ PS`!
        rw [← hdiagQ_ker]
        -- Even shorter: `η_k b.val = 1` ⇒ `b.val` is an `ℓ`-th power in `Fˣ`, hence in `v.localFieldˣ` for every `v ∈ S`!
        let P : Polynomial (BF F) := Polynomial.X ^ ℓ - Polynomial.C (algebraMap F (BF F) b.val.val)
        have hdeg : P.degree ≠ 0 := by
          have hlt : (Polynomial.C (algebraMap F (BF F) b.val.val)).natDegree < (Polynomial.X ^ ℓ : Polynomial (BF F)).natDegree := by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hℓ.pos
          have hnd : P.natDegree = ℓ := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
          intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; have hpos := hℓ.pos; omega
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg
        have hα_pow : α ^ ℓ = algebraMap F (BF F) b.val.val := by
          simpa [P, Polynomial.IsRoot.def, sub_eq_zero] using hα
        have hα0 : α ≠ 0 := fun h0 => b.val.ne_zero ((algebraMap F (BF F)).injective (by rw [← hα_pow, h0, zero_pow hℓ.ne_zero, map_zero]))
        have hα_fix : ∀ g : BF F ≃ₐ[F] BF F, g α = α := by
          intro g
          have hr : (g α / α) ^ ℓ = 1 := by rw [div_pow, ← map_pow, hα_pow, g.commutes, div_self ((map_ne_zero _).mpr b.val.ne_zero)]
          obtain ⟨j, hj, _⟩ := hroot_mem _ hr
          have hgj : g α = embk (ζ_F.val ^ j.val) * α := by rw [← hj, div_mul_cancel₀ _ hα0]
          have hζ1 : ζ_k ^ j.val = 1 := by rw [← hηk_char b.val α hα_pow g j hgj, hη1 g]
          have : NeZero ℓ := ⟨hℓ.ne_zero⟩
          have hdvd := orderOf_dvd_of_pow_eq_one hζ1
          rw [hζk_ord] at hdvd
          have hj0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd j.val_lt
          rw [hgj, hj0, pow_zero, map_one, one_mul]
        have hα_sep : IsSeparable F α := by
          have hℓ_ne_F : (ℓ : F) ≠ 0 := by
            intro h0
            rcases (Nat.dvd_prime hℓ).mp ((CharP.cast_eq_zero_iff F p ℓ).mp h0) with h1 | heq
            · exact hp.out.ne_one h1
            · exact hp_ne_ℓ heq
          let Q_F : Polynomial F := Polynomial.X ^ ℓ - Polynomial.C b.val.val
          have hQF_sep : Q_F.Separable := by
            rw [Polynomial.Separable, show Polynomial.derivative Q_F = Polynomial.C (ℓ : F) * Polynomial.X ^ (ℓ - 1) by simp [Q_F, Polynomial.derivative_X_pow]]
            refine ⟨-Polynomial.C b.val.val⁻¹, Polynomial.C ((ℓ : F)⁻¹ * b.val.val⁻¹) * Polynomial.X, ?_⟩
            have hpow : Polynomial.X * Polynomial.X ^ (ℓ - 1) = (Polynomial.X : Polynomial F) ^ ℓ := by
              rw [← pow_succ', Nat.sub_add_cancel hℓ.pos]
            have h1 : Polynomial.C ((ℓ : F)⁻¹ * b.val.val⁻¹) * Polynomial.X * (Polynomial.C (ℓ : F) * Polynomial.X ^ (ℓ - 1)) =
                Polynomial.C b.val.val⁻¹ * Polynomial.X ^ ℓ := by
              calc _ = (Polynomial.C ((ℓ : F)⁻¹ * b.val.val⁻¹) * Polynomial.C (ℓ : F)) * (Polynomial.X * Polynomial.X ^ (ℓ - 1)) := by ring
                _ = Polynomial.C b.val.val⁻¹ * Polynomial.X ^ ℓ := by
                    rw [hpow, ← map_mul, mul_right_comm, inv_mul_cancel₀ hℓ_ne_F, one_mul]
            rw [h1]; simp only [Q_F, neg_mul, mul_sub, ← map_mul, inv_mul_cancel₀ b.val.ne_zero, map_one]; ring
          exact hQF_sep.of_dvd (minpoly.dvd F α (by simp [Q_F, hα_pow]))
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (TorD.intoField hα_sep (fun g _ => hα_fix g))
        have hc0 : c ≠ 0 := fun h0 => hα0 (by rw [← hc, h0, map_zero])
        let cu : Fˣ := Units.mk0 c hc0
        have hcu_pow : cu ^ ℓ = b.val := Units.ext ((algebraMap F (BF F)).injective (by
          rw [Units.val_pow_eq_pow_val, map_pow]; exact hc.symm ▸ hα_pow))
        ext v
        change QuotientGroup.mk' (P_loc v.val) (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v.val) = 1
        rw [← hcu_pow, map_pow, map_pow]
        change QuotientGroup.mk' (P_loc v.val) ((ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h cu) v.val) ^ ℓ) = 1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨_, rfl⟩
      · rintro b ⟨c, rfl⟩
        change recHom (c ^ ℓ) = 1
        rw [map_pow]
        apply MonoidHom.ext; intro q
        change (recHom c q) ^ ℓ = 1
        rw [← map_pow, hQS_exp q, map_one]
    -- Bijectivity by cardinality: `Nat.card (Q_S →* ℂˣ) ≤ ℓ ^ S.card = Nat.card recHom.range`!
    have hcard_rec : Nat.card recHom.range = ℓ ^ S.card := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange recHom).toEquiv, hrecHom_ker, hcard_OS]
    have hrec_surj : Function.Surjective recHom := by
      have htop : recHom.range = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        exact le_antisymm (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
          (hcard_hom.trans (by rw [hcard_QS, hcard_rec]))
      intro ψ
      have hmem : ψ ∈ recHom.range := htop ▸ Subgroup.mem_top ψ
      exact hmem
    -- Apply surjectivity to `toQHom χ`!
    have hχ_unram_Sc : ∀ v ∉ S, ∀ u ∈ localUnits v, χ (ideleSingle k₀ F v u) = 1 :=
      fun v hvS u hu => hχ_unram v (by by_contra hnot; exact hvS (hUcS hnot)) u hu
    obtain ⟨b, hb⟩ := hrec_surj (toQHom χ hχ_lc hχ_prin hχ_unram_Sc hχ_pow)
    have hχ_eq_b := htoQHom_eq (χ_b b) χ (hχb_lc b) (hχb_prin b) (hχb_unram b) (hχb_pow b)
      hχ_lc hχ_prin hχ_unram_Sc hχ_pow hb
    refine ⟨b, fun v hvS γ hγ => ?_⟩
    rw [← hχ_eq_b, hχb_frob b v hvS γ hγ]
  -- Two-set `S₁ ∩ S₂ = Uᶜ` patching!
  let R : Finset (GlobalFunctionFieldPlace k₀ F) := hUc.toFinset
  obtain ⟨S₁, hS₁_ne, hRS₁, _, hS₁_pic⟩ := exists_trivial_pic_set_disjoint p h R R subset_rfl
  obtain ⟨S₂, hS₂_ne, hRS₂, hS₂_disj, hS₂_pic⟩ := exists_trivial_pic_set_disjoint p h R S₁ hRS₁
  have hUcS₁ : Uᶜ ⊆ (S₁ : Set (GlobalFunctionFieldPlace k₀ F)) :=
    fun v hv => hRS₁ (hUc.mem_toFinset.mpr hv)
  have hUcS₂ : Uᶜ ⊆ (S₂ : Set (GlobalFunctionFieldPlace k₀ F)) :=
    fun v hv => hRS₂ (hUc.mem_toFinset.mpr hv)
  obtain ⟨b₁, hb₁⟩ := hsolve_S S₁ hS₁_ne hUcS₁ hS₁_pic
  obtain ⟨b₂, hb₂⟩ := hsolve_S S₂ hS₂_ne hUcS₂ hS₂_pic
  -- Compare `η_k b₁.val` and `η_k b₂.val` on `(S₁ ∪ S₂)ᶜ` via Chebotarev faithfulness!
  let L₁₂ : IntermediateField F (BF F) := L_k b₁.val ⊔ L_k b₂.val
  have hL₁₂_fd : FiniteDimensional F L₁₂ := by
    have := hLk_fd b₁.val; have := hLk_fd b₂.val; infer_instance
  have hL₁₂_gal : IsGalois F L₁₂ := by
    have := hLk_gal b₁.val; have := hLk_gal b₂.val; infer_instance
  let η_diff : (BF F ≃ₐ[F] BF F) →* k_algˣ :=
    { toFun := fun g => η_k b₁.val g * (η_k b₂.val g)⁻¹
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by simp only [map_mul, mul_inv]; ac_rfl }
  have hη_eq : ∀ g : BF F ≃ₐ[F] BF F, η_k b₁.val g = η_k b₂.val g := by
    intro g
    apply mul_inv_eq_one.mp
    apply galois_char_eq_one_of_frob_one p F k_alg L₁₂ W hW
      (((S₁ ∪ S₂).image (placeEquiv h) : Finset _) : Set _)ᶜ
      (by rw [compl_compl]; exact ((S₁ ∪ S₂).image (placeEquiv h)).finite_toSet) η_diff
    · intro x hx
      rw [IntermediateField.fixingSubgroup_sup] at hx
      change η_k b₁.val x * (η_k b₂.val x)⁻¹ = 1
      rw [hηk_fac b₁.val x hx.1, hηk_fac b₂.val x hx.2, inv_one, mul_one]
    · intro pv hpv γ hγ
      let v := (placeEquiv h).symm pv
      have hpv_eq : placeEquiv h v = pv := (placeEquiv h).apply_symm_apply pv
      have hv1 : v ∉ S₁ := fun h1 => hpv (Finset.mem_image.mpr ⟨v, Finset.mem_union_left S₂ h1, hpv_eq⟩)
      have hv2 : v ∉ S₂ := fun h2 => hpv (Finset.mem_image.mpr ⟨v, Finset.mem_union_right S₁ h2, hpv_eq⟩)
      revert γ hγ
      rw [← hpv_eq]
      intro γ hγ
      have h1 := hb₁ v hv1 γ hγ
      have h2 := hb₂ v hv2 γ hγ
      have heq_ι : Units.map ι.toMonoidHom (η_k b₁.val γ.val) = Units.map ι.toMonoidHom (η_k b₂.val γ.val) :=
        h1.symm.trans h2
      have heq_k : η_k b₁.val γ.val = η_k b₂.val γ.val :=
        Units.ext (ι.injective (congrArg Units.val heq_ι))
      change η_k b₁.val γ.val * (η_k b₂.val γ.val)⁻¹ = 1
      rw [heq_k, mul_inv_cancel]
  -- Now `η_k b₁.val` is unramified on ALL of `U` (since `S₁ ∩ S₂ = R = Uᶜ`)!
  have hunram_U : ∀ v ∈ U, ∀ s ∈ (W (placeEquiv h v)).inertiaSubgroup F, η_k b₁.val s.val = 1 := by
    intro v hvU s hs
    by_cases hv1 : v ∈ S₁
    · have hv2 : v ∉ S₂ := fun h2 => (hUc.mem_toFinset.mp (hS₂_disj v h2 hv1)) hvU
      rw [hη_eq s.val]
      have hlu := (ordAt_eq_zero_iff h v _).mp (b₂.property v hv2)
      exact hηk_unram b₂.val v ⟨(v.mem_localIntegers_iff b₂.val.val).mp hlu.1,
        (v.mem_localIntegers_iff b₂.val⁻¹.val).mp hlu.2⟩ s hs
    · have hlu := (ordAt_eq_zero_iff h v _).mp (b₁.property v hv1)
      exact hηk_unram b₁.val v ⟨(v.mem_localIntegers_iff b₁.val.val).mp hlu.1,
        (v.mem_localIntegers_iff b₁.val⁻¹.val).mp hlu.2⟩ s hs
  -- Finally, `reciprocityChar` of `η_k b₁.val` on `U` equals `χ` everywhere by Weak Approx on `S₁ᶜ`!
  obtain ⟨χ₁, hχ₁_lc, hχ₁_prin, hχ₁_unram, hχ₁_frob⟩ :=
    reciprocityChar_of_finite_galois p l hp_ne_l F k_alg ι h (L_k b₁.val) W hW U hUc (η_k b₁.val)
      (hηk_fac b₁.val) hunram_U
  have hχ_eq_χ₁ : ∀ a : (FunctionFieldAdeleRing k₀ F)ˣ, χ a = χ₁ a := by
    intro a
    apply mul_inv_eq_one.mp
    let δ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ :=
      { toFun := fun x => χ x * (χ₁ x)⁻¹
        map_one' := by simp
        map_mul' := fun x y => by simp only [map_mul, mul_inv]; ac_rfl }
    exact idele_char_eq_one_of_cofinite_vanish (χ := δ) h
      (show ((S₁ : Set (GlobalFunctionFieldPlace k₀ F))ᶜ)ᶜ.Finite by rw [compl_compl]; exact S₁.finite_toSet)
      ((hχ_lc.prodMk hχ₁_lc).comp (fun p : ℂˣ × ℂˣ => p.1 * p.2⁻¹))
      (fun x => by change χ _ * (χ₁ _)⁻¹ = 1; rw [hχ_prin, hχ₁_prin, inv_one, mul_one])
      (fun v hv1 u => by
        have hvU : v ∈ U := by by_contra hnot; exact hv1 (hUcS₁ hnot)
        let k_ord := ordAt h v u
        let u0 : v.localFieldˣ := u * ((uniformizerAt h v) ^ k_ord)⁻¹
        have hu0 : u0 ∈ localUnits v := by
          rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
        have hsplit : u = (uniformizerAt h v) ^ k_ord * u0 := by simp [u0]
        change χ (ideleSingle k₀ F v u) * (χ₁ (ideleSingle k₀ F v u))⁻¹ = 1
        rw [hsplit]
        simp only [map_mul, map_zpow, hχ_unram v hvU u0 hu0, hχ₁_unram v hvU u0 hu0, mul_one]
        have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
        obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv h v)
        obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv h v)) (hW _)
        let sD : (W (placeEquiv h v)).decompositionSubgroup F :=
          ⟨s, TorD.preservesVal fun x hx => (hs_stab x).mpr hx⟩
        have hsD_frob : ∀ x : W (placeEquiv h v), (W (placeEquiv h v)).valuation
            ((sD⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1 := by
          intro x
          have h1 := hs_frob (s.symm x.val) (by
            have h2 := hs_stab (s.symm x.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp x.property)
          rw [AlgEquiv.apply_symm_apply] at h1
          change (W (placeEquiv h v)).valuation (s.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1
          rw [← Valuation.map_neg, neg_sub]; exact h1
        rw [hb₁ v hv1 sD hsD_frob, hχ₁_frob v hvU sD hsD_frob, mul_inv_cancel]) a
  exact ⟨L_k b₁.val, hLk_fd b₁.val, hLk_gal b₁.val, η_k b₁.val, hηk_fac b₁.val, hηk_pow b₁.val,
    hunram_U, fun v hvU γ hγ => by rw [hχ_eq_χ₁, hχ₁_frob v hvU γ hγ]⟩

end KummerExistence

end
end GL1ExistenceKummer
