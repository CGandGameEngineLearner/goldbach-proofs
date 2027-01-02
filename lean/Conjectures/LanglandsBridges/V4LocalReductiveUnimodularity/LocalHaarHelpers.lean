import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.Unimodular
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.DvrIndex
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalAlgebra
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalAlgebra2

/-!
Reusable helpers for `LocalHaar.lean`:
1. `finite_residue_of_dense`: finiteness of the residue field of the complete DVR `K`.
2. `commensurable_of_coord_chart`: abstract bridge from coordinate congruence subgroups
   `Km = U_M`, `L = U_{M+2s'}` to `Unimodular.local_commensurable_of_congruence` via
   `DvrIndex.card_quot_pow` and `DvrIndex.dvr_lattice_index`.
3. `exists_biinvariant_haar`: global bi-invariant Haar measure on `A` from local
   commensurability and `LocalAlgebra2.top_props_A`.
-/

namespace V4LRU.LocalHaarHelpers
noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Classical RestrictedProduct

/-- Finiteness of the residue field of `K` when `eF : F →+* K` has dense image and
respects the valuation subring `v0.val` of `F` with finite residue field. -/
lemma finite_residue_of_dense {K F : Type*} [Field K] [Field F]
    [Valued K (WithZero (Multiplicative ℤ))]
    (eF : F →+* K) (v0 : ValuationSubring F)
    (hfin_v0 : Finite (v0 ⧸ IsLocalRing.maximalIdeal v0))
    (hval_le1 : ∀ a : F, Valued.v (eF a) ≤ 1 ↔ a ∈ v0)
    (hdense : ∀ x : K, ∀ m : ℤ, ∃ a : F, Valued.v (x - eF a) ≤ WithZero.exp m) :
    Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) ∧
    0 < Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) := by
  let O := (Valued.v (R := K)).valuationSubring
  have hlt1_iff : ∀ x : O, x ∈ IsLocalRing.maximalIdeal O ↔ Valued.v x.val ≤ WithZero.exp (-1 : ℤ) := fun x => by
    have h1 : x ∈ IsLocalRing.maximalIdeal O ↔ Valued.v x.val < 1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      constructor
      · intro hn; by_contra hge; push Not at hge
        have heq1 : Valued.v x.val = 1 := le_antisymm x.property hge
        have hx0 : x.val ≠ 0 := fun hz => by rw [hz, map_zero] at heq1; exact zero_ne_one heq1
        have hinv : x.val⁻¹ ∈ O := by change Valued.v x.val⁻¹ ≤ 1; rw [map_inv₀, heq1, inv_one]
        exact hn ⟨⟨x, ⟨x.val⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩
      · rintro hlt ⟨u, rfl⟩
        have hmul : Valued.v u.val.val * Valued.v u.inv.val = 1 := by
          rw [← map_mul, show u.val.val * u.inv.val = 1 from congrArg Subtype.val u.val_inv, map_one]
        have : Valued.v u.val.val * Valued.v u.inv.val < 1 :=
          (mul_le_mul' le_rfl u.inv.property).trans_lt (by simpa using hlt)
        exact this.ne hmul
    rw [h1]
    cases hv : Valued.v x.val with
    | zero => simp
    | coe g =>
      change WithZero.exp (Multiplicative.toAdd g) < WithZero.exp 0 ↔
        WithZero.exp (Multiplicative.toAdd g) ≤ WithZero.exp (-1 : ℤ)
      rw [WithZero.exp_lt_exp, WithZero.exp_le_exp]; omega
  let φ : v0 →+* O :=
    { toFun := fun a => ⟨eF a.val, (hval_le1 a.val).mpr a.property⟩
      map_one' := Subtype.ext (map_one eF)
      map_mul' := fun a b => Subtype.ext (map_mul eF a.val b.val)
      map_zero' := Subtype.ext (map_zero eF)
      map_add' := fun a b => Subtype.ext (map_add eF a.val b.val) }
  let ψ : v0 ⧸ IsLocalRing.maximalIdeal v0 →+* IsLocalRing.ResidueField O :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal v0) ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)).comp φ)
      fun a ha => by
        change Ideal.Quotient.mk _ (φ a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [hlt1_iff]
        by_cases ha0 : a.val = 0
        · simp [φ, ha0]
        · have hinv_not : a.val⁻¹ ∉ v0 := by
            intro hmem
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
            exact ha ⟨⟨a, ⟨a.val⁻¹, hmem⟩, Subtype.ext (mul_inv_cancel₀ ha0), Subtype.ext (inv_mul_cancel₀ ha0)⟩, rfl⟩
          have hgt : 1 < (Valued.v (eF a.val))⁻¹ := by
            have h1 : 1 < Valued.v (eF a.val⁻¹) := not_le.mp fun hle => hinv_not ((hval_le1 _).mp hle)
            rw [map_inv₀ eF] at h1; rwa [Valued.v.map_inv] at h1
          have hlt : Valued.v (eF a.val) < 1 := by
            have hne0 : Valued.v (eF a.val) ≠ 0 := by
              rw [ne_eq, Valuation.zero_iff]; exact (map_ne_zero eF).mpr ha0
            by_contra hge; push Not at hge
            have : (Valued.v (eF a.val))⁻¹ ≤ 1 := by
              rw [inv_le_one₀ (zero_lt_iff.mpr hne0)]; exact hge
            exact this.not_gt hgt
          change Valued.v (eF a.val) ≤ WithZero.exp (-1 : ℤ)
          cases hv : Valued.v (eF a.val) with
          | zero => simp
          | coe g =>
            have hlt' : WithZero.exp (Multiplicative.toAdd g) < WithZero.exp 0 := by
              change WithZero.coe g < 1; rwa [← hv]
            change WithZero.exp (Multiplicative.toAdd g) ≤ WithZero.exp (-1 : ℤ)
            rw [WithZero.exp_lt_exp] at hlt'; rw [WithZero.exp_le_exp]; omega
  have hsurj : Function.Surjective ψ := fun r => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨a, ha⟩ := hdense x.val (-1)
    have ha_le1 : Valued.v (eF a) ≤ 1 := by
      have : eF a = x.val - (x.val - eF a) := by ring
      rw [this]
      refine (Valued.v.map_sub _ _).trans (max_le x.property (ha.trans ?_))
      change WithZero.exp (-1 : ℤ) ≤ WithZero.exp 0
      rw [WithZero.exp_le_exp]; omega
    refine ⟨Ideal.Quotient.mk _ ⟨a, (hval_le1 a).mp ha_le1⟩, ?_⟩
    change Ideal.Quotient.mk _ (φ ⟨a, _⟩) = Ideal.Quotient.mk _ x
    rw [Ideal.Quotient.eq, hlt1_iff]
    change Valued.v (eF a - x.val) ≤ WithZero.exp (-1 : ℤ)
    rw [← neg_sub, Valued.v.map_neg]; exact ha
  haveI : Finite (v0 ⧸ IsLocalRing.maximalIdeal v0) := hfin_v0
  have hfinO : Finite (IsLocalRing.ResidueField O) := Finite.of_surjective ψ hsurj
  exact ⟨hfinO, @Nat.card_pos _ inferInstance hfinO⟩

/-- Abstract bridge from a coordinate chart around `1 ∈ Kv` and `det M_g = 1`
to local commensurability `[Kv : Kv ∩ g Kv g⁻¹] = [g Kv g⁻¹ : Kv ∩ g Kv g⁻¹]`. -/
theorem commensurable_of_coord_chart {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))] {r' : ℕ}
    (π : Kˣ) (hπ : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (hfin_res : Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring))
    (Kv : Subgroup H) (hKv_comp : IsCompact (Kv : Set H)) (g : H)
    (Km L : Subgroup H)
    (hKm_le : Km ≤ Kv) (hL_Km : L ≤ Km)
    (hL_Kmg : L ≤ Km.map (MulAut.conj g).toMonoidHom)
    (hKm_open : IsOpen (Km : Set H))
    (uOf : H → Fin r' → K) (M s' : ℕ)
    (MgK : (Matrix (Fin r') (Fin r') K)ˣ) (hdet : Valued.v MgK.val.det = 1)
    (hsub_L2 : ∀ y : Fin r' → K, (∀ i, Valued.v (y i) ≤ WithZero.exp (-((2 * s' : ℕ) : ℤ))) →
      ∃ x : Fin r' → K, (∀ i, Valued.v (x i) ≤ 1) ∧ MgK.val.mulVec x = y)
    (hφ1 : ∀ x : ↥Km, ∀ i, Valued.v (π.val⁻¹ ^ M * uOf x.val i) ≤ 1)
    (hφ1_iff : ∀ x y : ↥Km, x⁻¹ * y ∈ L.subgroupOf Km ↔
      ∀ i, Valued.v (π.val⁻¹ ^ M * (uOf y.val i - uOf x.val i)) ≤ WithZero.exp (-((2 * s' : ℕ) : ℤ)))
    (hφ1_surj : ∀ z : Fin r' → K, (∀ i, Valued.v (z i) ≤ 1) →
      ∃ x : ↥Km, ∀ i, π.val⁻¹ ^ M * uOf x.val i = z i)
    (hφ2_iff : ∀ x y : ↥Km, (MulAut.conj g x.val)⁻¹ * (MulAut.conj g y.val) ∈ L ↔
      ∀ i, Valued.v (MgK.val.mulVec (fun j => π.val⁻¹ ^ M * (uOf y.val j - uOf x.val j)) i) ≤
        WithZero.exp (-((2 * s' : ℕ) : ℤ))) :
    let Kg : Subgroup H := Kv.map (MulAut.conj g).toMonoidHom
    Nat.card (↥Kv ⧸ (Kv ⊓ Kg).subgroupOf Kv) =
    Nat.card (↥Kg ⧸ (Kv ⊓ Kg).subgroupOf Kg) := by
  let O := (Valued.v (R := K)).valuationSubring
  let q : ℕ := Nat.card (IsLocalRing.ResidueField O)
  let I : AddSubgroup O :=
    { carrier := {x : O | Valued.v x.val ≤ WithZero.exp (-((2 * s' : ℕ) : ℤ))}
      zero_mem' := by simp, add_mem' := fun {x y} hx hy => by
        change Valued.v (x.val + y.val) ≤ _
        exact (Valued.v.map_add _ _).trans (max_le hx hy)
      neg_mem' := fun hx => by simpa [Valued.v.map_neg] using hx }
  have hfinK : Finite (↥Kv ⧸ Km.subgroupOf Kv) := by
    have hcov : (Kv : Set H) ⊆ ⋃ h : Kv, (fun x => h.val * x) '' (Km : Set H) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, 1, Km.one_mem, mul_one x⟩
    obtain ⟨S, hS⟩ := hKv_comp.elim_finite_subcover
      (fun h : Kv => (fun x => h.val * x) '' (Km : Set H))
      (fun h => (isOpenMap_mul_left h.val) _ hKm_open) hcov
    refine Finite.of_surjective (fun h : S => (QuotientGroup.mk h.val : ↥Kv ⧸ Km.subgroupOf Kv)) fun qu => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective qu
    obtain ⟨h, hh, u, hu, hhu⟩ := Set.mem_iUnion₂.mp (hS x.property)
    refine ⟨⟨h, hh⟩, QuotientGroup.eq.mpr ?_⟩
    change h.val⁻¹ * x.val ∈ Km
    rwa [show h.val⁻¹ * x.val = u by rw [← hhu, inv_mul_cancel_left]]
  -- Index 1: [Km : L] = q^(2 * s' * r') via card_quot_pow
  let φ₁ : (↥Km ⧸ L.subgroupOf Km) → (Fin r' → O ⧸ I) :=
    Quotient.lift (fun x i => QuotientAddGroup.mk ⟨π.val⁻¹ ^ M * uOf x.val i, hφ1 x i⟩) fun x y h => by
      funext i
      have hxy : x⁻¹ * y ∈ L.subgroupOf Km :=
        QuotientGroup.eq.mp (Quotient.sound (s := QuotientGroup.leftRel _) h)
      have hle := (hφ1_iff x y).mp hxy i
      refine QuotientAddGroup.eq.mpr ?_
      change Valued.v (-(π.val⁻¹ ^ M * uOf x.val i) + π.val⁻¹ ^ M * uOf y.val i) ≤ _
      rwa [show -(π.val⁻¹ ^ M * uOf x.val i) + π.val⁻¹ ^ M * uOf y.val i =
          π.val⁻¹ ^ M * (uOf y.val i - uOf x.val i) by ring]
  have hφ₁_bij : Function.Bijective φ₁ := by
    constructor
    · intro q1 q2 heq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q1
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q2
      refine QuotientGroup.eq.mpr ((hφ1_iff x y).mpr fun i => ?_)
      have hi := QuotientAddGroup.eq.mp (congrFun heq i)
      change Valued.v (-(π.val⁻¹ ^ M * uOf x.val i) + π.val⁻¹ ^ M * uOf y.val i) ≤ _ at hi
      rwa [show -(π.val⁻¹ ^ M * uOf x.val i) + π.val⁻¹ ^ M * uOf y.val i =
          π.val⁻¹ ^ M * (uOf y.val i - uOf x.val i) by ring] at hi
    · intro f
      choose z hz using fun i => QuotientAddGroup.mk_surjective (f i)
      obtain ⟨x, hx⟩ := hφ1_surj (fun i => (z i).val) (fun i => (z i).property)
      refine ⟨QuotientGroup.mk x, funext fun i => ?_⟩
      change QuotientAddGroup.mk ⟨π.val⁻¹ ^ M * uOf x.val i, hφ1 x i⟩ = f i
      have : (⟨π.val⁻¹ ^ M * uOf x.val i, hφ1 x i⟩ : O) = z i := Subtype.ext (hx i)
      rw [this, hz i]
  have hcard_I : Nat.card (O ⧸ I) = q ^ (2 * s') := DvrIndex.card_quot_pow π hπ q rfl (2 * s')
  have hpos_q : 0 < q := @Nat.card_pos _ inferInstance hfin_res
  have hcard1 : Nat.card (↥Km ⧸ L.subgroupOf Km) = q ^ (2 * s' * r') := by
    calc Nat.card (↥Km ⧸ L.subgroupOf Km)
        = Nat.card (Fin r' → O ⧸ I) := Nat.card_congr (Equiv.ofBijective φ₁ hφ₁_bij)
      _ = ∏ _ : Fin r', Nat.card (O ⧸ I) := Nat.card_pi
      _ = (q ^ (2 * s')) ^ r' := by simp [hcard_I]
      _ = q ^ (2 * s' * r') := by rw [← pow_mul]
  have hfinL : Finite (↥Km ⧸ L.subgroupOf Km) :=
    Nat.finite_of_card_ne_zero (by rw [hcard1]; exact (pow_pos hpos_q _).ne')
  -- Index 2: [g Km g⁻¹ : L] = q^(2 * s' * r') via dvr_lattice_index
  let L₁ : AddSubgroup (Fin r' → K) :=
    { carrier := {y | ∃ x : Fin r' → K, (∀ i, Valued.v (x i) ≤ 1) ∧ MgK.val.mulVec x = y}
      zero_mem' := ⟨0, fun _ => by simp, by simp⟩, add_mem' := fun {a b} ha hb => by
        obtain ⟨x₁, h₁, rfl⟩ := ha; obtain ⟨x₂, h₂, rfl⟩ := hb
        exact ⟨x₁ + x₂, fun i => (Valued.v.map_add _ _).trans (max_le (h₁ i) (h₂ i)), by simp [Matrix.mulVec_add]⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨x, hx, rfl⟩ := ha
        exact ⟨-x, fun i => by simpa [Valued.v.map_neg] using hx i, by simp [Matrix.mulVec_neg]⟩ }
  let L₂ : AddSubgroup ↥L₁ :=
    { carrier := {y | ∀ i, Valued.v (y.val i) ≤ WithZero.exp (-((2 * s' : ℕ) : ℤ))}
      zero_mem' := fun _ => by simp, add_mem' := fun h₁ h₂ i => (Valued.v.map_add _ _).trans (max_le (h₁ i) (h₂ i))
      neg_mem' := fun h i => by simpa [Valued.v.map_neg] using h i }
  let Kmg : Subgroup H := Km.map (MulAut.conj g).toMonoidHom
  let imgX : ↥Kmg → ↥L₁ := fun y =>
    let x : ↥Km := ⟨(MulAut.conj g).symm y.val, by
      obtain ⟨x0, hx0, hx0e⟩ := y.property
      have : (MulAut.conj g).symm y.val = x0 := (MulAut.conj g).symm_apply_eq.mpr hx0e.symm
      rwa [this]⟩
    ⟨MgK.val.mulVec (fun i => π.val⁻¹ ^ M * uOf x.val i),
      ⟨fun i => π.val⁻¹ ^ M * uOf x.val i, hφ1 x, rfl⟩⟩
  let φ₂ : (↥Kmg ⧸ L.subgroupOf Kmg) → (↥L₁ ⧸ L₂) :=
    Quotient.lift (fun y => QuotientAddGroup.mk (imgX y)) fun y1 y2 h => by
      have h12 : y1⁻¹ * y2 ∈ L.subgroupOf Kmg :=
        QuotientGroup.eq.mp (Quotient.sound (s := QuotientGroup.leftRel _) h)
      let x1 : ↥Km := ⟨(MulAut.conj g).symm y1.val, by
        obtain ⟨x0, hx0, hx0e⟩ := y1.property
        rwa [(MulAut.conj g).symm_apply_eq.mpr hx0e.symm]⟩
      let x2 : ↥Km := ⟨(MulAut.conj g).symm y2.val, by
        obtain ⟨x0, hx0, hx0e⟩ := y2.property
        rwa [(MulAut.conj g).symm_apply_eq.mpr hx0e.symm]⟩
      have hmem : (MulAut.conj g x1.val)⁻¹ * (MulAut.conj g x2.val) ∈ L := by
        have heq_y : (MulAut.conj g x1.val)⁻¹ * (MulAut.conj g x2.val) = y1.val⁻¹ * y2.val := by
          simp [x1, x2, MulAut.conj_apply, mul_assoc]
        rw [heq_y]; exact h12
      have hle := (hφ2_iff x1 x2).mp hmem
      refine QuotientAddGroup.eq.mpr fun i => ?_
      change Valued.v (-(MgK.val.mulVec (fun j => π.val⁻¹ ^ M * uOf x1.val j) i) +
        MgK.val.mulVec (fun j => π.val⁻¹ ^ M * uOf x2.val j) i) ≤ _
      have heq : -(MgK.val.mulVec (fun j => π.val⁻¹ ^ M * uOf x1.val j) i) +
          MgK.val.mulVec (fun j => π.val⁻¹ ^ M * uOf x2.val j) i =
          MgK.val.mulVec (fun j => π.val⁻¹ ^ M * (uOf x2.val j - uOf x1.val j)) i := by
        rw [show (fun j => π.val⁻¹ ^ M * (uOf x2.val j - uOf x1.val j)) =
            (fun j => π.val⁻¹ ^ M * uOf x2.val j) - (fun j => π.val⁻¹ ^ M * uOf x1.val j) from
            funext fun j => by simp [mul_sub]]
        rw [Matrix.mulVec_sub, Pi.sub_apply]; ring
      rw [heq]; exact hle i
  have hφ₂_bij : Function.Bijective φ₂ := by
    constructor
    · intro q1 q2 heq
      obtain ⟨y1, rfl⟩ := QuotientGroup.mk_surjective q1
      obtain ⟨y2, rfl⟩ := QuotientGroup.mk_surjective q2
      let x1 : ↥Km := ⟨(MulAut.conj g).symm y1.val, by
        obtain ⟨x0, hx0, hx0e⟩ := y1.property
        rwa [(MulAut.conj g).symm_apply_eq.mpr hx0e.symm]⟩
      let x2 : ↥Km := ⟨(MulAut.conj g).symm y2.val, by
        obtain ⟨x0, hx0, hx0e⟩ := y2.property
        rwa [(MulAut.conj g).symm_apply_eq.mpr hx0e.symm]⟩
      have hi := QuotientAddGroup.eq.mp heq
      have hmem : (MulAut.conj g x1.val)⁻¹ * (MulAut.conj g x2.val) ∈ L :=
        (hφ2_iff x1 x2).mpr fun i => by
          have h1 := hi i
          change Valued.v (-(MgK.val.mulVec (fun j => π.val⁻¹ ^ M * uOf x1.val j) i) +
            MgK.val.mulVec (fun j => π.val⁻¹ ^ M * uOf x2.val j) i) ≤ _ at h1
          have heq' : -(MgK.val.mulVec (fun j => π.val⁻¹ ^ M * uOf x1.val j) i) +
              MgK.val.mulVec (fun j => π.val⁻¹ ^ M * uOf x2.val j) i =
              MgK.val.mulVec (fun j => π.val⁻¹ ^ M * (uOf x2.val j - uOf x1.val j)) i := by
            rw [show (fun j => π.val⁻¹ ^ M * (uOf x2.val j - uOf x1.val j)) =
                (fun j => π.val⁻¹ ^ M * uOf x2.val j) - (fun j => π.val⁻¹ ^ M * uOf x1.val j) from
                funext fun j => by simp [mul_sub]]
            rw [Matrix.mulVec_sub, Pi.sub_apply]; ring
          rwa [← heq']
      refine QuotientGroup.eq.mpr ?_
      change y1.val⁻¹ * y2.val ∈ L
      have heq_y : (MulAut.conj g x1.val)⁻¹ * (MulAut.conj g x2.val) = y1.val⁻¹ * y2.val := by
        simp [x1, x2, MulAut.conj_apply, mul_assoc]
      rwa [← heq_y]
    · intro qu
      obtain ⟨⟨w, z, hz, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective qu
      obtain ⟨x, hx⟩ := hφ1_surj z hz
      let y : ↥Kmg := ⟨MulAut.conj g x.val, ⟨x.val, x.property, rfl⟩⟩
      refine ⟨QuotientGroup.mk y, ?_⟩
      change QuotientAddGroup.mk (imgX y) = _
      congr 1; apply Subtype.ext
      change MgK.val.mulVec (fun i => π.val⁻¹ ^ M * uOf ((MulAut.conj g).symm (MulAut.conj g x.val)) i) =
        MgK.val.mulVec z
      congr 1; funext i; simp only [MulEquiv.symm_apply_apply]; exact hx i
  have hcard2 : Nat.card (↥Kmg ⧸ L.subgroupOf Kmg) = q ^ (2 * s' * r') :=
    (Nat.card_congr (Equiv.ofBijective φ₂ hφ₂_bij)).trans
      (DvrIndex.dvr_lattice_index π hπ q rfl MgK hdet (2 * s') hsub_L2)
  exact V4LRU.Unimodular.local_commensurable_of_congruence Kv g Km L hKm_le hL_Km hL_Kmg
    hfinK hfinL (hcard1.trans hcard2.symm)

/-- Existence of a bi-invariant Haar measure on a restricted product `A = ∏'_i (H i, K i)`
over a countable index set, given local commensurability and second-countable T2 factors. -/
theorem exists_biinvariant_haar {ι : Type*} [Countable ι]
    {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, SecondCountableTopology (H i)]
    (K : ∀ i, Subgroup (H i))
    (hK_oc : ∀ i, IsOpen (K i : Set (H i)) ∧ IsCompact (K i : Set (H i)))
    (hlocal : ∀ i (g : H i),
      let Ki : Subgroup (H i) := (K i).map (MulAut.conj g).toMonoidHom
      Nat.card (↥(K i) ⧸ ((K i) ⊓ Ki).subgroupOf (K i)) =
      Nat.card (↥Ki ⧸ ((K i) ⊓ Ki).subgroupOf Ki)) :
    let A := RestrictedProduct H (fun i => (K i : Set (H i))) Filter.cofinite
    letI : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨fun i => (hK_oc i).1⟩
    letI : MeasurableSpace A := borel A
    ∃ m : Measure A, m.IsHaarMeasure ∧ m.IsMulRightInvariant := by
  intro A
  letI : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨fun i => (hK_oc i).1⟩
  obtain ⟨hT2, hLC, hSC⟩ := V4LRU.LocalAlgebra.top_props_A K hK_oc
  letI : T2Space A := hT2
  letI : LocallyCompactSpace A := hLC
  letI : SecondCountableTopology A := hSC
  letI : MeasurableSpace A := borel A
  haveI : BorelSpace A := ⟨rfl⟩
  let K₀ : Subgroup A :=
    { carrier := {x | ∀ i, x i ∈ K i}
      one_mem' := fun i => (K i).one_mem
      mul_mem' := fun hx hy i => (K i).mul_mem (hx i) (hy i)
      inv_mem' := fun hx i => (K i).inv_mem (hx i) }
  have hK₀_open : IsOpen (K₀ : Set A) := RestrictedProduct.isOpen_forall_mem (fun i => (hK_oc i).1)
  have hK₀_comp : IsCompact (K₀ : Set A) := by
    let φ : (∀ i, (K i : Set (H i))) → A :=
      RestrictedProduct.structureMap H (fun i => (K i : Set (H i))) Filter.cofinite
    have hcont : Continuous φ :=
      (RestrictedProduct.isOpenEmbedding_structureMap (fun i => (hK_oc i).1)).continuous
    have hrange : Set.range φ = (K₀ : Set A) := by
      ext x; constructor
      · rintro ⟨f, rfl⟩ i; exact (f i).property
      · intro hx; exact ⟨fun i => ⟨x i, hx i⟩, rfl⟩
    rw [← hrange]
    haveI : ∀ i, CompactSpace (K i : Set (H i)) := fun i => isCompact_iff_compactSpace.mp (hK_oc i).2
    exact isCompact_range hcont
  let m : Measure A := Measure.haarMeasure ⟨⟨K₀, hK₀_comp⟩, by
    rw [hK₀_open.interior_eq]; exact ⟨1, K₀.one_mem⟩⟩
  haveI : m.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hidx := V4LRU.Unimodular.restrictedProduct_commensurable_index K hlocal
  exact ⟨m, inferInstance, V4LRU.Unimodular.isMulRightInvariant_of_commensurable K₀ hK₀_open hK₀_comp hidx m⟩

end
end V4LRU.LocalHaarHelpers
