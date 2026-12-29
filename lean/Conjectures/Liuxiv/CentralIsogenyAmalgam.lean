import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

namespace Liuxiv.CentralIsogenyAmalgam

universe uH uB uC uG uX

variable {H₀ : Type uH} {B : Type uB} {C : Type uC}
variable [Group H₀] [CommGroup B] [Group C]

structure CentralIsogenyData (H₀ : Type uH) (B : Type uB) (C : Type uC)
    [Group H₀] [CommGroup B] [Group C] where
  iH : C →* H₀
  iB : C →* B
  iH_injective : Function.Injective iH
  iB_injective : Function.Injective iB
  iH_central : ∀ c h, iH c * h = h * iH c

def antiDiagHom (d : CentralIsogenyData H₀ B C) : C →* H₀ × B where
  toFun c := (d.iH c, (d.iB c)⁻¹)
  map_one' := by simp
  map_mul' c c' := by
    apply Prod.ext
    · simp
    · simp [map_mul, mul_inv_rev, mul_comm]

def antiDiagSubgroup (d : CentralIsogenyData H₀ B C) : Subgroup (H₀ × B) :=
  (antiDiagHom d).range

lemma antiDiagSubgroup_central (d : CentralIsogenyData H₀ B C) :
    ∀ x ∈ antiDiagSubgroup d, ∀ y : H₀ × B, x * y = y * x := by
  rintro x ⟨c, rfl⟩ y
  apply Prod.ext
  · exact d.iH_central c y.1
  · exact mul_comm ((d.iB c)⁻¹) y.2

instance antiDiagSubgroupNormal (d : CentralIsogenyData H₀ B C) :
    (antiDiagSubgroup d).Normal := by
  apply Subgroup.normal_of_le_center
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  exact (antiDiagSubgroup_central d x hx y).symm

instance iHRangeNormal (d : CentralIsogenyData H₀ B C) : d.iH.range.Normal := by
  apply Subgroup.normal_of_le_center
  intro x hx
  rcases hx with ⟨c, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro h
  exact (d.iH_central c h).symm

abbrev CentralAmalgam (d : CentralIsogenyData H₀ B C) :=
  (H₀ × B) ⧸ antiDiagSubgroup d

def inlAmalgam (d : CentralIsogenyData H₀ B C) : H₀ →* CentralAmalgam d :=
  (QuotientGroup.mk' (antiDiagSubgroup d)).comp (MonoidHom.inl H₀ B)

def inrAmalgam (d : CentralIsogenyData H₀ B C) : B →* CentralAmalgam d :=
  (QuotientGroup.mk' (antiDiagSubgroup d)).comp (MonoidHom.inr H₀ B)

lemma mk_pair_eq_inl_mul_inr (d : CentralIsogenyData H₀ B C) (h : H₀) (b : B) :
    (QuotientGroup.mk' (antiDiagSubgroup d) (h, b) : CentralAmalgam d) =
      inlAmalgam d h * inrAmalgam d b := by
  change QuotientGroup.mk' (antiDiagSubgroup d) (h, b) =
    QuotientGroup.mk' (antiDiagSubgroup d) (h, 1) *
      QuotientGroup.mk' (antiDiagSubgroup d) (1, b)
  rw [← map_mul]
  congr 1
  ext <;> simp

theorem inlAmalgam_comp_eq_inrAmalgam_comp (d : CentralIsogenyData H₀ B C) (c : C) :
    inlAmalgam d (d.iH c) = inrAmalgam d (d.iB c) := by
  change QuotientGroup.mk' (antiDiagSubgroup d) (d.iH c, 1) =
    QuotientGroup.mk' (antiDiagSubgroup d) (1, d.iB c)
  rw [QuotientGroup.mk'_eq_mk']
  refine ⟨(d.iH c⁻¹, (d.iB c⁻¹)⁻¹), ⟨c⁻¹, rfl⟩, ?_⟩
  ext
  · simp
  · simp

theorem inlAmalgam_injective (d : CentralIsogenyData H₀ B C) :
    Function.Injective (inlAmalgam d) := by
  intro h1 h2 h
  have hrel : ∃ z ∈ antiDiagSubgroup d, (h1, 1) * z = (h2, 1) := by
    apply (QuotientGroup.mk'_eq_mk' (antiDiagSubgroup d)).mp
    simpa [inlAmalgam, MonoidHom.comp_apply] using h
  rcases hrel with ⟨z, hz, hmul⟩
  rcases hz with ⟨c, rfl⟩
  change (h1, 1) * (d.iH c, (d.iB c)⁻¹) = (h2, 1) at hmul
  have hsecond : (d.iB c)⁻¹ = 1 := by
    have hs := congrArg Prod.snd hmul
    simpa using hs
  have hcB : d.iB c = 1 := by
    simpa using congrArg (fun x : B => x⁻¹) hsecond
  have hc_one : c = 1 := d.iB_injective (by rw [hcB, map_one])
  have hfirst : h1 * d.iH c = h2 := by
    have hf := congrArg Prod.fst hmul
    simpa using hf
  rw [hc_one, map_one, mul_one] at hfirst
  exact hfirst

theorem inrAmalgam_injective (d : CentralIsogenyData H₀ B C) :
    Function.Injective (inrAmalgam d) := by
  intro b1 b2 h
  have hrel : ∃ z ∈ antiDiagSubgroup d, (1, b1) * z = (1, b2) := by
    apply (QuotientGroup.mk'_eq_mk' (antiDiagSubgroup d)).mp
    simpa [inrAmalgam, MonoidHom.comp_apply] using h
  rcases hrel with ⟨z, hz, hmul⟩
  rcases hz with ⟨c, rfl⟩
  change (1, b1) * (d.iH c, (d.iB c)⁻¹) = (1, b2) at hmul
  have hfirst : d.iH c = 1 := by
    have hf := congrArg Prod.fst hmul
    simpa using hf
  have hc_one : c = 1 := d.iH_injective (by rw [hfirst, map_one])
  have hsecond : b1 * (d.iB c)⁻¹ = b2 := by
    have hs := congrArg Prod.snd hmul
    simpa using hs
  rw [hc_one, map_one, inv_one, mul_one] at hsecond
  exact hsecond

theorem inrAmalgam_central (d : CentralIsogenyData H₀ B C) (b : B)
    (e : CentralAmalgam d) :
    inrAmalgam d b * e = e * inrAmalgam d b := by
  revert e
  intro e
  refine QuotientGroup.induction_on e ?_
  rintro ⟨h, b'⟩
  change QuotientGroup.mk' (antiDiagSubgroup d) (1, b) *
      QuotientGroup.mk' (antiDiagSubgroup d) (h, b') =
    QuotientGroup.mk' (antiDiagSubgroup d) (h, b') *
      QuotientGroup.mk' (antiDiagSubgroup d) (1, b)
  rw [← map_mul, ← map_mul]
  congr 1
  ext
  · simp
  · simp [mul_comm]

theorem exists_eq_inl_mul_inr (d : CentralIsogenyData H₀ B C)
    (e : CentralAmalgam d) :
    ∃ (h : H₀) (b : B), e = inlAmalgam d h * inrAmalgam d b := by
  revert e
  intro e
  refine QuotientGroup.induction_on e ?_
  rintro ⟨h, b⟩
  refine ⟨h, b, ?_⟩
  exact mk_pair_eq_inl_mul_inr d h b

theorem inlAmalgam_range_inf_inrAmalgam_range (d : CentralIsogenyData H₀ B C) :
    (inlAmalgam d).range ⊓ (inrAmalgam d).range =
      ((inlAmalgam d).comp d.iH).range := by
  ext e
  constructor
  · intro he
    rw [Subgroup.mem_inf] at he
    rcases he with ⟨hinl, hinr⟩
    rcases hinl with ⟨h, rfl⟩
    rcases hinr with ⟨b, hb⟩
    have hrel : ∃ z ∈ antiDiagSubgroup d, (h, 1) * z = (1, b) := by
      apply (QuotientGroup.mk'_eq_mk' (antiDiagSubgroup d)).mp
      have hbh : inlAmalgam d h = inrAmalgam d b := hb.symm
      simpa [inlAmalgam, inrAmalgam, MonoidHom.comp_apply] using hbh
    rcases hrel with ⟨z, hz, hmul⟩
    rcases hz with ⟨c, rfl⟩
    change (h, 1) * (d.iH c, (d.iB c)⁻¹) = (1, b) at hmul
    have hfirst : h * d.iH c = 1 := by
      have hf := congrArg Prod.fst hmul
      simpa using hf
    have hh : h = d.iH c⁻¹ := by
      rw [map_inv]
      exact mul_eq_one_iff_eq_inv.mp hfirst
    refine ⟨c⁻¹, ?_⟩
    simp only [MonoidHom.comp_apply]
    rw [← hh]
  · intro he
    rw [Subgroup.mem_inf]
    rcases he with ⟨c, rfl⟩
    constructor
    · exact ⟨d.iH c, rfl⟩
    · exact ⟨d.iB c, (inlAmalgam_comp_eq_inrAmalgam_comp d c).symm⟩

instance inlProdRangeNormal : (MonoidHom.inl H₀ B).range.Normal where
  conj_mem := by
    rintro _ ⟨h0, rfl⟩ g
    rcases g with ⟨a, b⟩
    refine ⟨a * h0 * a⁻¹, ?_⟩
    ext <;> simp [mul_assoc]

instance inlAmalgamRangeNormal (d : CentralIsogenyData H₀ B C) :
    (inlAmalgam d).range.Normal := by
  change (((QuotientGroup.mk' (antiDiagSubgroup d)).comp
    (MonoidHom.inl H₀ B)).range).Normal
  rw [MonoidHom.range_comp]
  exact Subgroup.Normal.map (inlProdRangeNormal (H₀ := H₀) (B := B))
    (QuotientGroup.mk' (antiDiagSubgroup d))
    (QuotientGroup.mk'_surjective (antiDiagSubgroup d))

instance inrAmalgamRangeNormal (d : CentralIsogenyData H₀ B C) :
    (inrAmalgam d).range.Normal := by
  apply Subgroup.normal_of_le_center
  intro x hx
  rcases hx with ⟨b, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro e
  exact (inrAmalgam_central d b e).symm

def quotToD (d : CentralIsogenyData H₀ B C) :
    CentralAmalgam d →* H₀ ⧸ d.iH.range :=
  QuotientGroup.lift (antiDiagSubgroup d)
    ((QuotientGroup.mk' d.iH.range).comp (MonoidHom.fst H₀ B))
    (by
      rintro x ⟨c, rfl⟩
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk' d.iH.range (d.iH c) = 1
      change (d.iH c : H₀ ⧸ d.iH.range) = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨c, rfl⟩)

theorem quotToD_surjective (d : CentralIsogenyData H₀ B C) :
    Function.Surjective (quotToD d) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro h
  exact ⟨inlAmalgam d h, by simp [inlAmalgam, quotToD]⟩

theorem quotToD_ker (d : CentralIsogenyData H₀ B C) :
    (quotToD d).ker = (inrAmalgam d).range := by
  ext e
  revert e
  intro e
  refine QuotientGroup.induction_on e ?_
  rintro ⟨h, b⟩
  constructor
  · intro he
    rw [MonoidHom.mem_ker] at he
    have hmem : QuotientGroup.mk' d.iH.range h = 1 := by
      simpa [quotToD] using he
    change (h : H₀ ⧸ d.iH.range) = 1 at hmem
    rw [QuotientGroup.eq_one_iff] at hmem
    rcases hmem with ⟨c, hc⟩
    refine ⟨d.iB c * b, ?_⟩
    have hcalc : (inrAmalgam d (d.iB c * b) : CentralAmalgam d) =
        QuotientGroup.mk' (antiDiagSubgroup d) (h, b) := by
      rw [map_mul, ← inlAmalgam_comp_eq_inrAmalgam_comp d c, hc,
        ← mk_pair_eq_inl_mul_inr]
    exact hcalc
  · intro he
    rcases he with ⟨b, hb⟩
    rw [← hb]
    rw [MonoidHom.mem_ker]
    simp [inrAmalgam, quotToD]

noncomputable def quotByBEquivD (d : CentralIsogenyData H₀ B C) :
    CentralAmalgam d ⧸ (inrAmalgam d).range ≃* H₀ ⧸ d.iH.range :=
  (QuotientGroup.quotientMulEquivOfEq (quotToD_ker d).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (quotToD d) (quotToD_surjective d))

def quotToQ (d : CentralIsogenyData H₀ B C) :
    CentralAmalgam d →* B ⧸ d.iB.range :=
  QuotientGroup.lift (antiDiagSubgroup d)
    ((QuotientGroup.mk' d.iB.range).comp (MonoidHom.snd H₀ B))
    (by
      rintro x ⟨c, rfl⟩
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk' d.iB.range (d.iB c)⁻¹ = 1
      change ((d.iB c)⁻¹ : B ⧸ d.iB.range) = 1
      rw [inv_eq_one]
      rw [QuotientGroup.eq_one_iff]
      exact ⟨c, rfl⟩)

theorem quotToQ_surjective (d : CentralIsogenyData H₀ B C) :
    Function.Surjective (quotToQ d) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro b
  exact ⟨inrAmalgam d b, by simp [inrAmalgam, quotToQ]⟩

theorem quotToQ_ker (d : CentralIsogenyData H₀ B C) :
    (quotToQ d).ker = (inlAmalgam d).range := by
  ext e
  revert e
  intro e
  refine QuotientGroup.induction_on e ?_
  rintro ⟨h, b⟩
  constructor
  · intro he
    rw [MonoidHom.mem_ker] at he
    have hmem : QuotientGroup.mk' d.iB.range b = 1 := by
      simpa [quotToQ] using he
    change (b : B ⧸ d.iB.range) = 1 at hmem
    rw [QuotientGroup.eq_one_iff] at hmem
    rcases hmem with ⟨c, hc⟩
    refine ⟨h * d.iH c, ?_⟩
    have hcalc : (QuotientGroup.mk' (antiDiagSubgroup d) (h, b) : CentralAmalgam d) =
        inlAmalgam d (h * d.iH c) := by
      rw [mk_pair_eq_inl_mul_inr, ← hc, ← inlAmalgam_comp_eq_inrAmalgam_comp d c,
        ← map_mul]
    exact hcalc.symm
  · intro he
    rcases he with ⟨h, hv⟩
    rw [← hv]
    rw [MonoidHom.mem_ker]
    simp [inlAmalgam, quotToQ]

noncomputable def quotByH₀EquivQ (d : CentralIsogenyData H₀ B C) :
    CentralAmalgam d ⧸ (inlAmalgam d).range ≃* B ⧸ d.iB.range :=
  (QuotientGroup.quotientMulEquivOfEq (quotToQ_ker d).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (quotToQ d) (quotToQ_surjective d))

theorem commutator_eq_map_commutator (d : CentralIsogenyData H₀ B C) :
    commutator (CentralAmalgam d) = (commutator H₀).map (inlAmalgam d) := by
  let q : H₀ × B →* CentralAmalgam d := QuotientGroup.mk' (antiDiagSubgroup d)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective (antiDiagSubgroup d)
  have hE : (commutator (H₀ × B)).map q = commutator (CentralAmalgam d) :=
    map_commutator_of_surjective (f := q) hq
  have hprod : commutator (H₀ × B) =
      (commutator H₀).prod (commutator B) := by
    rw [commutator_def, ← Subgroup.top_prod_top (G := H₀) (N := B)]
    exact Subgroup.commutator_prod_prod (G := H₀) (G' := B)
      (H₁ := (⊤ : Subgroup H₀)) (H₂ := (⊤ : Subgroup H₀))
      (K₁ := (⊤ : Subgroup B)) (K₂ := (⊤ : Subgroup B))
  have hcommB : commutator B = ⊥ := commutator_eq_bot (G := B)
  have hmapEq : ((commutator H₀).prod (⊥ : Subgroup B)).map q =
      (commutator H₀).map (inlAmalgam d) := by
    ext y
    constructor
    · intro hy
      rw [Subgroup.mem_map] at hy
      rcases hy with ⟨⟨h, b⟩, hx, rfl⟩
      rw [Subgroup.mem_prod] at hx
      have hb : b = 1 := by simpa using hx.2
      refine ⟨h, hx.1, ?_⟩
      rw [hb]
      rfl
    · intro hy
      rw [Subgroup.mem_map] at hy
      rcases hy with ⟨h, hh, rfl⟩
      rw [Subgroup.mem_map]
      refine ⟨(h, 1), ?_, ?_⟩
      · rw [Subgroup.mem_prod]
        exact ⟨hh, by simp⟩
      · rfl
  rw [← hE, hprod, hcommB]
  exact hmapEq

theorem commutator_eq_inl_range_of_perfect (d : CentralIsogenyData H₀ B C)
    (hperf : commutator H₀ = ⊤) :
    commutator (CentralAmalgam d) = (inlAmalgam d).range := by
  rw [commutator_eq_map_commutator d, hperf]
  exact (MonoidHom.range_eq_map (inlAmalgam d)).symm

def liftHom (d : CentralIsogenyData H₀ B C) {G : Type uG} [Group G]
    (fH : H₀ →* G) (fB : B →* G)
    (hcomm : ∀ h b, fH h * fB b = fB b * fH h)
    (hagree : ∀ c, fH (d.iH c) = fB (d.iB c)) :
    CentralAmalgam d →* G :=
  QuotientGroup.lift (antiDiagSubgroup d)
    { toFun := fun x => fH x.1 * fB x.2
      map_one' := by simp
      map_mul' := by
        rintro ⟨h1, b1⟩ ⟨h2, b2⟩
        simp only [Prod.mk_mul_mk, map_mul]
        calc
          fH h1 * fH h2 * (fB b1 * fB b2) =
              (fH h1 * (fH h2 * fB b1)) * fB b2 := by group
          _ = (fH h1 * (fB b1 * fH h2)) * fB b2 := by rw [hcomm h2 b1]
          _ = (fH h1 * fB b1) * (fH h2 * fB b2) := by group }
    (by
      rintro x ⟨c, rfl⟩
      rw [MonoidHom.mem_ker]
      change fH (d.iH c) * fB ((d.iB c)⁻¹) = 1
      rw [hagree c, map_inv, mul_inv_cancel])

lemma liftHom_inl (d : CentralIsogenyData H₀ B C) {G : Type uG} [Group G]
    (fH : H₀ →* G) (fB : B →* G)
    (hcomm : ∀ h b, fH h * fB b = fB b * fH h)
    (hagree : ∀ c, fH (d.iH c) = fB (d.iB c)) (h : H₀) :
    liftHom d fH fB hcomm hagree (inlAmalgam d h) = fH h := by
  simp [liftHom, inlAmalgam]

lemma liftHom_inr (d : CentralIsogenyData H₀ B C) {G : Type uG} [Group G]
    (fH : H₀ →* G) (fB : B →* G)
    (hcomm : ∀ h b, fH h * fB b = fB b * fH h)
    (hagree : ∀ c, fH (d.iH c) = fB (d.iB c)) (b : B) :
    liftHom d fH fB hcomm hagree (inrAmalgam d b) = fB b := by
  simp [liftHom, inrAmalgam]

theorem liftHom_unique (d : CentralIsogenyData H₀ B C) {G : Type uG} [Group G]
    (fH : H₀ →* G) (fB : B →* G)
    (hcomm : ∀ h b, fH h * fB b = fB b * fH h)
    (hagree : ∀ c, fH (d.iH c) = fB (d.iB c)) (ψ : CentralAmalgam d →* G)
    (hψH : ψ.comp (inlAmalgam d) = fH)
    (hψB : ψ.comp (inrAmalgam d) = fB) :
    ψ = liftHom d fH fB hcomm hagree := by
  ext x
  rcases x with ⟨h, b⟩
  have hH : ψ (inlAmalgam d h) = fH h := by
    simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hψH h
  have hB : ψ (inrAmalgam d b) = fB b := by
    simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hψB b
  change ψ (QuotientGroup.mk' (antiDiagSubgroup d) (h, b)) =
    liftHom d fH fB hcomm hagree
      (QuotientGroup.mk' (antiDiagSubgroup d) (h, b))
  rw [mk_pair_eq_inl_mul_inr, map_mul, map_mul, hH, hB, liftHom_inl, liftHom_inr]

theorem pullback_quotToD_identities (d : CentralIsogenyData H₀ B C)
    {G : Type uG} [Group G] (ϕ : H₀ ⧸ d.iH.range →* G) :
    (ϕ.comp (quotToD d)).comp (inlAmalgam d) =
        ϕ.comp (QuotientGroup.mk' d.iH.range) ∧
      (ϕ.comp (quotToD d)).comp (inrAmalgam d) = 1 := by
  constructor
  · ext h
    simp [inlAmalgam, quotToD]
  · ext b
    simp [inrAmalgam, quotToD]

theorem hom_descends_to_D_iff (d : CentralIsogenyData H₀ B C)
    {G : Type uG} [Group G] (ψ : CentralAmalgam d →* G) :
    (ψ.comp (inrAmalgam d) = 1) ↔
      ∃! ϕ : H₀ ⧸ d.iH.range →* G, ϕ.comp (quotToD d) = ψ := by
  constructor
  · intro hψ
    let fH : H₀ →* G := ψ.comp (inlAmalgam d)
    have hkill : d.iH.range ≤ fH.ker := by
      rintro _ ⟨c, rfl⟩
      rw [MonoidHom.mem_ker]
      have hcomp : fH (d.iH c) = 1 := by
        change ψ (inlAmalgam d (d.iH c)) = 1
        rw [inlAmalgam_comp_eq_inrAmalgam_comp d c]
        simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hψ (d.iB c)
      exact hcomp
    let ϕ : H₀ ⧸ d.iH.range →* G := QuotientGroup.lift d.iH.range fH hkill
    have hϕ : ϕ.comp (quotToD d) = ψ := by
      apply QuotientGroup.monoidHom_ext (N := antiDiagSubgroup d)
      ext x
      rcases x with ⟨h, b⟩
      have hψb : ψ (inrAmalgam d b) = 1 := by
        simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hψ b
      simp [ϕ, fH, quotToD]
      change ψ (inlAmalgam d h) =
        ψ (QuotientGroup.mk' (antiDiagSubgroup d) (h, b))
      rw [mk_pair_eq_inl_mul_inr, map_mul, hψb, mul_one]
    refine ⟨ϕ, hϕ, ?_⟩
    intro ϕ' hϕ'
    ext q
    obtain ⟨e, he⟩ := quotToD_surjective d q
    have heq : ϕ'.comp (quotToD d) = ϕ.comp (quotToD d) := by
      rw [hϕ', hϕ]
    have hval : ϕ' (quotToD d e) = ϕ (quotToD d e) := by
      simpa [MonoidHom.comp_apply] using DFunLike.congr_fun heq e
    rw [he] at hval
    exact hval
  · rintro ⟨ϕ, hϕ, _huniq⟩
    ext b
    rw [← hϕ]
    simp [MonoidHom.comp_apply, quotToD, inrAmalgam]

def rightBInvariantToFun (d : CentralIsogenyData H₀ B C) (X : Type uX)
    (f : {f : CentralAmalgam d → X // ∀ e b, f (e * inrAmalgam d b) = f e}) :
    H₀ ⧸ d.iH.range → X :=
  fun q => Quotient.liftOn' q (fun h => f.1 (inlAmalgam d h)) (by
    intro h1 h2 hrel
    have heq : (QuotientGroup.mk' d.iH.range h1 : H₀ ⧸ d.iH.range) =
        QuotientGroup.mk' d.iH.range h2 := Quotient.sound hrel
    have hmem : h1 / h2 ∈ d.iH.range := (QuotientGroup.eq_iff_div_mem).mp heq
    rcases hmem with ⟨c, hc⟩
    have h1_eq : h1 = d.iH c * h2 := by
      rw [hc]
      rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one]
    have hinl : inlAmalgam d h1 =
        inrAmalgam d (d.iB c) * inlAmalgam d h2 := by
      rw [h1_eq, map_mul, inlAmalgam_comp_eq_inrAmalgam_comp]
    change f.1 (inlAmalgam d h1) = f.1 (inlAmalgam d h2)
    rw [hinl, inrAmalgam_central d (d.iB c) (inlAmalgam d h2)]
    exact f.2 (inlAmalgam d h2) (d.iB c))

def rightBInvariantInvFun (d : CentralIsogenyData H₀ B C) (X : Type uX)
    (g : H₀ ⧸ d.iH.range → X) :
    { f : CentralAmalgam d → X // ∀ e b, f (e * inrAmalgam d b) = f e } :=
  ⟨fun e => g (quotToD d e), by
    intro e b
    change g (quotToD d (e * inrAmalgam d b)) = g (quotToD d e)
    rw [map_mul]
    have hb : quotToD d (inrAmalgam d b) = 1 := by
      simp [inrAmalgam, quotToD]
    rw [hb, mul_one]⟩

noncomputable def rightBInvariantEquiv (d : CentralIsogenyData H₀ B C) (X : Type uX) :
    { f : CentralAmalgam d → X // ∀ e b, f (e * inrAmalgam d b) = f e } ≃
      (H₀ ⧸ d.iH.range → X) where
  toFun := rightBInvariantToFun d X
  invFun := rightBInvariantInvFun d X
  left_inv f := by
    apply Subtype.ext
    funext e
    rcases exists_eq_inl_mul_inr d e with ⟨h, b, he⟩
    rw [he]
    have hb : quotToD d (inrAmalgam d b) = 1 := by
      simp [inrAmalgam, quotToD]
    change rightBInvariantToFun d X f
        (quotToD d (inlAmalgam d h * inrAmalgam d b)) =
      f.1 (inlAmalgam d h * inrAmalgam d b)
    rw [map_mul, hb, mul_one]
    change f.1 (inlAmalgam d h) = f.1 (inlAmalgam d h * inrAmalgam d b)
    exact (f.2 (inlAmalgam d h) b).symm
  right_inv g := by
    funext q
    refine QuotientGroup.induction_on q ?_
    intro h
    change g (quotToD d (inlAmalgam d h)) = g (QuotientGroup.mk' d.iH.range h)
    have hq : quotToD d (inlAmalgam d h) = QuotientGroup.mk' d.iH.range h := by
      simp [inlAmalgam, quotToD]
    rw [hq]

theorem level_invariant_descent (d : CentralIsogenyData H₀ B C) {X : Type uX}
    (KE : Subgroup (CentralAmalgam d)) (KD : Subgroup (H₀ ⧸ d.iH.range))
    (hsurj : KE.map (quotToD d) = KD) (g : H₀ ⧸ d.iH.range → X) :
    (∀ q : H₀ ⧸ d.iH.range, ∀ k ∈ KD, g (q * k) = g q) ↔
      (∀ e : CentralAmalgam d, ∀ k ∈ KE,
        g (quotToD d (e * k)) = g (quotToD d e)) := by
  constructor
  · intro h e k hk
    rw [map_mul]
    exact h (quotToD d e) (quotToD d k) (by rw [← hsurj]; exact ⟨k, hk, rfl⟩)
  · intro h q k hk
    have hkmap : k ∈ KE.map (quotToD d) := by rwa [hsurj]
    rcases hkmap with ⟨kE, hkE, rfl⟩
    obtain ⟨e, he⟩ := quotToD_surjective d q
    rw [← he]
    simpa [map_mul] using h e kE hkE

end Liuxiv.CentralIsogenyAmalgam
