import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M13
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M10
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M11
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M12

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M13.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open RamanujanPetersson
open WeierstrassCurve TauCeti TauCeti.Isogeny
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.EndRingW
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem zsmul_cancel {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    {n : ℤ} (hn : n ≠ 0) {u v : Hom W₁ W₂} (h : n • u = n • v) : u = v := by
  have h1 : n • (u - v) = 0 := by rw [smul_sub, h, sub_self]
  have h2 := QuadraticMap.map_smul (Hom.degreeForm W₁ W₂) n (u - v)
  rw [h1] at h2
  simp only [map_zero, Hom.degreeForm_apply, smul_eq_mul] at h2
  have h3 : ((u - v).degree : ℤ) = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd (mul_self_eq_zero.1 h) hn
    · exact h
  have h4 : (u - v).degree = 0 := by exact_mod_cast h3
  exact sub_eq_zero.mp ((Hom.degree_eq_zero_iff _).1 h4)
private theorem not_dvd_one_free : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.le_of_dvd (by norm_num) h
  have := (Fact.out : p.Prime).two_le
  omega
section Intertwine
variable (W W' : WeierstrassCurve F) [W.IsElliptic] [W'.IsElliptic]
  (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
  (φ : Isogeny (W).toAffine (W').toAffine)
  (hker : geomKer φ = torsionIdealW W hW 𝔞) (hcop : Nat.Coprime φ.degree p)
include hker hcop
theorem exists_intertwiner_sepW (α : Hom (W).toAffine (W).toAffine)
    (hα : Nat.Coprime α.degree p) :
    ∃ β : Hom (W').toAffine (W').toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  haveI := charP_of_expChar (F := F) (p := p)
  have hz : α ≠ 0 := by
    rintro rfl
    rw [Hom.degree_zero, Nat.coprime_zero_left] at hα
    exact (Fact.out : p.Prime).one_lt.ne' hα
  set α' := Hom.toIsogeny hz with hα'
  have hαα : Hom.ofIsogeny α' = α := Hom.ofIsogeny_toIsogeny hz
  have hdeg : Nat.Coprime (φ.comp α').degree p := by
    rw [Isogeny.degree_comp]
    refine Nat.Coprime.mul_left hcop ?_
    rw [← Hom.degree_ofIsogeny, hαα]; exact hα
  have hle : geomKer φ ≤ geomKer (φ.comp α') := by
    intro P hP
    have hP' : act α P ∈ geomKer φ := by
      rw [hker] at hP ⊢; exact act_mem_torsionIdealW W hW 𝔞 α hP
    show act (Hom.ofIsogeny (φ.comp α')) P = 0
    rw [act_ofIsogeny_comp, hαα]
    exact hP'
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ (φ.comp α') hcop hdeg hle
  refine ⟨Hom.ofIsogeny θ, ?_⟩
  rw [Hom.ofIsogeny_comp_ofIsogeny, hθ, ← Hom.ofIsogeny_comp_ofIsogeny, hαα]
theorem frob_comp_isogenyW :
    (frobEndW W').comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp (frobEndW W) := by
  unfold frobEndW
  rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp]
theorem exists_intertwinerW
    (α : Hom (W).toAffine (W).toAffine) :
    ∃ β : Hom (W').toAffine (W').toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  obtain ⟨k, l, -, -, hk⟩ := exists_degree_translateW (p := p) W hW α 1 not_dvd_one_free
  set f := α + (((k : ℤ) * 1)) • (1 : Hom (W).toAffine (W).toAffine) +
    (((l : ℤ) * 1)) • frobEndW W with hf
  have hcf : Nat.Coprime f.degree p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_)
    intro h
    exact hk (by exact_mod_cast h)
  obtain ⟨βf, hβf⟩ := exists_intertwiner_sepW W W' hW 𝔞 φ hker hcop f hcf
  refine ⟨βf - (((k : ℤ) * 1)) • (1 : Hom (W').toAffine (W').toAffine) -
    (((l : ℤ) * 1)) • frobEndW W', ?_⟩
  have hφf : (Hom.ofIsogeny φ).comp f = (Hom.ofIsogeny φ).comp α +
      ((k : ℤ) * 1) • Hom.ofIsogeny φ + ((l : ℤ) * 1) • (Hom.ofIsogeny φ).comp (frobEndW W) := by
    rw [hf, Hom.comp_add, Hom.comp_add, Hom.comp_zsmul, Hom.comp_zsmul, Hom.one_def, Hom.comp_id]
  rw [Hom.sub_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, hβf, hφf,
    frob_comp_isogenyW W W' hW 𝔞 φ hker hcop, Hom.one_def, Hom.id_comp]
  abel
theorem exists_comp_of_killsW
    (a : Hom (W).toAffine (W).toAffine)
    (ha : ∀ P ∈ geomKer φ, act a P = 0) :
    ∃ χ : Hom (W').toAffine (W).toAffine,
      a = χ.comp (Hom.ofIsogeny φ) := by
  haveI := charP_of_expChar (F := F) (p := p)
  set N : ℤ := (φ.degree : ℤ) with hN
  have hpN : ¬ (p : ℤ) ∣ N := by
    intro h
    have h' : p ∣ φ.degree := Int.natCast_dvd_natCast.mp (by simpa [hN] using h)
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hcop) h'
    exact (Fact.out : p.Prime).one_lt.ne' this
  obtain ⟨k, l, -, -, hk⟩ := exists_degree_translateW (p := p) W hW a N hpN
  set f := a + (((k : ℤ) * N)) • (1 : Hom (W).toAffine (W).toAffine) +
    (((l : ℤ) * N)) • frobEndW W with hf
  have hN1 : (N • (1 : Hom (W).toAffine (W).toAffine)) =
      (Hom.ofIsogeny φ).dual.comp (Hom.ofIsogeny φ) := by
    rw [Hom.dual_comp_self, Hom.degree_ofIsogeny, hN, natCast_zsmul, Hom.one_def]
  have hkN : (((k : ℤ) * N)) • (1 : Hom (W).toAffine (W).toAffine) +
      (((l : ℤ) * N)) • frobEndW W =
      (((k : ℤ) • (Hom.ofIsogeny φ).dual) +
        (l : ℤ) • ((Hom.ofIsogeny φ).dual.comp (frobEndW W'))).comp (Hom.ofIsogeny φ) := by
    rw [Hom.add_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_assoc, frob_comp_isogenyW W W' hW 𝔞 φ hker hcop,
      ← Hom.comp_assoc, mul_smul, mul_smul, hN1]
    rw [← hN1, Hom.zsmul_comp, Hom.one_def, Hom.id_comp]
  have hcf : Nat.Coprime f.degree p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_)
    intro h
    exact hk (by exact_mod_cast h)
  have hz : f ≠ 0 := by
    rintro h0
    rw [h0, Hom.degree_zero, Nat.coprime_zero_left] at hcf
    exact (Fact.out : p.Prime).one_lt.ne' hcf
  set f' := Hom.toIsogeny hz
  have hff : Hom.ofIsogeny f' = f := Hom.ofIsogeny_toIsogeny hz
  have hle : geomKer φ ≤ geomKer f' := by
    intro P hP
    show act (Hom.ofIsogeny f') P = 0
    have h0 : act (Hom.ofIsogeny φ) P = 0 := hP
    have h1 : act (((k : ℤ) * N) • (1 : Hom (W).toAffine (W).toAffine) +
        (((l : ℤ) * N)) • frobEndW W) P = 0 := by
      rw [hkN, RamanujanPetersson.act_comp, h0, map_zero]
    rw [hff, hf, add_assoc, RamanujanPetersson.act_add, ha P hP, zero_add, h1]
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ f' hcop (by
    rw [← Hom.degree_ofIsogeny, hff]; exact hcf) hle
  refine ⟨Hom.ofIsogeny θ - (((k : ℤ) • (Hom.ofIsogeny φ).dual) +
        (l : ℤ) • ((Hom.ofIsogeny φ).dual.comp (frobEndW W'))), ?_⟩
  rw [Hom.sub_comp, Hom.ofIsogeny_comp_ofIsogeny, hθ, hff, ← hkN, hf]
  abel
theorem exists_intertwiner_of_endW
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
      (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (β : Hom (W').toAffine (W').toAffine) :
    ∃ α : Hom (W).toAffine (W).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  set e := OrdinaryEnd.ringEquiv hW with he
  set φ' := Hom.ofIsogeny φ with hφ'
  set N : ℕ := φ.degree with hN
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  set D : Hom (W).toAffine (W).toAffine :=
    φ'.dual.comp (β.comp φ') with hD
  have hφφd : φ'.comp φ'.dual = (N : ℤ) • Hom.id (W').toAffine := by
    rw [Hom.comp_dual_self, hφ', Hom.degree_ofIsogeny, hN, natCast_zsmul]
  have hann : ∀ s : OrdinaryEnd hW, s ∈ 𝔞 →
      ∃ χ : Hom (W').toAffine (W).toAffine, e s = χ.comp φ' := by
    intro s hs
    have h1 : s ∈ annOfW W hW (torsionIdealW W hW 𝔞) := by
      rw [annOf_torsionIdealW W hW 𝔞 h𝔞 hc𝔞]; exact hs
    rw [← hker] at h1
    exact exists_comp_of_killsW W W' hW 𝔞 φ hker hcop (e s) (fun P hP => h1 P hP)
  have hmem : ∀ χ : Hom (W').toAffine (W).toAffine,
      e.symm (χ.comp φ') ∈ 𝔞 := by
    intro χ
    rw [← annOf_torsionIdealW W hW 𝔞 h𝔞 hc𝔞, ← hker]
    intro P hP
    show act (e (e.symm (χ.comp φ'))) P = 0
    rw [RingEquiv.apply_symm_apply, RamanujanPetersson.act_comp]
    have h0 : act φ' P = 0 := hP
    rw [h0, map_zero]
  have hle : Ideal.span {e.symm D} * 𝔞 ≤ Ideal.span {(N : OrdinaryEnd hW)} * 𝔞 := by
    rw [Ideal.span_singleton_mul_le_iff]
    intro s hs
    obtain ⟨χ, hχ⟩ := hann s hs
    have key : s * e.symm D = (N : OrdinaryEnd hW) * e.symm ((χ.comp β).comp φ') := by
      apply e.injective
      rw [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hχ,
        map_natCast, Hom.mul_def, hD, Hom.comp_assoc, ← Hom.comp_assoc φ', hφφd, Hom.zsmul_comp,
        Hom.id_comp, Hom.comp_zsmul, ← Hom.comp_assoc χ, ← nsmul_eq_mul, natCast_zsmul]
    rw [mul_comm (e.symm D) s, key]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hmem _)
  obtain ⟨α₀, hα₀⟩ := dvd_of_span_mul_le 𝔞 h𝔞 _ _ hle
  refine ⟨e α₀, ?_⟩
  refine zsmul_cancel hN0 ?_
  have hD2 : D = (N : ℤ) • e α₀ := by
    have := congrArg e hα₀
    rw [RingEquiv.apply_symm_apply, map_mul, map_natCast] at this
    rw [this, ← nsmul_eq_mul, natCast_zsmul]
  have hφD : φ'.comp D = (N : ℤ) • β.comp φ' := by
    rw [hD, ← Hom.comp_assoc, hφφd, Hom.zsmul_comp, Hom.id_comp]
  calc (N : ℤ) • β.comp φ' = φ'.comp D := hφD.symm
    _ = φ'.comp ((N : ℤ) • e α₀) := by rw [hD2]
    _ = (N : ℤ) • φ'.comp (e α₀) := Hom.comp_zsmul _ _ _
end Intertwine
theorem endIndex_quotientW (W W' : WeierstrassCurve F)
    [(W).IsElliptic] [(W').IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (φ : Isogeny (W).toAffine (W').toAffine)
    (hker : geomKer φ = torsionIdealW W hW 𝔞) (hcop : Nat.Coprime φ.degree p) :
    endIndexW W' = endIndexW W := by
  classical
  set φ' := Hom.ofIsogeny φ with hφ'
  have huniq : ∀ β₁ β₂ : Hom (W').toAffine (W').toAffine,
      β₁.comp φ' = β₂.comp φ' → β₁ = β₂ := by
    intro β₁ β₂ hh
    have : (β₁ - β₂).comp φ' = 0 := by rw [Hom.sub_comp, hh, sub_self]
    rcases Hom.comp_eq_zero_iff.1 this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (Hom.ofIsogeny_ne_zero φ)
  choose c hc using exists_intertwinerW W W' hW 𝔞 φ hker hcop
  let cH : Hom W.toAffine W.toAffine →+* Hom W'.toAffine W'.toAffine :=
    { toFun := c
      map_one' := huniq _ _ (by rw [hc, Hom.one_def, Hom.one_def, Hom.id_comp, Hom.comp_id])
      map_mul' := fun a b => huniq _ _ (by
        rw [hc, Hom.mul_def, Hom.mul_def, Hom.comp_assoc (c a) (c b) φ', hc b,
          ← Hom.comp_assoc (c a) φ' b, hc a, Hom.comp_assoc φ' a b])
      map_zero' := huniq _ _ (by rw [hc, Hom.comp_zero, Hom.zero_comp])
      map_add' := fun a b => huniq _ _ (by
        rw [hc, Hom.add_comp, hc, hc, Hom.comp_add]) }
  have hcH : ∀ a, cH a = c a := fun a => rfl
  have hbij : Function.Bijective cH := by
    constructor
    · intro a b hab
      have : (c a).comp φ' = (c b).comp φ' := by rw [show c a = c b from hab]
      rw [hc, hc] at this
      have h0 : φ'.comp (a - b) = 0 := by rw [Hom.comp_sub, this, sub_self]
      rcases Hom.comp_eq_zero_iff.1 h0 with h1 | h1
      · exact absurd h1 (Hom.ofIsogeny_ne_zero φ)
      · exact sub_eq_zero.mp h1
    · intro β
      obtain ⟨a, ha⟩ := exists_intertwiner_of_endW W W' hW 𝔞 φ hker hcop h hc𝔞 β
      exact ⟨a, huniq _ _ (by rw [hcH, hc, ha])⟩
  have hfrob : cH (frobEndW W) = frobEndW W' := by
    refine huniq _ _ ?_
    show (c (frobEndW W)).comp φ' = _
    rw [hc, hφ']
    exact (frob_comp_isogenyW W W' hW 𝔞 φ hker hcop).symm
  have hx : endIndexW W = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEndW W} : Set (Hom W.toAffine W.toAffine)))).toAddSubgroup.index := by
    unfold endIndexW; rw [dite_eq_left (inferInstance : (W).IsElliptic)]; rfl
  have hy' : endIndexW W' = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEndW W'} : Set (Hom W'.toAffine W'.toAffine)))).toAddSubgroup.index := by
    unfold endIndexW; rw [dite_eq_left (inferInstance : (W').IsElliptic)]; rfl
  rw [hx, hy']
  let eqv : Hom W.toAffine W.toAffine ≃+* Hom W'.toAffine W'.toAffine := RingEquiv.ofBijective cH hbij
  have hfrob' : eqv (frobEndW W) = frobEndW W' := hfrob
  have := index_adjoin_ringEquiv eqv (frobEndW W)
  rw [hfrob'] at this
  exact this
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.IsoW
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem traceFrob_eq_of_isogenyW (W W' : WeierstrassCurve F) [W.IsElliptic]
    [W'.IsElliptic]
    (φ : Isogeny (W).toAffine (W').toAffine) :
    traceFrob (W') = traceFrob (W) := by
  rw [traceFrob_eq_frobeniusTrace, traceFrob_eq_frobeniusTrace]
  exact (φ.frobeniusTrace_eq).symm
theorem mem_iff_exists_compW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    {V : WeierstrassCurve F} [V.IsElliptic]
    (φ : Isogeny (W).toAffine V.toAffine)
    (hk : geomKer φ = torsionIdealW W hW 𝔞) (hd : φ.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (α : OrdinaryEnd hW) :
    α ∈ 𝔞 ↔ ∃ g : Isogeny.Hom V.toAffine (W).toAffine,
      OrdinaryEnd.ringEquiv hW α = g.comp (Isogeny.Hom.ofIsogeny φ) := by
  classical
  haveI : CharP F p := charP_of_expChar
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hc𝔞
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔞)
  haveI : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  have hNF : (N : F) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff F p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hc𝔞.symm.eq_one_of_dvd h0)
  have hφp : Nat.Coprime φ.degree p := by rw [hd]; exact hc𝔞
  have hnat : ∀ (n : ℕ) (R : GeomPt (W)), actOW W hW (n : OrdinaryEnd hW) R = n • R :=
    fun n R => by
      simp only [actOW, map_natCast]; rfl
  constructor
  · intro hα
    refine factor_end (p := p) φ hφp N hNF (fun P hP => ?_) _ (fun P hP => ?_)
    · rw [hk] at hP
      rw [← hnat]
      exact hP _ hN𝔞
    · rw [hk] at hP
      exact hP α hα
  · rintro ⟨g, hg⟩
    have h2 := annOf_torsionIdealW W hW 𝔞 h𝔞 hc𝔞
    rw [← h2]
    intro P hP
    rw [← hk] at hP
    have hP0 : act (Isogeny.Hom.ofIsogeny φ) P = 0 := hP
    show actOW W hW α P = 0
    have : actOW W hW α P = act (OrdinaryEnd.ringEquiv hW α) P := rfl
    rw [this, hg, RamanujanPetersson.act_comp, hP0]
    exact (act g).map_zero
theorem invClass_eq_of_isoW (W W₁ W₂ : WeierstrassCurve F)
    [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 𝔟 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (h𝔟 : IsUnit (𝔟 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (hc𝔟 : (Nat.card (OrdinaryEnd hW ⧸ 𝔟)).Coprime p)
    (φ₁ : Isogeny (W).toAffine (W₁).toAffine)
    (φ₂ : Isogeny (W).toAffine (W₂).toAffine)
    (hk₁ : geomKer φ₁ = torsionIdealW W hW 𝔞) (hk₂ : geomKer φ₂ = torsionIdealW W hW 𝔟)
    (hd₁ : φ₁.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (hd₂ : φ₂.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔟))
    (θ : Isogeny (W₁).toAffine (W₂).toAffine) (hθ : θ.degree = 1) :
    invClass 𝔞 h𝔞 = invClass 𝔟 h𝔟 := by
  classical
  set O := OrdinaryEnd hW
  set e := OrdinaryEnd.ringEquiv hW with he
  set N₂ := Nat.card (O ⧸ 𝔟) with hN₂
  have hA := mem_iff_exists_compW W hW 𝔞 h𝔞 hc𝔞 φ₁ hk₁ hd₁
  have hB := mem_iff_exists_compW W hW 𝔟 h𝔟 hc𝔟 φ₂ hk₂ hd₂
  obtain ⟨c, hct, htc⟩ := exists_inverse_hom θ hθ
  set t := Isogeny.Hom.ofIsogeny θ with ht
  set f₁ := Isogeny.Hom.ofIsogeny φ₁
  set f₂ := Isogeny.Hom.ofIsogeny φ₂
  set ψ' : Isogeny.Hom (W).toAffine (W).toAffine :=
    f₂.dual.comp (t.comp f₁) with hψ'
  have key : ∀ g' : Isogeny.Hom (W₂).toAffine (W).toAffine,
      (g'.comp f₂).comp ψ' = (N₂ : ℕ) • ((g'.comp t).comp f₁) := by
    intro g'
    rw [hψ', Isogeny.Hom.comp_assoc g' f₂, ← Isogeny.Hom.comp_assoc f₂ f₂.dual,
      Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, hd₂, ← natCast_zsmul,
      Isogeny.Hom.zsmul_comp, Isogeny.Hom.id_comp, Isogeny.Hom.comp_zsmul, natCast_zsmul,
      Isogeny.Hom.comp_assoc]
  have hE : ∀ (n : ℕ) (a : O), e ((n : O) * a) = n • e a := fun n a => by
    rw [map_mul, map_natCast, nsmul_eq_mul]
  set ψO : O := e.symm ψ' with hψO
  have heψ : e ψO = ψ' := e.apply_symm_apply _
  have hmain : Ideal.span {ψO} * 𝔟 = Ideal.span {(N₂ : O)} * 𝔞 := by
    apply le_antisymm
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g', hg'⟩ := (hB b).1 hb
      have ha : e.symm ((g'.comp t).comp f₁) ∈ 𝔞 :=
        (hA _).2 ⟨g'.comp t, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, ha, e.injective ?_⟩
      rw [hE, e.apply_symm_apply, mul_comm, map_mul, heψ, hg', ← key g']
      rfl
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g, hg⟩ := (hA a).1 ha
      have hb : e.symm ((g.comp c).comp f₂) ∈ 𝔟 :=
        (hB _).2 ⟨g.comp c, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, hb, e.injective ?_⟩
      rw [hE, hg, mul_comm, map_mul, heψ, e.apply_symm_apply]
      have := key (g.comp c)
      rw [Isogeny.Hom.comp_assoc g c t, hct, Isogeny.Hom.comp_id] at this
      exact this
  have hψ0 : ψO ≠ 0 := by
    intro h0
    have : ψ' = 0 := by rw [← heψ, h0, map_zero]
    rw [hψ'] at this
    rcases Isogeny.Hom.comp_eq_zero_iff.1 this with h | h
    · exact Isogeny.Hom.ofIsogeny_ne_zero _ ((Isogeny.Hom.dual_eq_zero_iff).1 h)
    · rcases Isogeny.Hom.comp_eq_zero_iff.1 h with h' | h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
  have hN0 : (N₂ : O) ≠ 0 := by
    have : N₂ ≠ 0 := by
      intro h0
      rw [h0] at hc𝔟
      exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔟)
    exact_mod_cast this
  unfold invClass
  rw [ClassGroup.mk_eq_mk_of_coe_ideal (I' := 𝔞) (J' := 𝔟) h𝔞.unit_spec h𝔟.unit_spec]
  exact ⟨N₂, ψO, hN0, hψ0, hmain.symm⟩
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset WeierstrassCurve
theorem exists_noniso_familyW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic] (hW : W.IsOrdinary p) :
    ∃ S : Finset (WeierstrassCurve (GaloisField p n)),
      Nat.card (ClassGroup (TauCeti.OrdinaryEnd hW)) ≤ S.card ∧
      (∀ W' ∈ S, W'.IsElliptic ∧ traceFrob W' = traceFrob W ∧ endIndexW W' = endIndexW W) ∧
      (∀ W₁ ∈ S, ∀ W₂ ∈ S, ∀ C : VariableChange (GaloisField p n), C • W₁ = W₂ → W₁ = W₂) := by
  classical
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  by_cases hfinite : Finite (ClassGroup (TauCeti.OrdinaryEnd hW))
  swap
  · refine ⟨∅, ?_, by simp, by simp⟩
    haveI := not_finite_iff_infinite.1 hfinite
    rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le _
  haveI := Fintype.ofFinite (ClassGroup (TauCeti.OrdinaryEnd hW))
  choose 𝔞 h𝔞 hcl hcop using fun c => exists_rep_coprimeW W hW c
  have hcard : ∀ c, Nat.card (torsionIdealW W hW (𝔞 c)) =
      Nat.card (TauCeti.OrdinaryEnd hW ⧸ 𝔞 c) :=
    fun c => card_torsionIdealW W hW (𝔞 c) (h𝔞 c) (hcop c)
  have hfin : ∀ c, Finite (torsionIdealW W hW (𝔞 c)) := fun c => by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard c]
    intro h0
    have := hcop c
    rw [h0, Nat.coprime_zero_left] at this
    exact (Fact.out : p.Prime).one_lt.ne' this
  choose Wy hell φ hker using fun c =>
    exists_quotientW W (torsionIdealW W hW (𝔞 c)) (hfin c)
      (by rw [hcard c]; exact hcop c)
      (fun P hP => act_mem_torsionIdealW W hW (𝔞 c) _ hP)
  haveI := hell
  have hdeg : ∀ c, Nat.Coprime (φ c).degree p := fun c => by
    rw [(hker c).2, hcard c]; exact hcop c
  have hiso : ∀ c₁ c₂ (C : VariableChange (GaloisField p n)), C • Wy c₁ = Wy c₂ → c₁ = c₂ := by
    intro c₁ c₂ C hC
    have := invClass_eq_of_isoW W (Wy c₁) (Wy c₂) hW (𝔞 c₁) (𝔞 c₂) (h𝔞 c₁) (h𝔞 c₂)
      (hcop c₁) (hcop c₂) (φ c₁) (φ c₂) (hker c₁).1 (hker c₂).1
      ((hker c₁).2.trans (hcard c₁)) ((hker c₂).2.trans (hcard c₂))
      (TauCeti.Isogeny.variableChangeIsogeny C hC)
      (TauCeti.Isogeny.degree_variableChangeIsogeny C hC)
    rw [hcl c₁, hcl c₂] at this
    exact this
  have hinj : Function.Injective Wy := fun c₁ c₂ h =>
    hiso c₁ c₂ 1 (by rw [one_smul]; exact h)
  refine ⟨Finset.univ.image Wy, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
  · intro W' hW'
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hW'
    refine ⟨hell c, traceFrob_eq_of_isogenyW W (Wy c) (φ c), ?_⟩
    exact endIndex_quotientW W (Wy c) hW (𝔞 c) (h𝔞 c) (hcop c) (φ c) (hker c).1 (hdeg c)
  · intro W₁ h₁ W₂ h₂ C hC
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.1 h₂
    rw [hiso c₁ c₂ C hC]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Lower
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset WeierstrassCurve
private noncomputable def orbitSetW {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) : Finset (Fin 5 → F) := by
  classical
  exact {a | ∃ C : VariableChange F, C • W = weierstrassOfCoeffs a}
private theorem mem_orbitSetW {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) (a : Fin 5 → F) :
    a ∈ orbitSetW W ↔ ∃ C : VariableChange F, C • W = weierstrassOfCoeffs a := by
  classical
  simp [orbitSetW]
theorem ellCount_ge (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t)
    (ht : t ^ 2 < 4 * (p : ℤ) ^ n) (f : ℕ) (hf : 0 < f)
    (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) :
    (variableChangeCard (p ^ n) : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) / 2 ≤
      ellCount (GaloisField p n) t f := by
  set N : ℤ := (4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2 with hNdef
  have hDpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2 := by linarith
  have hNpos : 0 < N := Int.ediv_pos_of_pos_of_dvd hDpos (by positivity) hdvd
  have hVnn : (0 : ℚ) ≤ variableChangeCard (p ^ n) := Nat.cast_nonneg _
  by_cases hmod : N % 4 = 0 ∨ N % 4 = 3
  swap
  · have h0 : hurwitzPrim N = 0 := by
      rw [hurwitzPrim_eq N hNpos, primFormCount_eq_zero_of_mod N hmod]; simp
    rw [h0]; simp
  obtain ⟨W₀, hW₀, hW₀t⟩ := exists_traceFrob_eqW p n hn t hpt ht
  haveI := hW₀
  obtain ⟨W₁, hW₁, hW₁t, hW₁f⟩ := exists_endIndexW_eq p n hn W₀ (by rw [hW₀t]; exact hpt) f hf
    (by rw [hW₀t]; exact hdvd) (by rw [hW₀t]; exact hmod)
  haveI := hW₁
  have hpt₁ : ¬ (p : ℤ) ∣ traceFrob W₁ := by rw [hW₁t, hW₀t]; exact hpt
  have hord : W₁.IsOrdinary p := by
    haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hpt₁
  obtain ⟨S, hSc, hS1, hS2⟩ := exists_noniso_familyW p n hn W₁ hord
  obtain ⟨ω, s, m, hbasis, hω, hrel⟩ := exists_basis_endW p n hn W₁ hord
  rw [hW₁f, hW₁t, hW₀t] at hrel
  have hf0 : (f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
  have hNm : N = 4 * m - s ^ 2 := by
    rw [hNdef, ← hrel, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hf0)]
  have hh : Nat.card (ClassGroup (TauCeti.OrdinaryEnd hord)) = primFormCount N := by
    rw [hNm]
    exact card_classGroup_eq_primFormCount _ ω s m hbasis hω (by linarith)
  have hcardF : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]
  have horb : ∀ W ∈ S, ((orbitSetW W).card : ℚ) * unitCount N = variableChangeCard (p ^ n) := by
    intro W hWS
    obtain ⟨hWe, hWt, hWf⟩ := hS1 W hWS
    haveI := hWe
    have h1 := card_orbit_mul_card_units W
    obtain ⟨-, -, -, -, hcard⟩ := endIndexW_spec p n hn W (by rw [hWt, hW₁t, hW₀t]; exact hpt)
    rw [hWf, hWt, hW₁f, hW₁t, hW₀t] at hcard
    rw [hcard, hcardF] at h1
    unfold orbitSetW
    exact_mod_cast h1
  have hupos : (0 : ℚ) < unitCount N := by
    unfold unitCount; split_ifs <;> norm_num
  have hdisj : ∀ W₁' ∈ S, ∀ W₂' ∈ S, W₁' ≠ W₂' → Disjoint (orbitSetW W₁') (orbitSetW W₂') := by
    intro A hA B hB hAB
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [mem_orbitSetW] at ha hb
    obtain ⟨C₁, h1⟩ := ha
    obtain ⟨C₂, h2⟩ := hb
    apply hAB
    refine hS2 A hA B hB (C₂⁻¹ * C₁) ?_
    rw [mul_smul, h1, ← h2, inv_smul_smul]
  have hsub : S.biUnion orbitSetW ⊆ Finset.univ.filter
      (fun a : Fin 5 → GaloisField p n => (weierstrassOfCoeffs a).Δ ≠ 0 ∧
        traceFrob (weierstrassOfCoeffs a) = t ∧ endIndexW (weierstrassOfCoeffs a) = f) := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨W, hWS, ha⟩ := ha
    rw [mem_orbitSetW] at ha
    obtain ⟨C, hC⟩ := ha
    obtain ⟨hWe, hWt, hWf⟩ := hS1 W hWS
    haveI := hWe
    haveI : (C • W).IsElliptic := inferInstance
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hC]; exact (WeierstrassCurve.IsElliptic.isUnit (W := C • W)).ne_zero
    · rw [← hC, traceFrob_variableChange', hWt, hW₁t, hW₀t]
    · rw [← hC, endIndexW_variableChange, hWf, hW₁f]
  have hge : ∑ W ∈ S, (orbitSetW W).card ≤ ellCount (GaloisField p n) t f := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hsum : (∑ W ∈ S, ((orbitSetW W).card : ℚ)) =
      S.card * (variableChangeCard (p ^ n) / unitCount N) := by
    rw [Finset.sum_congr rfl (g := fun _ => (variableChangeCard (p ^ n) / unitCount N : ℚ))]
    · simp
    · intro W hWS
      rw [eq_div_iff hupos.ne']; exact horb W hWS
  have hge' : (S.card : ℚ) * (variableChangeCard (p ^ n) / unitCount N) ≤
      ellCount (GaloisField p n) t f := by
    rw [← hsum]; exact_mod_cast hge
  have hSq : (primFormCount N : ℚ) ≤ S.card := by
    rw [← hh]; exact_mod_cast hSc
  rw [hurwitzPrim_eq N hNpos]
  calc (variableChangeCard (p ^ n) : ℚ) * (2 * (primFormCount N : ℚ) / unitCount N) / 2
      = (primFormCount N : ℚ) * (variableChangeCard (p ^ n) / unitCount N) := by
        field_simp
    _ ≤ S.card * (variableChangeCard (p ^ n) / unitCount N) :=
        mul_le_mul_of_nonneg_right hSq (div_nonneg hVnn hupos.le)
    _ ≤ _ := hge'
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Singular
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
private def singMap {F : Type*} [Field F] (x : F × F × F × F) : Fin 5 → F :=
  ![x.2.2.1, x.2.2.2, -2 * x.2.1 - x.2.2.1 * x.1,
    -3 * x.1 ^ 2 - 2 * x.2.2.2 * x.1 + x.2.2.1 * x.2.1,
    2 * x.1 ^ 3 + x.2.2.2 * x.1 ^ 2 - x.2.1 ^ 2 - x.2.2.1 * x.1 * x.2.1]
private lemma singMap_delta {F : Type*} [Field F] (x : F × F × F × F) :
    (weierstrassOfCoeffs (singMap x)).Δ = 0 := by
  simp only [weierstrassOfCoeffs, singMap, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp
  ring
private lemma singMap_injective {F : Type*} [Field F] : Function.Injective (singMap (F := F)) := by
  rintro ⟨x0, y0, a1, A2⟩ ⟨x1, y1, b1, B2⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp only [singMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  subst h0 h1
  obtain ⟨u, rfl⟩ : ∃ u, x1 = x0 + u := ⟨x1 - x0, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, y1 = y0 + v := ⟨y1 - y0, by ring⟩
  have hA : -(a1 * u) - 2 * v = 0 := by linear_combination -h2
  have hB : -2 * A2 * u + a1 * v - 3 * u ^ 2 - 6 * u * x0 = 0 := by linear_combination -h3
  have hC : A2 * u ^ 2 + 2 * A2 * u * x0 - a1 * u * v - a1 * u * y0 - a1 * v * x0 + 2 * u ^ 3
      + 6 * u ^ 2 * x0 + 6 * u * x0 ^ 2 - v ^ 2 - 2 * v * y0 = 0 := by linear_combination -h4
  have hu3 : u ^ 3 = 0 := by
    linear_combination (-v - 2 * y0) * hA + (u + 2 * x0) * hB + 2 * hC
  have hu : u = 0 := pow_eq_zero_iff (by norm_num) |>.mp hu3
  subst hu
  have hv2 : v ^ 2 = 0 := by
    linear_combination (-1 : F) * hC - x0 * hB + y0 * hA
  have hv : v = 0 := pow_eq_zero_iff (by norm_num) |>.mp hv2
  subst hv
  simp
theorem card_singular_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card F ^ 4 ≤ #{a : Fin 5 → F | (weierstrassOfCoeffs a).Δ = 0} := by
  classical
  calc Fintype.card F ^ 4 = Fintype.card (F × F × F × F) := by simp [Fintype.card_prod]; ring
    _ = (Finset.univ : Finset (F × F × F × F)).card := by simp
    _ = ((Finset.univ : Finset (F × F × F × F)).map ⟨singMap, singMap_injective⟩).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at ha
      obtain ⟨x, rfl⟩ := ha
      simp [singMap_delta]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Arith.MatConj
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
private def vecEquiv (N : ℕ) (P : Matrix (Fin 2) (Fin 2) (ZMod N)) (hP : IsUnit P.det) :
    PVec N ≃ PVec N where
  toFun u := Matrix.vecMul u P
  invFun u := Matrix.vecMul u P⁻¹
  left_inv u := by
    simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP]
  right_inv u := by
    simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hP]
private lemma addOrderOf_vecMul (N : ℕ) (P : Matrix (Fin 2) (Fin 2) (ZMod N)) (hP : IsUnit P.det)
    (u : PVec N) : addOrderOf (Matrix.vecMul u P) = addOrderOf u := by
  let f : PVec N →+ PVec N :=
    { toFun := fun u => Matrix.vecMul u P
      map_zero' := by simp
      map_add' := fun a b => by simp [Matrix.add_vecMul] }
  exact addOrderOf_injective f (vecEquiv N P hP).injective u
private lemma vecMul_cancel (N : ℕ) (P : Matrix (Fin 2) (Fin 2) (ZMod N)) (hP : IsUnit P.det)
    (u v : PVec N) : Matrix.vecMul u P = Matrix.vecMul v P ↔ u = v :=
  (vecEquiv N P hP).injective.eq_iff
private lemma card_fix_eq (N : ℕ) [NeZero N] (X Y P : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hP : IsUnit P.det) (h : X * P = P * Y) :
    (#{u : PVec N | addOrderOf u = N ∧ Matrix.vecMul u X = u} =
      #{u : PVec N | addOrderOf u = N ∧ Matrix.vecMul u Y = u}) ∧
    (#{u : PVec N | addOrderOf u = N ∧ (Matrix.vecMul u X = u ∨ Matrix.vecMul u X = -u)} =
      #{u : PVec N | addOrderOf u = N ∧ (Matrix.vecMul u Y = u ∨ Matrix.vecMul u Y = -u)}) := by
  have key : ∀ u : PVec N, Matrix.vecMul (Matrix.vecMul u P) Y = Matrix.vecMul (Matrix.vecMul u X) P := by
    intro u; rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, h]
  constructor
  · refine Finset.card_equiv (vecEquiv N P hP) ?_
    intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecEquiv, Equiv.coe_fn_mk]
    rw [addOrderOf_vecMul N P hP, key, vecMul_cancel N P hP]
  · refine Finset.card_equiv (vecEquiv N P hP) ?_
    intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecEquiv, Equiv.coe_fn_mk]
    rw [addOrderOf_vecMul N P hP, key, ← Matrix.neg_vecMul, vecMul_cancel N P hP,
      vecMul_cancel N P hP]
private lemma isCoprime_of_dvd_sub {g g' n : ℤ} (h : IsCoprime g' n) (hd : n ∣ g - g') :
    IsCoprime g n := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨w, hw⟩ := hd
  refine ⟨u, v - u * w, ?_⟩
  have : g = g' + n * w := by linarith
  subst this
  linear_combination huv
private lemma exists_coprime_rep (a b c : ℤ)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → (p : ℤ) ∣ c → False) :
    ∀ N : ℕ, 0 < N → ∃ x y : ℤ, IsCoprime (a * x ^ 2 + b * x * y + c * y ^ 2) (N : ℤ) := by
  intro N
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ N
  · intro p n hp hn _
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have key : ∃ x y : ℤ, ¬ (p : ℤ) ∣ a * x ^ 2 + b * x * y + c * y ^ 2 := by
      by_cases ha : (p : ℤ) ∣ a
      · by_cases hc : (p : ℤ) ∣ c
        · by_cases hs : (p : ℤ) ∣ a + b + c
          · exfalso
            have hb : (p : ℤ) ∣ b := by
              have : b = (a + b + c) - a - c := by ring
              rw [this]; exact (hs.sub ha).sub hc
            exact hprim p hp ha hb hc
          · exact ⟨1, 1, by simpa using hs⟩
        · exact ⟨0, 1, by simpa using hc⟩
      · exact ⟨1, 0, by simpa using ha⟩
    obtain ⟨x, y, hxy⟩ := key
    refine ⟨x, y, ?_⟩
    have h1 : IsCoprime (a * x ^ 2 + b * x * y + c * y ^ 2) (p : ℤ) :=
      (hpz.irreducible.coprime_iff_not_dvd.mpr hxy).symm
    have := h1.pow_right (n := n)
    simpa using this
  · intro h; omega
  · intro _; exact ⟨0, 0, by rw [Nat.cast_one]; exact isCoprime_one_right⟩
  · intro m n hm hn hmn ihm ihn _
    obtain ⟨x₁, y₁, h₁⟩ := ihm (by omega)
    obtain ⟨x₂, y₂, h₂⟩ := ihn (by omega)
    have hc : IsCoprime (m : ℤ) (n : ℤ) := by
      simpa using (Nat.isCoprime_iff_coprime.mpr hmn)
    obtain ⟨u, v, huv⟩ := hc
    set x : ℤ := x₁ * v * n + x₂ * u * m
    set y : ℤ := y₁ * v * n + y₂ * u * m
    have hx1 : (m : ℤ) ∣ x - x₁ := ⟨u * (x₂ - x₁), by simp only [x]; linear_combination x₁ * huv⟩
    have hy1 : (m : ℤ) ∣ y - y₁ := ⟨u * (y₂ - y₁), by simp only [y]; linear_combination y₁ * huv⟩
    have hx2 : (n : ℤ) ∣ x - x₂ := ⟨v * (x₁ - x₂), by simp only [x]; linear_combination x₂ * huv⟩
    have hy2 : (n : ℤ) ∣ y - y₂ := ⟨v * (y₁ - y₂), by simp only [y]; linear_combination y₂ * huv⟩
    have dv : ∀ (k x' y' xx yy : ℤ), k ∣ x' - xx → k ∣ y' - yy →
        k ∣ (a * x' ^ 2 + b * x' * y' + c * y' ^ 2) - (a * xx ^ 2 + b * xx * yy + c * yy ^ 2) := by
      intro k x' y' xx yy hx hy
      obtain ⟨p, hp⟩ := hx
      obtain ⟨r, hr⟩ := hy
      refine ⟨a * (p * (x' + xx)) + b * (p * y' + xx * r) + c * (r * (y' + yy)), ?_⟩
      have e1 : x' = xx + k * p := by linarith
      have e2 : y' = yy + k * r := by linarith
      subst e1 e2
      ring
    refine ⟨x, y, ?_⟩
    have c1 := isCoprime_of_dvd_sub h₁ (dv _ _ _ _ _ hx1 hy1)
    have c2 := isCoprime_of_dvd_sub h₂ (dv _ _ _ _ _ hx2 hy2)
    push_cast
    exact IsCoprime.mul_right c1 c2
private lemma matN_det (N : ℕ) (M : Mat2) : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
  have := RingHom.map_det (Int.castRingHom (ZMod N)) M
  simpa [matN] using this.symm
private lemma isUnit_det_matN (N : ℕ) (M : Mat2) (h : IsCoprime M.det (N : ℤ)) :
    IsUnit (matN N M).det := by
  rw [matN_det]
  obtain ⟨u, v, huv⟩ := h
  have := congrArg (Int.cast : ℤ → ZMod N) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, add_zero] at this
  exact IsUnit.of_mul_eq_one (u : ZMod N) (by rw [mul_comm]; exact this)
private def Cyc (N : ℕ) (T : Mat2) : Prop :=
  ∃ x y : ℤ, IsCoprime (T 0 1 * x ^ 2 + (T 1 1 - T 0 0) * x * y - T 1 0 * y ^ 2) (N : ℤ)
private def cycMat (T : Mat2) (x y : ℤ) : Mat2 :=
  !![x, y; x * T 0 0 + y * T 1 0, x * T 0 1 + y * T 1 1]
private lemma det_cycMat (T : Mat2) (x y : ℤ) :
    (cycMat T x y).det = T 0 1 * x ^ 2 + (T 1 1 - T 0 0) * x * y - T 1 0 * y ^ 2 := by
  simp [cycMat, Matrix.det_fin_two]; ring
private lemma cycMat_mul (T : Mat2) (x y : ℤ) :
    cycMat T x y * T = !![0, 1; -T.det, T 0 0 + T 1 1] * cycMat T x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
private lemma conj_of_cyc (N : ℕ) [NeZero N] (T T' : Mat2)
    (htr : T 0 0 + T 1 1 = T' 0 0 + T' 1 1) (hdet : T.det = T'.det) (h : Cyc N T)
    (h' : Cyc N T') :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧ matN N T * P = P * matN N T' := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨x', y', hxy'⟩ := h'
  have u1 : IsUnit (matN N (cycMat T x y)).det :=
    isUnit_det_matN N _ (by rw [det_cycMat]; exact hxy)
  have u2 : IsUnit (matN N (cycMat T' x' y')).det :=
    isUnit_det_matN N _ (by rw [det_cycMat]; exact hxy')
  have e1 := congrArg (matN N) (cycMat_mul T x y)
  have e2 := congrArg (matN N) (cycMat_mul T' x' y')
  rw [matN_mul, matN_mul] at e1 e2
  have hC : (!![0, 1; -T.det, T 0 0 + T 1 1] : Mat2) = !![0, 1; -T'.det, T' 0 0 + T' 1 1] := by
    rw [hdet, htr]
  rw [hC] at e1
  generalize matN N (cycMat T x y) = X1 at *
  generalize matN N (cycMat T' x' y') = X2 at *
  generalize matN N !![0, 1; -T'.det, T' 0 0 + T' 1 1] = C at *
  have i1 : X1⁻¹ * X1 = 1 := Matrix.nonsing_inv_mul _ u1
  have i2 : X1 * X1⁻¹ = 1 := Matrix.mul_nonsing_inv _ u1
  have h1 : matN N T * X1⁻¹ = X1⁻¹ * C := by
    calc matN N T * X1⁻¹ = X1⁻¹ * (X1 * matN N T) * X1⁻¹ := by
          simp only [← Matrix.mul_assoc, i1, Matrix.one_mul]
      _ = X1⁻¹ * C := by
          rw [e1]; simp only [Matrix.mul_assoc, i2, Matrix.mul_one]
  refine ⟨X1⁻¹ * X2, ?_, ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det]
    exact ((Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr u1))).mul
      ((Matrix.isUnit_iff_isUnit_det _).mpr u2)
  · rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← e2, ← Matrix.mul_assoc]
private lemma key_conj (N : ℕ) [NeZero N] (s f : ℤ) (T T' : Mat2)
    (htr : T 0 0 + T 1 1 = T' 0 0 + T' 1 1) (hdet : T.det = T'.det) (h : Cyc N T)
    (h' : Cyc N T') :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (s • (1 : Mat2) + f • T) * P = P * matN N (s • (1 : Mat2) + f • T') := by
  obtain ⟨P, hP, hPT⟩ := conj_of_cyc N T T' htr hdet h h'
  refine ⟨P, hP, ?_⟩
  have e : ∀ T : Mat2, matN N (s • (1 : Mat2) + f • T) =
      (s : ZMod N) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) + (f : ZMod N) • matN N T := by
    intro T; ext i j
    simp only [matN, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  rw [e, e]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hPT, one_mul, mul_one]
theorem fixPlus_eq_Z (N : ℕ) [NeZero N] (A B : Mat2) (P : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hP : IsUnit P.det) (h : matN N A * P = P * matN N B) : fixPlus N A = fixPlus N B :=
  (card_fix_eq N _ _ P hP h).1
theorem fixN_eq_Z (N : ℕ) [NeZero N] (A B : Mat2) (P : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hP : IsUnit P.det) (h : matN N A * P = P * matN N B) : fixN N A = fixN N B := by
  unfold fixN
  simp only [rowAct]
  have h2 := (card_fix_eq N _ _ P hP h).2
  congr 1
theorem fixPlus_eq_of_conj (N : ℕ) [NeZero N] (A B P : Mat2) (hP : IsUnit (matN N P).det)
    (h : matN N A * matN N P = matN N P * matN N B) : fixPlus N A = fixPlus N B :=
  fixPlus_eq_Z N A B _ hP h
theorem fixN_eq_of_conj (N : ℕ) [NeZero N] (A B P : Mat2) (hP : IsUnit (matN N P).det)
    (h : matN N A * matN N P = matN N P * matN N B) : fixN N A = fixN N B :=
  fixN_eq_Z N A B _ hP h
private lemma sq_mod_four (t : ℤ) :
    (t % 2 = 0 ∧ t ^ 2 % 4 = 0) ∨ (t % 2 = 1 ∧ t ^ 2 % 4 = 1) := by
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
    left; refine ⟨h, ?_⟩
    have : t ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    omega
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
    right; refine ⟨h, ?_⟩
    have : t ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
    omega
private lemma formMat_eq (t a b c s : ℤ) (h : t - b = 2 * s) :
    formMat t a b c = !![s, -c; a, s + b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [formMat] <;> omega
private lemma principal_data (X : ℤ) (hX : X % 4 = 0 ∨ X % 4 = 3) :
    (X % 2 = 0 ∨ X % 2 = 1) ∧ 4 * ((X + X % 2) / 4) = X + X % 2 := by omega
private lemma ordMat_eq (t : ℤ) (q : ℕ) (f X s₀ : ℤ) (hf : 0 < f)
    (hX : 4 * (q : ℤ) - t ^ 2 = f ^ 2 * X) (h : t - f * (X % 2) = 2 * s₀) :
    ordMat t q f = !![s₀, -(f * ((X + X % 2) / 4)); f, s₀ + f * (X % 2)] := by
  have : (4 * (q : ℤ) - t ^ 2) / f ^ 2 = X := by
    rw [hX]; exact Int.mul_ediv_cancel_left _ (by positivity)
  unfold ordMat
  simp only [this]
  exact formMat_eq _ _ _ _ _ h
private lemma parity_t (t f X : ℤ) (q : ℕ) (hX : 4 * (q : ℤ) - t ^ 2 = f ^ 2 * X)
    (hm : X % 4 = 0 ∨ X % 4 = 3) : (t - f * (X % 2)) % 2 = 0 := by
  rcases sq_mod_four f with ⟨hf2, hf4⟩ | ⟨hf2, hf4⟩
  · obtain ⟨m, hm'⟩ : ∃ m, f = 2 * m := ⟨f / 2, by omega⟩
    have h1 : t ^ 2 + 4 * (m ^ 2 * X) = 4 * q := by rw [hm'] at hX; linarith
    have h2 : f * (X % 2) = 2 * (m * (X % 2)) := by rw [hm']; ring
    rcases sq_mod_four t with ⟨ht2, ht4⟩ | ⟨ht2, ht4⟩ <;> omega
  · obtain ⟨m, hm'⟩ : ∃ m, f = 2 * m + 1 := ⟨f / 2, by omega⟩
    have h1 : t ^ 2 + X + 4 * ((m ^ 2 + m) * X) = 4 * q := by rw [hm'] at hX; linarith
    have hx2 : X % 2 = 0 ∨ X % 2 = 1 := by omega
    rcases sq_mod_four t with ⟨ht2, ht4⟩ | ⟨ht2, ht4⟩ <;> rcases hx2 with h | h <;>
      simp only [h] <;> omega
private lemma cyc_of_entry (N : ℕ) (T : Mat2) (h : IsCoprime (T 1 0) (N : ℤ)) : Cyc N T :=
  ⟨0, 1, by simpa using h.neg_left⟩
private lemma sf_apply (s f : ℤ) (T : Mat2) (i j : Fin 2) :
    (s • (1 : Mat2) + f • T) i j = (if i = j then s else 0) + f * T i j := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
private lemma conj_core (N : ℕ) [NeZero N] (f s₀ k a' b' c' b₀ c₀ : ℤ)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a' → (p : ℤ) ∣ b' → (p : ℤ) ∣ c' → False)
    (hk : 2 * k = b₀ - b') (hb0 : b₀ * b₀ = b₀) (hc0 : 4 * c₀ = 4 * (a' * c') - b' ^ 2 + b₀) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (!![s₀ + f * k, -(f * c'); f * a', s₀ + f * (b' + k)]) * P =
        P * matN N (!![s₀, -(f * c₀); f, s₀ + f * b₀]) := by
  have e1 : (!![s₀ + f * k, -(f * c'); f * a', s₀ + f * (b' + k)] : Mat2) =
      s₀ • (1 : Mat2) + f • !![k, -c'; a', b' + k] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  have e2 : (!![s₀, -(f * c₀); f, s₀ + f * b₀] : Mat2) =
      s₀ • (1 : Mat2) + f • !![0, -c₀; 1, b₀] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp
  rw [e1, e2]
  refine key_conj N s₀ f _ _ ?_ ?_ ?_ ?_
  · simp; linarith
  · simp [Matrix.det_fin_two]
    nlinarith
  · obtain ⟨x, y, h⟩ := exists_coprime_rep (-c') b' (-a')
      (fun p hp h1 h2 h3 => hprim p hp (by simpa using h3) h2 (by simpa using h1)) N
      (Nat.pos_of_ne_zero (NeZero.ne N))
    refine ⟨x, y, ?_⟩
    have e : (!![k, -c'; a', b' + k] : Mat2) 0 1 * x ^ 2 +
        ((!![k, -c'; a', b' + k] : Mat2) 1 1 - (!![k, -c'; a', b' + k] : Mat2) 0 0) * x * y -
        (!![k, -c'; a', b' + k] : Mat2) 1 0 * y ^ 2 =
        -c' * x ^ 2 + b' * x * y + -a' * y ^ 2 := by simp; ring
    rw [e]; exact h
  · exact cyc_of_entry N _ (by simpa using isCoprime_one_left)
private lemma formMat_conj_aux (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f a' b' c' : ℤ) (hf : 0 < f)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a' → (p : ℤ) ∣ b' → (p : ℤ) ∣ c' → False)
    (hD : 4 * (f * a') * (f * c') - (f * b') ^ 2 = 4 * (q : ℤ) - t ^ 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (formMat t (f * a') (f * b') (f * c')) * P = P * matN N (ordMat t q f) := by
  have hX : 4 * (q : ℤ) - t ^ 2 = f ^ 2 * (4 * (a' * c') - b' ^ 2) := by rw [← hD]; ring
  generalize hXd : 4 * (a' * c') - b' ^ 2 = X at hX
  have hXm : X % 4 = 0 ∨ X % 4 = 3 := by
    rcases sq_mod_four b' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  obtain ⟨hb0, hc0⟩ := principal_data X hXm
  have hpar := parity_t t f X q hX hXm
  have hb' : b' % 2 = X % 2 := by
    rcases sq_mod_four b' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  generalize hb₀ : X % 2 = b₀ at *
  generalize hc₀ : (X + b₀) / 4 = c₀ at *
  obtain ⟨k, hk⟩ : ∃ k, 2 * k = b₀ - b' := ⟨(b₀ - b') / 2, by omega⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, t - f * b₀ = 2 * s₀ := ⟨(t - f * b₀) / 2, by
    have : (t - f * b₀) % 2 = 0 := hpar
    omega⟩
  have hA : formMat t (f * a') (f * b') (f * c') =
      !![s₀ + f * k, -(f * c'); f * a', s₀ + f * (b' + k)] := by
    rw [formMat_eq _ _ _ _ (s₀ + f * k) (by linear_combination hs₀ - f * hk)]
    rw [show s₀ + f * k + f * b' = s₀ + f * (b' + k) by ring]
  rw [hA, ordMat_eq t q f X s₀ hf hX (by rw [hb₀]; exact hs₀), hb₀, hc₀]
  refine conj_core N f s₀ k a' b' c' b₀ c₀ hprim hk ?_ ?_
  · rcases hb0 with h | h <;> simp [h]
  · omega
theorem formMat_conj (N : ℕ) [NeZero N] (t a b c : ℤ) (q : ℕ)
    (hD : 4 * a * c - b ^ 2 = 4 * (q : ℤ) - t ^ 2) (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (formMat t a b c) * P = P * matN N (ordMat t q (formGcd a b c)) := by
  obtain ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩⟩ := formGcd_dvd a b c
  have hf : 0 < formGcd a b c := by
    have h0 : 0 ≤ formGcd a b c := by unfold formGcd; positivity
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at ha hb hc
      subst ha hb hc
      simp at hD
      omega
  have hg := formGcd_mul (formGcd a b c) a' b' c' hf
  rw [← ha, ← hb, ← hc] at hg
  generalize formGcd a b c = f at *
  have hprim1 : formGcd a' b' c' = 1 := by
    have : f * formGcd a' b' c' = f * 1 := by rw [← hg, mul_one]
    exact mul_left_cancel₀ hf.ne' this
  have hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a' → (p : ℤ) ∣ b' → (p : ℤ) ∣ c' → False := by
    intro p hp h1 h2 h3
    have h4 : (p : ℤ) ∣ (Int.gcd a' b' : ℤ) := Int.dvd_coe_gcd h1 h2
    have h5 : (p : ℤ) ∣ (Int.gcd (Int.gcd a' b') c' : ℤ) := Int.dvd_coe_gcd h4 h3
    have h6 := (formGcd_eq_one_iff a' b' c').2 hprim1
    rw [h6] at h5
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (by simpa using h5)
  subst ha hb hc
  exact formMat_conj_aux N t q f a' b' c' hf hprim hD
theorem fixPlus_formMat (N : ℕ) [NeZero N] (t a b c : ℤ) (q : ℕ)
    (hD : 4 * a * c - b ^ 2 = 4 * (q : ℤ) - t ^ 2) (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    fixPlus N (formMat t a b c) = fixPlus N (ordMat t q (formGcd a b c)) := by
  obtain ⟨P, hP, h⟩ := formMat_conj N t a b c q hD hpos
  exact fixPlus_eq_Z N _ _ P hP h
theorem fixN_formMat (N : ℕ) [NeZero N] (t a b c : ℤ) (q : ℕ)
    (hD : 4 * a * c - b ^ 2 = 4 * (q : ℤ) - t ^ 2) (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    fixN N (formMat t a b c) = fixN N (ordMat t q (formGcd a b c)) := by
  obtain ⟨P, hP, h⟩ := formMat_conj N t a b c q hD hpos
  exact fixN_eq_Z N _ _ P hP h
private lemma u_sq_data (u X' : ℤ) (hm : X' % 4 = 0 ∨ X' % 4 = 3) :
    ((u ^ 2 * X') % 4 = 0 ∨ (u ^ 2 * X') % 4 = 3) ∧ (u * (X' % 2) - (u ^ 2 * X') % 2) % 2 = 0 := by
  rcases sq_mod_four u with ⟨hu2, hu4⟩ | ⟨hu2, hu4⟩
  · obtain ⟨j, hj⟩ : ∃ j, u ^ 2 = 4 * j := ⟨u ^ 2 / 4, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, u = 2 * w := ⟨u / 2, by omega⟩
    have e1 : u ^ 2 * X' = 4 * (j * X') := by rw [hj]; ring
    have e2 : u * (X' % 2) = 2 * (w * (X' % 2)) := by rw [hw]; ring
    omega
  · obtain ⟨j, hj⟩ : ∃ j, u ^ 2 = 4 * j + 1 := ⟨u ^ 2 / 4, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, u = 2 * w + 1 := ⟨u / 2, by omega⟩
    have e1 : u ^ 2 * X' = 4 * (j * X') + X' := by rw [hj]; ring
    have e2 : u * (X' % 2) = 2 * (w * (X' % 2)) + X' % 2 := by rw [hw]; ring
    omega
theorem ordMat_mul_conj (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f u : ℤ) (hf : 0 < f)
    (hu : 0 < u) (hcop : IsCoprime u (N : ℤ))
    (hdvd : (u * f) ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 0 ∨
      ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 3) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (ordMat t q f) * P = P * matN N (ordMat t q (u * f)) := by
  obtain ⟨X', hX'⟩ := hdvd
  have hdiv : (4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2 = X' := by
    rw [hX']; exact Int.mul_ediv_cancel_left _ (by positivity)
  rw [hdiv] at hmod
  obtain ⟨hXm, hpar2⟩ := u_sq_data u X' hmod
  have hX : 4 * (q : ℤ) - t ^ 2 = f ^ 2 * (u ^ 2 * X') := by rw [hX']; ring
  have hpf := parity_t t f (u ^ 2 * X') q hX hXm
  have hpuf := parity_t t (u * f) X' q hX' hmod
  obtain ⟨sf, hsf⟩ : ∃ s, t - f * ((u ^ 2 * X') % 2) = 2 * s :=
    ⟨(t - f * ((u ^ 2 * X') % 2)) / 2, by omega⟩
  obtain ⟨s', hs'⟩ : ∃ s, t - (u * f) * (X' % 2) = 2 * s :=
    ⟨(t - (u * f) * (X' % 2)) / 2, by omega⟩
  have eF := ordMat_eq t q f (u ^ 2 * X') sf hf hX hsf
  have eU := ordMat_eq t q (u * f) X' s' (by positivity) hX' hs'
  obtain ⟨hb01, hc4⟩ := principal_data _ hXm
  obtain ⟨hb01', hc4'⟩ := principal_data _ hmod
  obtain ⟨m, hm⟩ : ∃ m, 2 * m = u * (X' % 2) - (u ^ 2 * X') % 2 := ⟨(u * (X' % 2) - (u ^ 2 * X') % 2) / 2, by omega⟩
  rw [eF, eU]
  generalize hb : (u ^ 2 * X') % 2 = b at *
  generalize hb' : X' % 2 = b' at *
  generalize hc : (u ^ 2 * X' + b) / 4 = c at *
  generalize hc' : (X' + b') / 4 = c' at *
  have hsf' : sf = s' + f * m := by
    have : 2 * sf = 2 * (s' + f * m) := by linear_combination -hsf + hs' - f * hm
    omega
  subst hsf'
  have e1 : (!![s' + f * m, -(f * c); f, s' + f * m + f * b] : Mat2) =
      s' • (1 : Mat2) + f • !![m, -c; 1, b + m] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  have e2 : (!![s', -(u * f * c'); u * f, s' + u * f * b'] : Mat2) =
      s' • (1 : Mat2) + f • !![0, -(u * c'); u, u * b'] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [e1, e2]
  refine key_conj N s' f _ _ ?_ ?_ ?_ ?_
  · simp; linarith
  · simp [Matrix.det_fin_two]
    have h1 : b * b = b := by rcases hb01 with h | h <;> simp [h]
    have h2 : b' * b' = b' := by rcases hb01' with h | h <;> simp [h]
    have key : m * (b + m) + c = u ^ 2 * c' := by
      have : 4 * (m * (b + m) + c) = 4 * (u ^ 2 * c') := by
        linear_combination hc4 - u ^ 2 * hc4' + (2 * m + b + u * b') * hm - h1 + u ^ 2 * h2
      linarith
    linear_combination key
  · exact cyc_of_entry N _ (by simpa using isCoprime_one_left)
  · exact cyc_of_entry N _ (by simpa using hcop)
theorem fixPlus_ordMat_mul (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f u : ℤ) (hf : 0 < f) (hu : 0 < u)
    (hcop : IsCoprime u (N : ℤ)) (hpos : 0 < 4 * (q : ℤ) - t ^ 2)
    (hdvd : (u * f) ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 0 ∨
      ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 3) :
    fixPlus N (ordMat t q (u * f)) = fixPlus N (ordMat t q f) := by
  obtain ⟨P, hP, h⟩ := ordMat_mul_conj N t q f u hf hu hcop hdvd hmod
  exact (fixPlus_eq_Z N _ _ P hP h).symm
theorem fixN_ordMat_mul (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f u : ℤ) (hf : 0 < f) (hu : 0 < u)
    (hcop : IsCoprime u (N : ℤ)) (hpos : 0 < 4 * (q : ℤ) - t ^ 2)
    (hdvd : (u * f) ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 0 ∨
      ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 3) :
    fixN N (ordMat t q (u * f)) = fixN N (ordMat t q f) := by
  obtain ⟨P, hP, h⟩ := ordMat_mul_conj N t q f u hf hu hcop hdvd hmod
  exact (fixN_eq_Z N _ _ P hP h).symm
private lemma rowAct_neg (N : ℕ) (u : PVec N) (M : Mat2) : rowAct N u (-M) = -rowAct N u M := by
  have : matN N (-M) = -matN N M := by ext i j; simp [matN]
  simp [rowAct, this, Matrix.vecMul_neg]
private lemma even_card_neg (N : ℕ) [NeZero N] (S : Finset (PVec N)) (hS : ∀ v ∈ S, -v ∈ S)
    (hne : ∀ v ∈ S, -v ≠ v) : 2 ∣ S.card := by
  have h : ∑ x ∈ S, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun v _ => -v) (fun a _ => by decide) (fun a ha _ => hne a ha) hS
      (fun a _ => neg_neg a)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h
private lemma neg_ne_self (N : ℕ) [NeZero N] (hN : 3 ≤ N) (v : PVec N) (hv : addOrderOf v = N) :
    -v ≠ v := by
  intro h
  have h2 : 2 • v = 0 := by rw [two_nsmul]; nth_rewrite 1 [← h]; exact neg_add_cancel v
  have := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hv] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega
private lemma fixN_two_mul (N : ℕ) [NeZero N] (hN : 3 ≤ N) (M : Mat2) :
    fixPlus N M + fixPlus N (-M) = 2 * fixN N M := by
  set S : Finset (PVec N) :=
    {v | addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)} with hSdef
  have h1 : fixPlus N M + fixPlus N (-M) = S.card := by
    unfold fixPlus
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [hSdef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        rowAct_neg, neg_eq_iff_eq_neg]
      tauto
    · rw [Finset.disjoint_filter]
      intro v _ ⟨hv, h1⟩ ⟨_, h2⟩
      rw [rowAct_neg, neg_eq_iff_eq_neg] at h2
      rw [h1] at h2
      exact neg_ne_self N hN v hv h2.symm
  have h2 : 2 ∣ S.card := by
    refine even_card_neg N S ?_ ?_
    · intro v hv
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨by rw [addOrderOf_neg]; exact hv.1, ?_⟩
      have : rowAct N (-v) M = -rowAct N v M := by simp [rowAct, Matrix.neg_vecMul]
      rw [this]
      rcases hv.2 with h | h
      · left; rw [h]
      · right; rw [h]
    · intro v hv
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact neg_ne_self N hN v hv.1
  have h3 : fixN N M = S.card / 2 := rfl
  omega
theorem fixN_eq_half (N : ℕ) [NeZero N] (hN : 3 ≤ N) (M : Mat2) :
    (fixN N M : ℚ) = ((fixPlus N M : ℚ) + fixPlus N (-M)) / 2 := by
  have := fixN_two_mul N hN M
  have h : ((fixPlus N M : ℚ) + fixPlus N (-M)) = 2 * fixN N M := by exact_mod_cast this
  rw [h]; ring
theorem fixPlus_neg_ordMat (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f : ℤ) (hf : 0 < f)
    (hpos : 0 < 4 * (q : ℤ) - t ^ 2) (hdvd : f ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / f ^ 2) % 4 = 0 ∨ ((4 * (q : ℤ) - t ^ 2) / f ^ 2) % 4 = 3) :
    fixPlus N (-ordMat t q f) = fixPlus N (ordMat (-t) q f) := by
  obtain ⟨X, hX⟩ := hdvd
  have hdiv : (4 * (q : ℤ) - t ^ 2) / f ^ 2 = X := by
    rw [hX]; exact Int.mul_ediv_cancel_left _ (by positivity)
  rw [hdiv] at hmod
  have hX2 : 4 * (q : ℤ) - (-t) ^ 2 = f ^ 2 * X := by rw [← hX]; ring
  have hpf := parity_t t f X q hX hmod
  obtain ⟨sf, hsf⟩ : ∃ s, t - f * (X % 2) = 2 * s := ⟨(t - f * (X % 2)) / 2, by omega⟩
  have eF := ordMat_eq t q f X sf hf hX hsf
  have eG := ordMat_eq (-t) q f X (-sf - f * (X % 2)) hf hX2 (by linarith)
  obtain ⟨hb01, hc4⟩ := principal_data _ hmod
  rw [eF, eG]
  generalize X % 2 = b at *
  generalize (X + b) / 4 = c at *
  have e1 : -(!![sf, -(f * c); f, sf + f * b] : Mat2) =
      (-sf - f * b) • (1 : Mat2) + f • !![b, c; -1, 0] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  have e2 : (!![-sf - f * b, -(f * c); f, -sf - f * b + f * b] : Mat2) =
      (-sf - f * b) • (1 : Mat2) + f • !![0, -c; 1, b] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [e1, e2]
  obtain ⟨P, hP, h⟩ := key_conj N (-sf - f * b) f !![b, c; -1, 0] !![0, -c; 1, b]
    (by simp) (by simp [Matrix.det_fin_two])
    (cyc_of_entry N _ (by simpa using isCoprime_one_left.neg_left))
    (cyc_of_entry N _ (by simpa using isCoprime_one_left))
  exact fixPlus_eq_Z N _ _ P hP h
theorem fixPlus_le (N : ℕ) [NeZero N] (M : Mat2) : fixPlus N M ≤ N ^ 2 := by
  classical
  unfold fixPlus
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_univ, PVec]
theorem fixN_le (N : ℕ) [NeZero N] (M : Mat2) : fixN N M ≤ N ^ 2 := by
  classical
  unfold fixN
  refine (Nat.div_le_self _ _).trans ((Finset.card_filter_le _ _).trans ?_)
  simp [Finset.card_univ, PVec]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Arith.HNsSum
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
theorem sum_reduced_eq_sum_prim_hns (D : ℤ) (hD : 0 < D) (S : ℤ → ℤ → ℤ → ℚ) (G : ℤ → ℚ)
    (hS : ∀ a b c, IsReducedForm a b c → 4 * a * c - b ^ 2 = D →
      S a b c = hurwitzWeight a b c * G (formGcd a b c)) :
    ∑ x ∈ Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D, S x.1 x.2.1 x.2.2 =
    ∑ f ∈ Finset.Icc (1 : ℤ) D with f ^ 2 ∣ D, hurwitzPrim (D / f ^ 2) * G f := by
  have hL : ∑ x ∈ Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D, S x.1 x.2.1 x.2.2 =
      ∑ x ∈ Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D,
        hurwitzWeight x.1 x.2.1 x.2.2 * G (formGcd x.1 x.2.1 x.2.2) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    exact hS _ _ _ hx.2.1 hx.2.2
  rw [hL]
  have hR : ∑ f ∈ Finset.Icc (1 : ℤ) D with f ^ 2 ∣ D, hurwitzPrim (D / f ^ 2) * G f =
      ∑ f ∈ Finset.Icc (1 : ℤ) D with f ^ 2 ∣ D,
        ∑ x ∈ Finset.Icc (1 : ℤ) (D / f ^ 2) ×ˢ Finset.Icc (-(D / f ^ 2)) (D / f ^ 2) ×ˢ
          Finset.Icc (1 : ℤ) (D / f ^ 2) with
          IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D / f ^ 2 ∧
            Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1,
          hurwitzWeight x.1 x.2.1 x.2.2 * G f := by
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold hurwitzPrim
    rw [Finset.sum_mul]
  rw [hR, Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun p _ => (p.1 * p.2.1, p.1 * p.2.2.1, p.1 * p.2.2.2))
    (fun x _ => ⟨formGcd x.1 x.2.1 x.2.2, (x.1 / formGcd x.1 x.2.1 x.2.2,
      x.2.1 / formGcd x.1 x.2.1 x.2.2, x.2.2 / formGcd x.1 x.2.1 x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨f, a, b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hp
    obtain ⟨⟨⟨hf1, hfN⟩, hfd⟩, -, hred, hdisc, -⟩ := hp
    have hf : 0 < f := hf1
    obtain ⟨k, hk⟩ := hfd
    have hkd : D / f ^ 2 = k := by
      rw [hk]; exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [hkd] at hdisc
    have hred' := (reduced_mul f a b c hf).2 hred
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨?_, hred', ?_⟩
    · exact reduced_box _ _ _ D hred' (by rw [hk, ← hdisc]; ring) |>.elim fun h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2 ⊢
        exact ⟨h1, h2.1, h2.2⟩
    · rw [hk, ← hdisc]; ring
  · rintro ⟨a, b, c⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨-, hred, hdisc⟩ := hx
    have hpos := formGcd_pos a b c hred.1
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    generalize hg : formGcd a b c = g at *
    subst ha' hb' hc'
    rw [formGcd_mul g a' b' c' hpos] at hg
    have hprim : formGcd a' b' c' = 1 := by
      have : g * formGcd a' b' c' = g * 1 := by rw [hg, mul_one]
      exact mul_left_cancel₀ hpos.ne' this
    have hred' := (reduced_mul g a' b' c' hpos).1 hred
    have hD' : 4 * a' * c' - b' ^ 2 = D / g ^ 2 := by
      have h2 : g ^ 2 * (4 * a' * c' - b' ^ 2) = D := by rw [← hdisc]; ring
      rw [← h2, Int.mul_ediv_cancel_left _ (by positivity)]
    have hdvd : g ^ 2 ∣ D := ⟨4 * a' * c' - b' ^ 2, by rw [← hdisc]; ring⟩
    have hgN : g ≤ D := by
      have : g ^ 2 ≤ D := Int.le_of_dvd hD hdvd
      nlinarith
    have hbox := reduced_box a' b' c' _ hred' hD'
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product]
    simp only [Finset.mem_Icc] at hbox
    rw [Int.mul_ediv_cancel_left _ hpos.ne', Int.mul_ediv_cancel_left _ hpos.ne',
      Int.mul_ediv_cancel_left _ hpos.ne']
    refine ⟨⟨⟨hpos, hgN⟩, hdvd⟩, hbox, hred', hD', (formGcd_eq_one_iff _ _ _).2 hprim⟩
  · rintro ⟨f, a, b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hp
    obtain ⟨⟨⟨hf1, hfN⟩, hfd⟩, -, hred, hdisc, hprim⟩ := hp
    have hf : 0 < f := hf1
    have hp1 := (formGcd_eq_one_iff _ _ _).1 hprim
    have hG : formGcd (f * a) (f * b) (f * c) = f := by rw [formGcd_mul _ _ _ _ hf, hp1, mul_one]
    simp only [hG, Int.mul_ediv_cancel_left _ hf.ne']
  · rintro ⟨a, b, c⟩ hx
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    have hpos : 0 < formGcd a b c := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      exact formGcd_pos a b c hx.2.1.1
    generalize formGcd a b c = g at *
    subst ha' hb' hc'
    simp only [Int.mul_ediv_cancel_left _ hpos.ne']
  · rintro ⟨f, a, b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hp
    have hf : 0 < f := hp.1.1.1
    have hp1 := (formGcd_eq_one_iff _ _ _).1 hp.2.2.2.2
    have hG : formGcd (f * a) (f * b) (f * c) = f := by rw [formGcd_mul _ _ _ _ hf, hp1, mul_one]
    simp only [hG, weight_mul f a b c hf]
theorem HNs_one_eq_sum (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    HNs N 1 t q = ∑ f ∈ Icc (1 : ℤ) (4 * (q : ℤ) - t ^ 2) with f ^ 2 ∣ 4 * (q : ℤ) - t ^ 2,
      hurwitzPrim ((4 * (q : ℤ) - t ^ 2) / f ^ 2) * (fixN N (ordMat t q f) : ℚ) := by
  unfold HNs
  refine sum_reduced_eq_sum_prim_hns _ hpos
    (fun a b c => hurwitzWeight a b c * (fixN N (((1 : ℕ) : ℤ) • formMat t a b c) : ℚ))
    (fun f => (fixN N (ordMat t q f) : ℚ)) ?_
  intro a b c _ hD
  simp only [Nat.cast_one, one_smul]
  rw [fixN_formMat N t a b c q hD hpos]
theorem HNs_p_eq_sum (N : ℕ) [NeZero N] (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ)
    (hn : 2 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    HNs N p (t / p) (p ^ (n - 2)) =
      ∑ f ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with ((p : ℤ) * f) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
        hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((p : ℤ) * f) ^ 2) * (fixN N (ordMat t (p ^ n) f) : ℚ) := by
  obtain ⟨s, rfl⟩ := hpt
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hts : (p : ℤ) * s / p = s := Int.mul_ediv_cancel_left _ hp0
  rw [hts]
  have hpow : (p : ℤ) ^ n = p ^ 2 * p ^ (n - 2) := by
    rw [← pow_add]; congr 1; omega
  set D' : ℤ := 4 * ((p ^ (n - 2) : ℕ) : ℤ) - s ^ 2 with hD'
  have hDD : 4 * (p : ℤ) ^ n - ((p : ℤ) * s) ^ 2 = p ^ 2 * D' := by
    rw [hD']; push_cast; rw [hpow]; ring
  have hD'pos : 0 < D' := by
    have : 0 < (p : ℤ) ^ 2 * D' := by rw [← hDD]; exact hpos
    exact pos_of_mul_pos_right this (by positivity) |> fun h => by simpa using h
  unfold HNs
  have key := sum_reduced_eq_sum_prim_hns D' hD'pos
    (fun a b c => hurwitzWeight a b c *
      (fixN N (((p : ℕ) : ℤ) • formMat s a b c) : ℚ))
    (fun f => (fixN N (ordMat ((p : ℤ) * s) (p ^ n) f) : ℚ)) ?_
  · simp only []
    rw [show (4 * ((p ^ (n - 2) : ℕ) : ℤ) - s ^ 2) = D' from rfl, key]
    refine Finset.sum_congr ?_ ?_
    · ext f
      simp only [Finset.mem_filter, Finset.mem_Icc, hDD]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · have hp2 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
          nlinarith [mul_le_mul_of_nonneg_right hp2 hD'pos.le]
        · rw [mul_pow]; exact mul_dvd_mul_left _ h3
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · have : f ^ 2 ≤ D' := by
            rw [mul_pow] at h3
            exact Int.le_of_dvd hD'pos (Int.dvd_of_mul_dvd_mul_left (by positivity) h3)
          nlinarith
        · rw [mul_pow] at h3; exact Int.dvd_of_mul_dvd_mul_left (by positivity) h3
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      have hf' : f ^ 2 ∣ D' := by
        have := hf.2
        rw [hDD, mul_pow] at this
        exact Int.dvd_of_mul_dvd_mul_left (by positivity) this
      obtain ⟨k, hk⟩ := hf'
      rw [hDD, hk, mul_pow, show (p : ℤ) ^ 2 * (f ^ 2 * k) = ((p : ℤ) ^ 2 * f ^ 2) * k by ring,
        Int.mul_ediv_cancel_left _ (mul_pos (pow_pos hp1 2) (pow_pos (by have := hf.1.1; omega : (0 : ℤ) < f) 2)).ne',
        Int.mul_ediv_cancel_left _ (pow_pos (by have := hf.1.1; omega : (0 : ℤ) < f) 2).ne']
  · intro a b c hred hD
    have hbs : (s - b) % 2 = 0 := by
      have h4 : s ^ 2 - b ^ 2 = 4 * ((p ^ (n - 2) : ℕ) : ℤ) - 4 * a * c := by rw [hD'] at hD; linarith
      have : (s - b) * (s + b) % 2 = 0 := by
        have : (s - b) * (s + b) = 2 * (2 * ((p ^ (n - 2) : ℕ) : ℤ) - 2 * a * c) := by nlinarith
        omega
      rcases Int.emod_two_eq_zero_or_one (s - b) with h | h
      · exact h
      · exfalso
        have h2 : (s + b) % 2 = 1 := by omega
        have := Int.mul_emod (s - b) (s + b) 2
        rw [h, h2] at this; omega
    have hmat : ((p : ℕ) : ℤ) • formMat s a b c = formMat ((p : ℤ) * s) (p * a) (p * b) (p * c) := by
      obtain ⟨m, hm⟩ : ∃ m, s - b = 2 * m := ⟨(s - b) / 2, by omega⟩
      have e1 : (p : ℤ) * s - p * b = 2 * (p * m) := by rw [← mul_sub, hm]; ring
      have e2 : s + b = 2 * (s - m) := by omega
      have e3 : (p : ℤ) * s + p * b = 2 * (p * (s - m)) := by rw [← mul_add, e2]; ring
      unfold formMat
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e1, e3, hm, e2, Int.mul_ediv_cancel_left _ (two_ne_zero)]
    have hD2 : 4 * (p * a) * (p * c) - (p * b) ^ 2 = 4 * (p : ℤ) ^ n - ((p : ℤ) * s) ^ 2 := by
      rw [hDD, ← hD]; ring
    have hD2' : 4 * (p * a) * (p * c) - (p * b) ^ 2 = 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := by
      rw [hD2]; push_cast; ring
    have hposn : 0 < 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := by push_cast; exact hpos
    rw [hmat, fixN_formMat N _ _ _ _ _ hD2' hposn, formGcd_mul _ _ _ _ hp1]
    have hg := formGcd_pos a b c hred.1
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    generalize formGcd a b c = g at *
    subst ha' hb' hc'
    have hq : (4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) = ((p : ℤ) * g) ^ 2 * (4 * a' * c' - b' ^ 2) := by
      rw [← hD2']; ring
    have hdvd : ((p : ℤ) * g) ^ 2 ∣ 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := ⟨_, hq⟩
    have hdiv : (4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2 =
        4 * a' * c' - b' ^ 2 := by
      rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
    have hmod4 : ((4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2) % 4 = 0 ∨
        ((4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2) % 4 = 3 := by
      rw [hdiv, show 4 * a' * c' = 4 * (a' * c') by ring]
      have h1 : b' ^ 2 % 4 = 0 ∨ b' ^ 2 % 4 = 1 := by
        have : b' ^ 2 % 4 = (b' % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
        have h4 : b' % 4 = 0 ∨ b' % 4 = 1 ∨ b' % 4 = 2 ∨ b' % 4 = 3 := by omega
        rcases h4 with h | h | h | h <;> simp [h] at this <;> omega
      omega
    have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
    rw [fixN_ordMat_mul N ((p : ℤ) * s) (p ^ n) g p hg hp1 hcop hposn hdvd hmod4]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Arith.TowerPrimAux
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
def HeckeRel (p : ℕ) : Prop :=
  ∀ N : ℤ, 0 < N → (N % 4 = 0 ∨ N % 4 = 3) →
    hurwitz ((p : ℤ) ^ 2 * N) = ((p : ℚ) + 1 - kronSym (-N) p) * hurwitz N -
      if (p : ℤ) ^ 2 ∣ N then (p : ℚ) * hurwitz (N / (p : ℤ) ^ 2) else 0
theorem hurwitzPrim_eq_zero_of_mod (N : ℤ) (h : N % 4 = 1 ∨ N % 4 = 2) : hurwitzPrim N = 0 := by
  unfold hurwitzPrim
  apply Finset.sum_eq_zero
  intro x hx
  simp only [Finset.mem_filter] at hx
  obtain ⟨-, -, hd, -⟩ := hx
  exfalso
  rcases Int.emod_two_eq_zero_or_one x.2.1 with hb | hb
  · obtain ⟨k, hk⟩ : ∃ k, x.2.1 = 2 * k := ⟨x.2.1 / 2, by omega⟩
    have : N = 4 * (x.1 * x.2.2 - k ^ 2) := by rw [← hd, hk]; ring
    omega
  · obtain ⟨k, hk⟩ : ∃ k, x.2.1 = 2 * k + 1 := ⟨x.2.1 / 2, by omega⟩
    have : N = 4 * (x.1 * x.2.2 - k ^ 2 - k) - 1 := by rw [← hd, hk]; ring
    omega
theorem kronSym_eq_zero_of_dvd (p : ℕ) (hp : p.Prime) (Z : ℤ) (h : (p : ℤ) ∣ Z) :
    kronSym (-Z) p = 0 := by
  by_cases h2 : p = 2
  · subst h2
    have h' : (2 : ℤ) ∣ -Z := (dvd_neg).2 (by exact_mod_cast h)
    simp only [kronSym, ite_true, h']
  · simp only [kronSym, h2, ite_false]
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hp.ne_zero, fun h1 => ?_⟩
    have h2 : (p : ℤ) ∣ ((-Z).gcd (p : ℤ) : ℤ) :=
      Int.dvd_coe_gcd ((dvd_neg).2 h) dvd_rfl
    rw [h1] at h2
    have := Int.eq_one_of_dvd_one (by positivity) h2
    have := hp.one_lt
    omega
theorem kronSym_sq_mul (p : ℕ) (hp : p.Prime) (f Z : ℤ) (hf : ¬ (p : ℤ) ∣ f) :
    kronSym (-(f ^ 2 * Z)) p = kronSym (-Z) p := by
  by_cases h2 : p = 2
  · subst h2
    have hf2 : f % 2 = 1 := by
      by_contra hc
      exact hf (by push_cast; omega)
    have hm : ∃ m, f ^ 2 = 8 * m + 1 := by
      refine ⟨(f ^ 2 - 1) / 8, ?_⟩
      have : f ^ 2 % 8 = 1 := by
        have : f % 8 = 1 ∨ f % 8 = 3 ∨ f % 8 = 5 ∨ f % 8 = 7 := by omega
        rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
      omega
    obtain ⟨m, hm⟩ := hm
    have e : -(f ^ 2 * Z) = -Z - 8 * (m * Z) := by rw [hm]; ring
    simp only [kronSym, ite_true]
    rw [e]
    split_ifs <;> omega
  · simp only [kronSym, h2, ite_false]
    rw [neg_eq_neg_one_mul, neg_eq_neg_one_mul Z, ← mul_assoc, mul_comm (-1) (f ^ 2), mul_assoc,
      jacobiSym.mul_left]
    have hcop : f.gcd (p : ℤ) = 1 := by
      have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      exact Int.isCoprime_iff_gcd_eq_one.1 ((Prime.coprime_iff_not_dvd hpp).2 hf).symm
    rw [jacobiSym.sq_one' hcop, one_mul]
theorem sqdvd_le (N f : ℤ) (hN : 0 < N) (hf : 1 ≤ f) (h : f ^ 2 ∣ N) : f ≤ N := by
  have := Int.le_of_dvd hN h; nlinarith
theorem sq_eq_of_odd (f : ℤ) (hf : f % 2 = 1) : ∃ m : ℤ, f ^ 2 = 4 * m + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, f = 2 * k + 1 := ⟨f / 2, by omega⟩
  exact ⟨k ^ 2 + k, by rw [hk]; ring⟩
def ScSet (p : ℕ) (Z : ℤ) : Finset ℤ :=
  ((Finset.Icc (1 : ℤ) Z).filter (fun f => f ^ 2 ∣ Z)).filter (fun f => ¬ (p : ℤ) ∣ f)
theorem sum_dvd_part (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) (F : ℤ → ℚ) :
    ∑ f ∈ ((Finset.Icc (1 : ℤ) ((p : ℤ) ^ 2 * Y)).filter (fun f => f ^ 2 ∣ (p : ℤ) ^ 2 * Y)).filter
        (fun f => (p : ℤ) ∣ f), F f =
      ∑ g ∈ (Finset.Icc (1 : ℤ) Y).filter (fun g => g ^ 2 ∣ Y), F ((p : ℤ) * g) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℤ) ≤ p := hp0
  symm
  refine Finset.sum_nbij (fun g => (p : ℤ) * g) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    have hgY : g ≤ Y := sqdvd_le Y g hY h1 h3
    have hpY : (p : ℤ) * Y ≤ (p : ℤ) ^ 2 * Y := by
      have : (p : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hY.le
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ?_⟩, dvd_mul_right _ _⟩
    obtain ⟨k, hk⟩ := h3
    exact ⟨k, by rw [hk]; ring⟩
  · intro a _ b _ h
    exact mul_left_cancel₀ hp0.ne' h
  · intro f hf
    have hf' := Finset.mem_coe.1 hf
    simp only [Finset.mem_filter, Finset.mem_Icc] at hf'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨g, rfl⟩⟩ := hf'
    have hg1 : 1 ≤ g := by
      by_contra hc
      nlinarith
    have h4 : g ^ 2 ∣ Y := by
      have : (p : ℤ) ^ 2 * g ^ 2 ∣ (p : ℤ) ^ 2 * Y := by rw [← mul_pow]; exact h3
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp0.ne')).1 this
    refine ⟨g, Finset.mem_coe.2 ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hg1, sqdvd_le Y g hY hg1 h4⟩, h4⟩
theorem ScSet_sq (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) :
    ((Finset.Icc (1 : ℤ) ((p : ℤ) ^ 2 * Y)).filter (fun f => f ^ 2 ∣ (p : ℤ) ^ 2 * Y)).filter
        (fun f => ¬ (p : ℤ) ∣ f) = ScSet p Y := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp1 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
    nlinarith
  ext f
  simp only [ScSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hcop : IsCoprime (f ^ 2) ((p : ℤ) ^ 2) := ((Prime.coprime_iff_not_dvd hpp).2 h4).symm.pow
    have h5 : f ^ 2 ∣ Y := hcop.dvd_of_dvd_mul_left h3
    exact ⟨⟨⟨h1, sqdvd_le Y f hY h1 h5⟩, h5⟩, h4⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨⟨h1, ?_⟩, dvd_mul_of_dvd_right h3 _⟩, h4⟩
    nlinarith
theorem hurwitz_split (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z) :
    hurwitz Z = ∑ f ∈ ScSet p Z, hurwitzPrim (Z / f ^ 2) +
      if (p : ℤ) ^ 2 ∣ Z then hurwitz (Z / (p : ℤ) ^ 2) else 0 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rw [hurwitz_eq_sum_prim Z hZ, ← Finset.sum_filter_add_sum_filter_not _ (fun f => (p : ℤ) ∣ f), add_comm]
  congr 1
  split_ifs with h
  · obtain ⟨W, rfl⟩ := h
    have hW : 0 < W := pos_of_mul_pos_right hZ (by positivity)
    rw [sum_dvd_part p hp W hW (fun f => hurwitzPrim ((p : ℤ) ^ 2 * W / f ^ 2)),
      Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hp0.ne'), hurwitz_eq_sum_prim W hW]
    refine Finset.sum_congr rfl fun g hg => ?_
    simp only [Finset.mem_filter] at hg
    obtain ⟨k, hk⟩ := hg.2
    have e : (p : ℤ) ^ 2 * W = ((p : ℤ) * g) ^ 2 * k := by rw [hk]; ring
    rw [e, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (mul_ne_zero hp0.ne' (by
      rintro rfl; simp at hk; omega))), hk, Int.mul_ediv_cancel_left _ (by
      rintro h0; rw [pow_eq_zero_iff (by norm_num)] at h0; subst h0; simp at hk; omega)]
  · apply Finset.sum_eq_zero
    intro f hf
    exfalso
    simp only [Finset.mem_filter] at hf
    obtain ⟨⟨-, h2⟩, h3⟩ := hf
    exact h (dvd_trans (by rw [pow_two, pow_two]; exact mul_dvd_mul h3 h3) h2)
theorem ScSet_sq' (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) :
    ScSet p ((p : ℤ) ^ 2 * Y) = ScSet p Y := ScSet_sq p hp Y hY
theorem prim_sq_mul_of_hecke (p : ℕ) (hp : p.Prime) (hH : HeckeRel p) :
    ∀ n : ℕ, ∀ Z : ℤ, 0 < Z → Z = n → (p ≠ 2 ∨ Z % 4 = 0 ∨ Z % 4 = 3) →
      hurwitzPrim ((p : ℤ) ^ 2 * Z) = ((p : ℚ) - kronSym (-Z) p) * hurwitzPrim Z := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpZ : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z hZ hZn hmod
  by_cases h4 : Z % 4 = 0 ∨ Z % 4 = 3
  · have hs1 := hurwitz_split p hp ((p : ℤ) ^ 2 * Z) (by positivity)
    rw [ScSet_sq' p hp Z hZ, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ hpZ.ne'] at hs1
    have hs2 := hurwitz_split p hp Z hZ
    have hhe := hH Z hZ h4
    set V : ℚ := if (p : ℤ) ^ 2 ∣ Z then hurwitz (Z / (p : ℤ) ^ 2) else 0 with hV
    set χ : ℚ := (kronSym (-Z) p : ℚ) with hχ
    have hcast : (if (p : ℤ) ^ 2 ∣ Z then (p : ℚ) * hurwitz (Z / (p : ℤ) ^ 2) else 0) = p * V := by
      rw [hV]; split_ifs <;> simp
    rw [hcast] at hhe
    have h1 : (1 : ℤ) ∈ ScSet p Z := by
      simp only [ScSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨le_refl _, by omega⟩, by simp⟩, ?_⟩
      intro h
      have := Int.eq_one_of_dvd_one hp0.le h
      have := hp.one_lt
      omega
    have hrest : ∀ f ∈ (ScSet p Z).erase 1,
        hurwitzPrim ((p : ℤ) ^ 2 * Z / f ^ 2) = ((p : ℚ) - χ) * hurwitzPrim (Z / f ^ 2) := by
      intro f hf
      rw [Finset.mem_erase] at hf
      obtain ⟨hf1, hf⟩ := hf
      simp only [ScSet, Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨⟨hf2, -⟩, ⟨Z', hZ'⟩⟩, hpf⟩ := hf
      have hf2' : 2 ≤ f := by omega
      have hZ'pos : 0 < Z' := by
        by_contra hc
        have : f ^ 2 * Z' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
        omega
      have hf4 : 4 ≤ f ^ 2 := by nlinarith
      have hlt : Z' < Z := by rw [hZ']; nlinarith
      have e1 : Z / f ^ 2 = Z' := by
        rw [hZ']; exact Int.mul_ediv_cancel_left _ (by positivity)
      have e2 : (p : ℤ) ^ 2 * Z / f ^ 2 = (p : ℤ) ^ 2 * Z' := by
        rw [hZ', show (p : ℤ) ^ 2 * (f ^ 2 * Z') = f ^ 2 * ((p : ℤ) ^ 2 * Z') by ring]
        exact Int.mul_ediv_cancel_left _ (by positivity)
      have hkr : kronSym (-Z') p = kronSym (-Z) p := by
        rw [hZ']; exact (kronSym_sq_mul p hp f Z' hpf).symm
      have hmod' : p ≠ 2 ∨ Z' % 4 = 0 ∨ Z' % 4 = 3 := by
        by_cases hp2 : p = 2
        · subst hp2
          have hfo : f % 2 = 1 := by
            by_contra hc
            exact hpf (by push_cast; omega)
          obtain ⟨m, hm⟩ := sq_eq_of_odd f hfo
          have : Z = Z' + 4 * (m * Z') := by rw [hZ', hm]; ring
          right; omega
        · exact Or.inl hp2
      have := ih Z'.toNat (by omega) Z' hZ'pos (by omega) hmod'
      rw [e1, e2, this, hkr]
    have hsum : ∑ f ∈ ScSet p Z, hurwitzPrim ((p : ℤ) ^ 2 * Z / f ^ 2) =
        hurwitzPrim ((p : ℤ) ^ 2 * Z) +
          ((p : ℚ) - χ) * (∑ f ∈ ScSet p Z, hurwitzPrim (Z / f ^ 2) - hurwitzPrim Z) := by
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h1,
        Finset.sum_congr rfl hrest, ← Finset.mul_sum]
      simp
    have hχV : χ * V = 0 := by
      by_cases hpZ2 : (p : ℤ) ^ 2 ∣ Z
      · have : χ = 0 := by
          rw [hχ, kronSym_eq_zero_of_dvd p hp Z (dvd_trans (dvd_pow_self _ two_ne_zero) hpZ2)]
          simp
        rw [this, zero_mul]
      · rw [hV, ite_eq_right hpZ2, mul_zero]
    linear_combination -hsum - hs1 + hhe + ((p : ℚ) - χ) * hs2 - hχV
  · have hp2 : p ≠ 2 := by
      rcases hmod with h | h
      · exact h
      · exfalso; omega
    have hodd : (p : ℤ) % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact_mod_cast (by omega : p % 2 = 1)
    obtain ⟨m, hm⟩ := sq_eq_of_odd p hodd
    rw [hurwitzPrim_eq_zero_of_mod Z (by omega), hurwitzPrim_eq_zero_of_mod ((p : ℤ) ^ 2 * Z)
      (by rw [hm]; have : (4 * m + 1) * Z = Z + 4 * (m * Z) := by ring
          omega)]
    simp
end RamanujanPeterssonGeneral
end
end
