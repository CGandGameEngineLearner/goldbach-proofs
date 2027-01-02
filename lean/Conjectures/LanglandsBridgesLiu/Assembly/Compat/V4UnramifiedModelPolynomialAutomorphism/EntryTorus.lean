-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.EntryTorus.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 668afe701f9eb3a98457ffd6f1a72bfa9f062323078af95888c0809630de4dd8.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.EntryTorusA

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

lemma conj_van_G2
    {p t m d₁ : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP E p]
    {H : Type} [Monoid H]
    (OE : ValuationSubring E) (D : Subfield E)
    (π : OE.comap D.subtype) (hπ_ne : π.val.val ≠ 0)
    (hval_D : ∀ x : D, x ≠ 0 → ∃ n : ℕ, π.val ^ n * x ∈ OE.comap D.subtype)
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ (OE.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q₀ ∈ J, eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q₀ = 0)
    {L_u L₁ : Subfield E}
    (hL₁_eq : L₁ = Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))
    (j₀ : OE.comap D.subtype →+* OE.comap L_u.subtype)
    (hj₀_val : ∀ x : OE.comap D.subtype, (j₀ x).val.val = x.val.val)
    (ι_u_1 : OE.comap L_u.subtype →+* OE.comap L₁.subtype)
    (hι_u_1_val : ∀ x : OE.comap L_u.subtype, (ι_u_1 x).val.val = x.val.val)
    (u_base : (Matrix (Fin m) (Fin m) (OE.comap L_u.subtype))ˣ)
    (u_c : (Matrix (Fin m) (Fin m) (OE.comap L₁.subtype))ˣ)
    (hu_c_eq : u_c = um ι_u_1 u_base)
    (hG₂''_eq : G₂'' = G₂'.map (MulAut.conj (um (L₁.subtype.comp (OE.comap L₁.subtype).subtype) u_c)⁻¹).toMonoidHom)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L₁.subtype)))
    (hJ₂_OL_iff : ∀ f, f ∈ J₂_OL ↔ ∀ g ∈ G₂'', eval₂ (L₁.subtype.comp (OE.comap L₁.subtype).subtype) (matPtL g) f = 0)
    (J₂_base : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L_u.subtype)))
    (hJ₂_base_eq : J₂_base = (Ideal.map (MvPolynomial.map j₀) J).map (conjPolyEquiv u_base).toRingHom) :
    vanIdeal G₂'' = Ideal.map (MvPolynomial.map (L₁.subtype.comp (OE.comap L₁.subtype).subtype)) J₂_OL ∧
    (∀ q₀ ∈ J₂_base, ∀ g ∈ G₂'', eval₂ (L_u.subtype.comp (OE.comap L_u.subtype).subtype) (matPt g) q₀ = 0) := by
  let O := OE.comap D.subtype
  let OL₁ := OE.comap L₁.subtype
  let inclL₁ := L₁.subtype.comp OL₁.subtype
  let incl_u := L_u.subtype.comp (OE.comap L_u.subtype).subtype
  have hD_L1 : D ≤ L₁ := fun _ hx => by rw [hL₁_eq]; exact Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩)
  let j₁ : O →+* OL₁ := ((Subfield.inclusion hD_L1).comp O.subtype).codRestrict OL₁ (fun x => x.2)
  have hJ₂_E : vanIdeal G₂'' = Ideal.map (MvPolynomial.map inclL₁) J₂_OL := by
    ext f; constructor
    · intro hf
      let u_c_E := um inclL₁ u_c
      have hconj : conjPoly u_c_E⁻¹ f ∈ vanIdeal G₂' := fun y hy => by
        have h := eval₂_conjPoly (RingHom.id E) u_c_E⁻¹ y f
        exact h.trans (hf _ (by rw [hG₂''_eq]; exact ⟨y, hy, rfl⟩))
      have hmem_J : conjPoly u_c_E⁻¹ f ∈ Ideal.map (MvPolynomial.map (D.subtype.comp O.subtype)) J :=
        mem_map_J_of_vanish_E D.subtype O.toSubring π (fun h0 => hπ_ne (congrArg Subtype.val h0)) hval_D
          (fun x => matPt (ρ x)) J hJ_iff (conjPoly u_c_E⁻¹ f)
          (fun x => by
            have hpt : matPt (um D.subtype (ρ x)) =
                fun z => D.subtype (matPt (ρ x) z) := by
              funext ⟨bl, i, j⟩; cases bl <;> rfl
            have hx_G₂ : um D.subtype (ρ x) ∈ G₂' :=
              (hG₂_cut _).mpr fun q₀ hq₀ => by
                have h := (hJ_iff q₀).mp hq₀ x
                have hhom := MvPolynomial.hom_eval₂ q₀ O.subtype D.subtype (matPt (ρ x))
                rw [h, map_zero] at hhom
                exact (congrArg (fun fn => eval₂ (D.subtype.comp O.subtype) fn q₀) hpt).trans hhom.symm
            have h1 := hconj _ hx_G₂
            rwa [hpt] at h1)
      have hf_eq : f = conjPoly u_c_E (conjPoly u_c_E⁻¹ f) := by
        rw [conjPoly_comp, inv_mul_cancel, conjPoly_one]
      rw [hf_eq]
      refine Submodule.span_induction
        (p := fun a _ => conjPoly u_c_E a ∈ Ideal.map (MvPolynomial.map inclL₁) J₂_OL)
        ?_ (by simp [conjPoly])
        (fun a b _ _ ha hb => by rw [show conjPoly u_c_E (a + b) = conjPoly u_c_E a + conjPoly u_c_E b from map_add (bind₁ _) _ _]; exact Ideal.add_mem _ ha hb)
        (fun r a _ ha => by rw [smul_eq_mul, show conjPoly u_c_E (r * a) = conjPoly u_c_E r * conjPoly u_c_E a from map_mul (bind₁ _) _ _]; exact Ideal.mul_mem_left _ _ ha) hmem_J
      rintro _ ⟨q₀, hq₀, rfl⟩
      have hrew : conjPoly u_c_E (MvPolynomial.map (D.subtype.comp O.subtype) q₀) =
          MvPolynomial.map inclL₁ (conjPoly u_c (MvPolynomial.map j₁ q₀)) := by
        rw [map_conjPoly_eq, MvPolynomial.map_map]; rfl
      rw [hrew]
      refine Ideal.mem_map_of_mem _ ((hJ₂_OL_iff _).mpr fun g hg => ?_)
      change eval₂ inclL₁ (matPt g) (conjPoly u_c (MvPolynomial.map j₁ q₀)) = 0
      rw [eval₂_conjPoly, eval₂_map]
      rw [hG₂''_eq] at hg; obtain ⟨y, hy, rfl⟩ := hg
      change eval₂ (inclL₁.comp j₁) (matPt (u_c_E * (u_c_E⁻¹ * y * u_c_E) * u_c_E⁻¹)) q₀ = 0
      rw [show u_c_E * (u_c_E⁻¹ * y * u_c_E) * u_c_E⁻¹ = y by group]
      exact (hG₂_cut y).mp hy q₀ hq₀
    · intro hf g hg
      refine Submodule.span_induction
        (p := fun a _ => eval (matPt g) a = 0)
        ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hf
      rintro _ ⟨q₀, hq₀, rfl⟩; rw [eval_map]; exact (hJ₂_OL_iff q₀).mp hq₀ g hg
  have hJ₂_base_sub : ∀ q₀ ∈ J₂_base, ∀ g ∈ G₂'', eval₂ incl_u (matPt g) q₀ = 0 := fun q₀ hq₀ g hg => by
    rw [hJ₂_base_eq] at hq₀
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (conjPolyEquiv u_base).surjective).mp hq₀
    change eval₂ incl_u (matPt g) (conjPoly u_base r) = 0
    rw [eval₂_conjPoly]
    have hg' : ICv.mp incl_u u_base * g * (ICv.mp incl_u u_base)⁻¹ ∈ G₂' := by
      rw [hG₂''_eq] at hg; obtain ⟨y, hy, rfl⟩ := hg
      let u_c_E := um inclL₁ u_c
      have heq : ICv.mp incl_u u_base = u_c_E := by
        dsimp only [u_c_E]; rw [hu_c_eq]; apply Units.ext; apply Matrix.ext; intro i j
        exact (hι_u_1_val (u_base.val i j)).symm
      rw [heq]
      change u_c_E * (u_c_E⁻¹ * y * u_c_E) * u_c_E⁻¹ ∈ G₂'
      have hmid : u_c_E * (u_c_E⁻¹ * y * u_c_E) * u_c_E⁻¹ = y := by group
      rwa [hmid]
    refine Submodule.span_induction
      (p := fun a _ => eval₂ incl_u (matPt (ICv.mp incl_u u_base * g * (ICv.mp incl_u u_base)⁻¹)) a = 0)
      ?_ (by simp)
      (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
      (fun s a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) hr
    rintro _ ⟨w, hw, rfl⟩; rw [eval₂_map]
    have hcomp : incl_u.comp j₀ = D.subtype.comp O.subtype := RingHom.ext hj₀_val
    rw [hcomp]; exact (hG₂_cut _).mp hg' w hw
  exact ⟨hJ₂_E, hJ₂_base_sub⟩

lemma conj_fiber_eq
    {p t m d₁ : ℕ} [Fact p.Prime] {E k : Type} [Field E] [CharP E p] [Field k]
    {H : Type} [Monoid H]
    (OE : ValuationSubring E) (D : Subfield E)
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ (OE.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q₀ ∈ J, eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q₀ = 0)
    {L_u L₁ : Subfield E}
    (hL₁_eq : L₁ = Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))
    (j₀ : OE.comap D.subtype →+* OE.comap L_u.subtype)
    (hj₀_val : ∀ x : OE.comap D.subtype, (j₀ x).val.val = x.val.val)
    (ι_u_1 : OE.comap L_u.subtype →+* OE.comap L₁.subtype)
    (hι_u_1_val : ∀ x : OE.comap L_u.subtype, (ι_u_1 x).val.val = x.val.val)
    (u_base : (Matrix (Fin m) (Fin m) (OE.comap L_u.subtype))ˣ)
    (u_c : (Matrix (Fin m) (Fin m) (OE.comap L₁.subtype))ˣ)
    (hu_c_eq : u_c = um ι_u_1 u_base)
    (hG₂''_eq : G₂'' = G₂'.map (MulAut.conj (um (L₁.subtype.comp (OE.comap L₁.subtype).subtype) u_c)⁻¹).toMonoidHom)
    (red_base : OE.comap L_u.subtype →+* k) (red₁ : OE.comap L₁.subtype →+* k)
    (hred_compat : ∀ x : OE.comap L_u.subtype, red₁ (ι_u_1 x) = red_base x)
    (fiber₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (J₂_base : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L_u.subtype)))
    (hJ₂_base_eq : J₂_base = (Ideal.map (MvPolynomial.map j₀) J).map (conjPolyEquiv u_base).toRingHom)
    (hfiber₀_base : fiber₀ = Ideal.map (MvPolynomial.map red_base) J₂_base)
    {ι_b₁ : Type} [Fintype ι_b₁] (b₁ : ι_b₁ → OE.comap L₁.subtype)
    (hcoord₁ : ∀ x : L₁, ∃ c : ι_b₁ → D,
      x.val = ∑ i : ι_b₁, D.subtype (c i) * (b₁ i).val.val ∧
      (x.val ∈ OE ↔ ∀ i : ι_b₁, D.subtype (c i) ∈ OE))
    (hli₁ : ∀ c : ι_b₁ → D, ∑ i : ι_b₁, D.subtype (c i) * (b₁ i).val.val = 0 → ∀ i, c i = 0)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L₁.subtype)))
    (hJ₂_OL_iff : ∀ f, f ∈ J₂_OL ↔ ∀ g ∈ G₂'', eval₂ (L₁.subtype.comp (OE.comap L₁.subtype).subtype) (matPtL g) f = 0)
    (hJ₂_base_sub : ∀ q₀ ∈ J₂_base, ∀ g ∈ G₂'', eval₂ (L_u.subtype.comp (OE.comap L_u.subtype).subtype) (matPt g) q₀ = 0) :
    Ideal.map (MvPolynomial.map red₁) J₂_OL = fiber₀ := by
  let O := OE.comap D.subtype
  let OL₁ := OE.comap L₁.subtype
  let inclL₁ := L₁.subtype.comp OL₁.subtype
  let incl_u := L_u.subtype.comp (OE.comap L_u.subtype).subtype
  let u_c_E := um inclL₁ u_c
  have hD_L1 : D ≤ L₁ := fun _ hx => by rw [hL₁_eq]; exact Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩)
  let j₁ : O →+* OL₁ := ((Subfield.inclusion hD_L1).comp O.subtype).codRestrict OL₁ (fun x => x.2)
  have hj₁_eq : j₁ = ι_u_1.comp j₀ := RingHom.ext fun x =>
    Subtype.ext (Subtype.ext ((hι_u_1_val (j₀ x)).trans (hj₀_val x)).symm)
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
    have hvan_f : ∀ x : H,
        eval₂ (L₁.subtype.comp OL₁.subtype) (fun z => L₁.subtype (Subfield.inclusion hD_L1 (matPt (ρ x) z)))
          (conjPoly u_c⁻¹ f) = 0 := fun x => by
      have hpt0 : (fun z => L₁.subtype (Subfield.inclusion hD_L1 (matPt (ρ x) z))) =
          matPt (um D.subtype (ρ x)) := by
        funext ⟨bl, i, j⟩; cases bl <;> rfl
      change eval₂ inclL₁ _ (conjPoly u_c⁻¹ f) = 0
      rw [hpt0, eval₂_conjPoly]
      have hx_G₂ : um D.subtype (ρ x) ∈ G₂' :=
        (hG₂_cut _).mpr fun w hw => by
          have h := (hJ_iff w).mp hw x
          have hhom := MvPolynomial.hom_eval₂ w O.subtype D.subtype (matPt (ρ x))
          rw [h, map_zero] at hhom
          have hpt : matPt (um D.subtype (ρ x)) =
              fun z => D.subtype (matPt (ρ x) z) := by
            funext ⟨bl, i, j⟩; cases bl <;> rfl
          exact (congrArg (fun fn => eval₂ (D.subtype.comp O.subtype) fn w) hpt).trans hhom.symm
      have hmem'' : u_c_E⁻¹ * um D.subtype (ρ x) * u_c_E ∈ G₂'' := by
        rw [hG₂''_eq]; exact ⟨_, hx_G₂, rfl⟩
      have h1 := (hJ₂_OL_iff f).mp hf _ hmem''
      have hpt : matPt (ICv.mp inclL₁ u_c⁻¹ *
          um D.subtype (ρ x) * (ICv.mp inclL₁ u_c⁻¹)⁻¹) =
        matPt (u_c_E⁻¹ * um D.subtype (ρ x) * u_c_E) := by
        have hu : ICv.mp inclL₁ u_c⁻¹ = u_c_E⁻¹ := map_inv _ u_c
        rw [hu, inv_inv]
      rw [hpt]; exact h1
    have hf'_mem : conjPoly u_c⁻¹ f ∈ Ideal.map (MvPolynomial.map j₁) J :=
      mem_map_J_of_vanish_OL (Subfield.inclusion hD_L1)
        L₁.subtype L₁.subtype_injective OE O.toSubring (fun _ => Iff.rfl) OL₁.toSubring (fun _ => Iff.rfl)
        j₁ (fun _ => rfl) b₁ hcoord₁ hli₁ (fun x => matPt (ρ x)) J hJ_iff (conjPoly u_c⁻¹ f) hvan_f
    have hf_eq : f = conjPoly u_c (conjPoly u_c⁻¹ f) := by
      rw [conjPoly_comp, inv_mul_cancel, conjPoly_one]
    have hf_mem : f ∈ Ideal.map (MvPolynomial.map ι_u_1) J₂_base := by
      rw [hf_eq]
      refine Submodule.span_induction
        (p := fun a _ => conjPoly u_c a ∈ Ideal.map (MvPolynomial.map ι_u_1) J₂_base)
        ?_ (by simp [conjPoly])
        (fun a b _ _ ha hb => by rw [show conjPoly u_c (a + b) = conjPoly u_c a + conjPoly u_c b from map_add (bind₁ _) _ _]; exact Ideal.add_mem _ ha hb)
        (fun s a _ ha => by rw [smul_eq_mul, show conjPoly u_c (s * a) = conjPoly u_c s * conjPoly u_c a from map_mul (bind₁ _) _ _]; exact Ideal.mul_mem_left _ _ ha) hf'_mem
      rintro _ ⟨w, hw, rfl⟩
      have hrew : conjPoly u_c (MvPolynomial.map j₁ w) =
          MvPolynomial.map ι_u_1 (conjPoly u_base (MvPolynomial.map j₀ w)) := by
        rw [hj₁_eq, ← MvPolynomial.map_map, hu_c_eq, map_conjPoly_eq]
      rw [hrew, hJ₂_base_eq]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hw))
    refine Submodule.span_induction
      (p := fun a _ => MvPolynomial.map red₁ a ∈ fiber₀)
      ?_ (by rw [map_zero]; exact Ideal.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
      (fun r a _ ha => by change MvPolynomial.map red₁ (r * a) ∈ fiber₀; rw [map_mul]; exact Ideal.mul_mem_left _ _ ha) hf_mem
    rintro _ ⟨w, hw, rfl⟩
    change MvPolynomial.map red₁ (MvPolynomial.map ι_u_1 w) ∈ fiber₀
    rw [MvPolynomial.map_map, show red₁.comp ι_u_1 = red_base from RingHom.ext hred_compat,
      hfiber₀_base]
    exact Ideal.mem_map_of_mem _ hw
  · rw [hfiber₀_base]
    refine Ideal.map_le_iff_le_comap.mpr fun q₀ hq₀ => ?_
    change MvPolynomial.map red_base q₀ ∈ Ideal.map (MvPolynomial.map red₁) J₂_OL
    rw [show MvPolynomial.map red_base q₀ = MvPolynomial.map red₁ (MvPolynomial.map ι_u_1 q₀) by
      rw [MvPolynomial.map_map, show red₁.comp ι_u_1 = red_base from RingHom.ext hred_compat]]
    exact Ideal.mem_map_of_mem _ ((hJ₂_OL_iff _).mpr fun g hg => by
      rw [eval₂_map, show inclL₁.comp ι_u_1 = incl_u from RingHom.ext hι_u_1_val]
      exact hJ₂_base_sub q₀ hq₀ g hg)

private lemma red_comm_mem_torus
    {E Γ₀ k : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀] [Field k]
    {m r₂ : ℕ}
    (red_OE' : (Valued.v (R := E)).valuationSubring →+* k)
    (hred_OE'_ker : ∀ x, red_OE' x = 0 ↔ Valued.v (R := E) x.val < 1)
    (hred_OE'_surj : Function.Surjective red_OE')
    (G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hmax_R : ∀ g ∈ R₂', (∀ s : Fin r₂ → kˣ, Commute g.val (torUnit w₂ s).val) →
      ∃ s : Fin r₂ → kˣ, g.val = (torUnit w₂ s).val)
    (hred_G₂''_R₂' : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂'' →
      (hle : ∀ i j, Valued.v (R := E) (g.val i j) ≤ 1) →
      (hlei : ∀ i j, Valued.v (R := E) (g.inv i j) ≤ 1) →
      matRedOE (Valued.v (R := E)) red_OE' g hle hlei ∈ R₂')
    (g : (Matrix (Fin m) (Fin m) E)ˣ) (hg : g ∈ G₂'')
    (hle : ∀ i j, Valued.v (R := E) (g.val i j) ≤ 1)
    (hlei : ∀ i j, Valued.v (R := E) (g.inv i j) ≤ 1)
    (hcomm : ∀ t : Fin r₂ → Eˣ, Commute g.val (torUnit w₂ t).val) :
    ∃ s : Fin r₂ → kˣ, ∀ i j, red_OE' ⟨g.val i j, hle i j⟩ = (torUnit w₂ s).val i j := by
  let g_k := matRedOE (Valued.v (R := E)) red_OE' g hle hlei
  have hg_R₂' : g_k ∈ R₂' := hred_G₂''_R₂' g hg hle hlei
  have hcomm_k : ∀ s : Fin r₂ → kˣ, Commute g_k.val (torUnit w₂ s).val := fun s => by
    have hlift : ∀ a : Fin r₂, ∃ x : (Valued.v (R := E)).valuationSubring, red_OE' x = (s a).val ∧ Valued.v (R := E) x.val = 1 :=
      fun a => by
        obtain ⟨x, hx⟩ := hred_OE'_surj (s a).val
        exact ⟨x, hx, le_antisymm x.2 (by
          by_contra hlt; push Not at hlt
          exact (s a).ne_zero (hx.symm.trans ((hred_OE'_ker x).mpr hlt)))⟩
    choose t_O ht_O_red ht_O_v using hlift
    let t_E : Fin r₂ → Eˣ := fun a => Units.mk0 (t_O a).val (fun h0 => by
      have := ht_O_v a; rw [h0, map_zero] at this; exact zero_ne_one this)
    let t_O_u : Fin r₂ → ((Valued.v (R := E)).valuationSubring)ˣ := fun a =>
      ⟨t_O a, ⟨(t_O a).val⁻¹, by
          show Valued.v (R := E) (t_O a).val⁻¹ ≤ 1
          rw [map_inv₀, ht_O_v a, inv_one]⟩,
        Subtype.ext (mul_inv_cancel₀ (t_E a).ne_zero),
        Subtype.ext (inv_mul_cancel₀ (t_E a).ne_zero)⟩
    have hce := hcomm t_E
    apply Matrix.ext; intro i j
    have hc := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hce
    rw [Matrix.mul_apply, Matrix.mul_apply] at hc
    have hdiag_v : ∀ l : Fin m, Valued.v (R := E) ((torUnit w₂ t_E).val l l) = 1 := fun l => by
      simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]
      rw [show ((∏ a : Fin r₂, t_E a ^ w₂ l a : Eˣ) : E) = ∏ a : Fin r₂, (t_E a : E) ^ w₂ l a from
        (map_prod (Units.coeHom E) _ _).trans (Finset.prod_congr rfl fun a _ => Units.val_zpow_eq_zpow_val _ _),
        map_prod]
      exact Finset.prod_eq_one fun a _ => by rw [map_zpow₀, show Valued.v (R := E) (t_E a : E) = 1 from ht_O_v a, one_zpow]
    have hdiag_red : ∀ l : Fin m, red_OE' ⟨(torUnit w₂ t_E).val l l, (hdiag_v l).le⟩ = (torUnit w₂ s).val l l := fun l => by
      let u_prod : ((Valued.v (R := E)).valuationSubring)ˣ := ∏ a : Fin r₂, t_O_u a ^ w₂ l a
      have heq_u : (⟨(torUnit w₂ t_E).val l l, (hdiag_v l).le⟩ : (Valued.v (R := E)).valuationSubring) = u_prod.val :=
        Subtype.ext (by
          change (torUnit w₂ t_E).val l l = ((Units.map (Valued.v (R := E)).valuationSubring.subtype.toMonoidHom u_prod : Eˣ) : E)
          rw [show (torUnit w₂ t_E).val l l = ((∏ a : Fin r₂, t_E a ^ w₂ l a : Eˣ) : E) from Matrix.diagonal_apply_eq _ l]
          congr 1; dsimp only [u_prod]
          rw [map_prod]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [map_zpow]; congr 1)
      rw [heq_u]
      change (Units.map red_OE'.toMonoidHom u_prod : k) = (torUnit w₂ s).val l l
      simp only [u_prod, map_prod, torUnit, diagUnit, Matrix.diagonal_apply_eq]
      rw [show (∏ a : Fin r₂, Units.map red_OE'.toMonoidHom (t_O_u a ^ w₂ l a) : kˣ) =
        ∏ a : Fin r₂, s a ^ w₂ l a from Finset.prod_congr rfl fun a _ => by
          rw [map_zpow]; congr 1; exact Units.ext (ht_O_red a)]
    change (g_k.val * Matrix.diagonal fun l => ((∏ a : Fin r₂, s a ^ w₂ l a : kˣ) : k)) i j =
      (Matrix.diagonal (fun l => ((∏ a : Fin r₂, s a ^ w₂ l a : kˣ) : k)) * g_k.val) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h1 : g.val i j * ((∏ a : Fin r₂, t_E a ^ w₂ j a : Eˣ) : E) =
        ((∏ a : Fin r₂, t_E a ^ w₂ i a : Eˣ) : E) * g.val i j := by
      let dE : Fin m → E := fun l => ((∏ a : Fin r₂, t_E a ^ w₂ l a : Eˣ) : E)
      have hL : (∑ x, g.val i x * Matrix.diagonal dE x j) = g.val i j * dE j := by
        rw [Finset.sum_eq_single j (fun x _ hx => by rw [Matrix.diagonal_apply_ne dE hx, mul_zero])
          (fun h => (h (Finset.mem_univ j)).elim), Matrix.diagonal_apply_eq]
      have hR : (∑ x, Matrix.diagonal dE i x * g.val x j) = dE i * g.val i j := by
        rw [Finset.sum_eq_single i (fun x _ hx => by rw [Matrix.diagonal_apply_ne dE hx.symm, zero_mul])
          (fun h => (h (Finset.mem_univ i)).elim), Matrix.diagonal_apply_eq]
      exact hL.symm.trans (hc.trans hR)
    have h2 := congrArg red_OE' (show (⟨g.val i j, hle i j⟩ : (Valued.v (R := E)).valuationSubring) *
        ⟨(torUnit w₂ t_E).val j j, (hdiag_v j).le⟩ =
        ⟨(torUnit w₂ t_E).val i i, (hdiag_v i).le⟩ * ⟨g.val i j, hle i j⟩ from Subtype.ext (by
          change g.val i j * (torUnit w₂ t_E).val j j = (torUnit w₂ t_E).val i i * g.val i j
          simpa [torUnit, diagUnit, Matrix.diagonal_apply_eq] using h1))
    rw [map_mul, map_mul, hdiag_red j, hdiag_red i] at h2
    have hg_eq : g_k.val i j = red_OE' ⟨g.val i j, hle i j⟩ := rfl
    rw [hg_eq]
    simpa [torUnit, diagUnit, Matrix.diagonal_apply_eq] using h2
  obtain ⟨s, hs⟩ := hmax_R g_k hg_R₂' hcomm_k
  exact ⟨s, fun i j => congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) hs⟩

private lemma finish_model_and_datum
    {p t m r₂ c d_sep d₁ : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₁_pos : 0 < d₁) (hd_sep_1 : d_sep ∣ d₁)
    {E Γ₀ k : Type} [Field E] [CharP E p] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    [Field k] [CharP k p] [IsAlgClosed k]
    {H : Type} [Monoid H]
    (OE : ValuationSubring E) (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    (D : Subfield E)
    (π : OE.comap D.subtype) (hπ_ne : π.val.val ≠ 0) (hπ0_lt : Valued.v (R := E) π.val.val < 1)
    (hval_D : ∀ x : D, x ≠ 0 → ∃ n : ℕ, π.val ^ n * x ∈ OE.comap D.subtype)
    (red_OE : OE →+* k) (hred_OE_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (redO : OE.comap D.subtype →+* k)
    (hred_OE_O : ∀ x : OE.comap D.subtype, red_OE ⟨x.val.val, x.2⟩ = redO x)
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ (OE.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map redO) J)
    (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR_eq : ∀ y, y ∈ R ↔ ∀ f ∈ fiber, eval (matPt y) f = 0)
    (G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q₀ ∈ J, eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q₀ = 0)
    (hG₂_cl : ∀ y : (Matrix (Fin m) (Fin m) E)ˣ, (∀ f ∈ vanIdeal G₂', eval (matPt y) f = 0) → y ∈ G₂')
    (hG₂_irr : ∀ a b, a * b ∈ vanIdeal G₂' → a ∈ vanIdeal G₂' ∨ b ∈ vanIdeal G₂')
    (hG₂_red : ∀ N : Subgroup G₂', N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥)
    (w₂ : Fin m → Fin r₂ → ℤ) (R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hR₂_data : RootS.Data R₂_pairs)
    (b₂_k : (Matrix (Fin m) (Fin m) k)ˣ)
    (R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR₂'_eq : R₂' = R.map (MulAut.conj b₂_k⁻¹).toMonoidHom)
    (hM_R : PinBundle.Model R₂' w₂ R₂_pairs)
    (fiber₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hvan_R₂' : vanIdeal R₂' = fiber₀)
    {L_u L₁ : Subfield E}
    (hL₁_eq : L₁ = Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))
    (j₀ : OE.comap D.subtype →+* OE.comap L_u.subtype)
    (hj₀_val : ∀ x : OE.comap D.subtype, (j₀ x).val.val = x.val.val)
    (ι_u_1 : OE.comap L_u.subtype →+* OE.comap L₁.subtype)
    (hι_u_1_val : ∀ x : OE.comap L_u.subtype, (ι_u_1 x).val.val = x.val.val)
    (u_base : (Matrix (Fin m) (Fin m) (OE.comap L_u.subtype))ˣ)
    (u_c : (Matrix (Fin m) (Fin m) (OE.comap L₁.subtype))ˣ)
    (hu_c_eq : u_c = um ι_u_1 u_base)
    (hG₂''_eq : G₂'' = G₂'.map (MulAut.conj (um (L₁.subtype.comp (OE.comap L₁.subtype).subtype) u_c)⁻¹).toMonoidHom)
    (hall_G₂'' : ∀ s : Fin r₂ → Eˣ, torUnit w₂ s ∈ G₂'')
    (red_base : OE.comap L_u.subtype →+* k) (red₁ : OE.comap L₁.subtype →+* k)
    (hred₁_eq : ∀ x : OE.comap L₁.subtype, red₁ x = red_OE ⟨x.val.val, x.2⟩)
    (hred_compat : ∀ x : OE.comap L_u.subtype, red₁ (ι_u_1 x) = red_base x)
    (hu_c_red : um red₁ u_c = b₂_k)
    (J₂_base : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L_u.subtype)))
    (hJ₂_base_eq : J₂_base = (Ideal.map (MvPolynomial.map j₀) J).map (conjPolyEquiv u_base).toRingHom)
    (hfiber₀_base : fiber₀ = Ideal.map (MvPolynomial.map red_base) J₂_base)
    (hw_sep : ∀ (ab cd : Fin m × Fin m),
      (∀ r : Fin r₂, (↑((p ^ t) ^ d_sep - 1) : ℤ) ∣ (w₂ ab.1 r - w₂ ab.2 r) - (w₂ cd.1 r - w₂ cd.2 r)) →
      w₂ ab.1 - w₂ ab.2 = w₂ cd.1 - w₂ cd.2)
    {ι_b₁ : Type} [Fintype ι_b₁] (b₁ : ι_b₁ → OE.comap L₁.subtype)
    (hcoord₁ : ∀ x : L₁, ∃ c : ι_b₁ → D,
      x.val = ∑ i : ι_b₁, D.subtype (c i) * (b₁ i).val.val ∧
      (x.val ∈ OE ↔ ∀ i : ι_b₁, D.subtype (c i) ∈ OE))
    (hli₁ : ∀ c : ι_b₁ → D, ∑ i : ι_b₁, D.subtype (c i) * (b₁ i).val.val = 0 → ∀ i, c i = 0)
    (e₁ : PowerSeries (finSubfieldA E p (t * d₁)) ≃+* OE.comap L₁.subtype)
    (π₁ : OE.comap L₁.subtype) (hπ₁_eq : π₁.val.val = π.val.val) (hπ₁_irr : Irreducible π₁)
    (hdvr₁ : IsDiscreteValuationRing (OE.comap L₁.subtype))
    (heC₁ : ∀ z : finSubfieldA E p (t * d₁), (e₁ (PowerSeries.C z)).val.val = z.1)
    (heX₁ : e₁ PowerSeries.X = π₁)
    (ι_kd₁_OL₁ : finSubfieldA E p (t * d₁) →+* OE.comap L₁.subtype)
    (hι_val : ∀ z : finSubfieldA E p (t * d₁), (ι_kd₁_OL₁ z).val.val = z.1)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k)
    (D_k : MvPolynomial (Bool × Fin m × Fin m) k)
    (hD_span_k : ∀ h ∈ fiber₀, ∃ M : ℕ, D_k ^ M * h ∈ Ideal.span (Set.range g_k))
    (hD_one_k : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) D_k ≠ 0)
    (hjac_one_k : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) (OE.comap L₁.subtype))
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₁)))
    (hg_mem_map : ∀ i, g_OL i ∈ Ideal.map (MvPolynomial.map ι_u_1) J₂_base)
    (hg_red_eq : ∀ i, MvPolynomial.map red₁ (g_OL i) = g_k i)
    (hD_red_eq : MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd = D_k) :
    let OL₁ := OE.comap L₁.subtype
    let inclL₁ := L₁.subtype.comp OL₁.subtype
    let J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL₁) :=
      { carrier := {f | ∀ g ∈ G₂'', eval₂ inclL₁ (matPt g) f = 0}, add_mem' := fun ha hb g hg => by rw [eval₂_add, ha g hg, hb g hg, add_zero]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun r {a} ha g hg => by rw [smul_eq_mul, eval₂_mul, ha g hg, mul_zero] }
    let fiber' : Ideal (MvPolynomial (Bool × Fin m × Fin m) k) := Ideal.map (MvPolynomial.map red₁) J₂_OL
    PinBundle.Model G₂'' w₂ R₂_pairs ∧
    vanIdeal G₂'' = Ideal.map (MvPolynomial.map inclL₁) J₂_OL ∧
    vanIdeal R₂' = fiber' ∧
    (∀ i, g_OL i ∈ J₂_OL) ∧
    (∀ h ∈ fiber', ∃ M : ℕ,
      (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map red₁ (g_OL i))) ∧
    eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ≠ 0 ∧
    eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red₁ (g_OL i))).det ≠ 0 := by
  classical
  intro OL₁ inclL₁ J₂_OL fiber'
  let red_OE' : (Valued.v (R := E)).valuationSubring →+* k :=
    { toFun := fun x => red_OE ⟨x.val, by rw [hval_OE]; exact x.2⟩
      map_one' := map_one red_OE
      map_mul' := fun a b => map_mul red_OE ⟨a.val, by rw [hval_OE]; exact a.2⟩ ⟨b.val, by rw [hval_OE]; exact b.2⟩
      map_zero' := map_zero red_OE
      map_add' := fun a b => map_add red_OE ⟨a.val, by rw [hval_OE]; exact a.2⟩ ⟨b.val, by rw [hval_OE]; exact b.2⟩ }
  have hred_G₂''_R₂' : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂'' →
      (hle : ∀ i j, Valued.v (R := E) (g.val i j) ≤ 1) →
      (hlei : ∀ i j, Valued.v (R := E) (g.inv i j) ≤ 1) →
      matRedOE (Valued.v (R := E)) red_OE' g hle hlei ∈ R₂' :=
    fun g hg hle hlei => by
      rw [hR₂'_eq]
      exact red_G2_conj_mem_R2' D OE hval_OE red_OE red_OE' (fun _ => rfl) redO hred_OE_O L₁ u_c b₂_k
        (fun i j => (hred₁_eq (u_c.val i j)).symm.trans (congrArg (fun M : (Matrix (Fin m) (Fin m) k)ˣ => M.val i j) hu_c_red))
        (fun i j => (hred₁_eq (u_c.inv i j)).symm.trans (congrArg (fun M : (Matrix (Fin m) (Fin m) k)ˣ => M.inv i j) hu_c_red))
        J fiber hfiber_eq R hR_eq G₂' G₂'' hG₂_cut hG₂''_eq g hg hle hlei
  have hG₂''_cl : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ, (∀ f ∈ vanIdeal G₂'', eval (matPt g) f = 0) → g ∈ G₂'' :=
    fun g hg => by
      rw [hG₂''_eq]; let u_c_E := um inclL₁ u_c
      refine ⟨u_c_E * g * u_c_E⁻¹, hG₂_cl _ fun f hf => ?_, by
        change u_c_E⁻¹ * (u_c_E * g * u_c_E⁻¹) * u_c_E⁻¹⁻¹ = g; group⟩
      have hm : conjPoly u_c_E f ∈ vanIdeal G₂'' := fun y hy => by
        rw [hG₂''_eq] at hy; obtain ⟨w, hw, rfl⟩ := hy
        have h := eval₂_conjPoly (RingHom.id E) u_c_E (u_c_E⁻¹ * w * u_c_E) f
        rw [show (ICv.mp (RingHom.id E)) u_c_E = u_c_E from Units.ext (Matrix.ext fun _ _ => rfl),
          show u_c_E * (u_c_E⁻¹ * w * u_c_E) * u_c_E⁻¹ = w by group] at h
        exact h.trans (hf w hw)
      have h := hg _ hm
      have h2 := eval₂_conjPoly (RingHom.id E) u_c_E g f
      rw [show (ICv.mp (RingHom.id E)) u_c_E = u_c_E from Units.ext (Matrix.ext fun _ _ => rfl)] at h2
      exact h2.symm.trans h
  have hG₂''_irr : ∀ a b, a * b ∈ vanIdeal G₂'' → a ∈ vanIdeal G₂'' ∨ b ∈ vanIdeal G₂'' := by
    let u_c_E := um inclL₁ u_c
    have hconj_van : ∀ q₀, q₀ ∈ vanIdeal G₂'' ↔ conjPoly u_c_E⁻¹ q₀ ∈ vanIdeal G₂' := fun q₀ => by
      constructor
      · intro hp y hy
        have h := eval₂_conjPoly (RingHom.id E) u_c_E⁻¹ y q₀
        rw [show (ICv.mp (RingHom.id E)) u_c_E⁻¹ = u_c_E⁻¹ from Units.ext (Matrix.ext fun _ _ => rfl), inv_inv] at h
        exact h.trans (hp _ (by rw [hG₂''_eq]; exact ⟨y, hy, rfl⟩))
      · intro hp y hy
        rw [hG₂''_eq] at hy; obtain ⟨w, hw, rfl⟩ := hy
        have h := eval₂_conjPoly (RingHom.id E) u_c_E⁻¹ w q₀
        rw [show (ICv.mp (RingHom.id E)) u_c_E⁻¹ = u_c_E⁻¹ from Units.ext (Matrix.ext fun _ _ => rfl), inv_inv] at h
        exact h.symm.trans (hp w hw)
    intro a b hab
    have hmul : conjPoly u_c_E⁻¹ a * conjPoly u_c_E⁻¹ b ∈ vanIdeal G₂' := by
      have : conjPoly u_c_E⁻¹ (a * b) = conjPoly u_c_E⁻¹ a * conjPoly u_c_E⁻¹ b := map_mul (bind₁ _) _ _
      rw [← this]; exact (hconj_van _).mp hab
    exact (hG₂_irr _ _ hmul).imp (hconj_van a).mpr (hconj_van b).mpr
  have hG₂''_red : ∀ N : Subgroup G₂'', N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥ :=
    let u_c_E := um inclL₁ u_c
    red_transport_charp ((MulEquiv.subgroupMap (MulAut.conj u_c_E⁻¹) G₂').trans
      (MulEquiv.subgroupCongr hG₂''_eq.symm)) hG₂_red
  have hred_OE'_ker : ∀ x, red_OE' x = 0 ↔ Valued.v (R := E) x.val < 1 := fun x => hred_OE_ker _
  have hred_OE'_surj : Function.Surjective red_OE' := fun y =>
    let ⟨x, hx⟩ := hred_OE_surj y; ⟨⟨x.val, by rw [← hval_OE]; exact x.2⟩, hx⟩
  have hred_mem := red_comm_mem_torus red_OE' hred_OE'_ker hred_OE'_surj G₂'' R₂' w₂ hM_R.2.2.2.2.2.1 hred_G₂''_R₂'
  obtain ⟨-, D₂, hD₂_data, hM_G₂''⟩ :=
    model_G2_of_red (Valued.v (R := E)) red_OE' hred_OE'_ker hred_OE'_surj
      G₂'' hG₂''_cl hG₂''_irr hG₂''_red w₂ hM_R.2.2.2.1 hall_G₂'' hred_mem
  have hJ₂_OL_iff : ∀ f, f ∈ J₂_OL ↔ ∀ g ∈ G₂'', eval₂ inclL₁ (matPtL g) f = 0 := fun _ => Iff.rfl
  have hJ₂_OL_tf : ∀ f, C π₁ * f ∈ J₂_OL → f ∈ J₂_OL :=
    fun f hf g hg => by
      have h := hf g hg; rw [eval₂_mul, eval₂_C] at h
      exact (mul_eq_zero.mp h).resolve_left (by change π₁.val.val ≠ 0; rwa [hπ₁_eq])
  have hunit_J₂_OL : ∀ q₀ ∈ unitEqs OL₁ m, q₀ ∈ J₂_OL := fun q₀ hq₀ g _ => by
    have hmap : MvPolynomial.map inclL₁ q₀ ∈ unitEqs E m := map_unitEqs inclL₁ m q₀ hq₀
    rw [show eval₂ inclL₁ (matPt g) q₀ = eval (matPt g) (MvPolynomial.map inclL₁ q₀) from
      (eval_map inclL₁ (matPt g) q₀).symm]
    have h := (mem_unitEqs_iff (K := E) (n := m) (matPt g)).mpr
      ⟨g, by funext ⟨bl, i, j⟩; cases bl <;> rfl⟩
    exact h _ hmap
  have ⟨hJ₂_E, hJ₂_base_sub⟩ :=
    conj_van_G2 OE D π hπ_ne hval_D ρ J hJ_iff G₂' G₂'' hG₂_cut hL₁_eq
      j₀ hj₀_val ι_u_1 hι_u_1_val u_base u_c hu_c_eq hG₂''_eq
      J₂_OL hJ₂_OL_iff J₂_base hJ₂_base_eq
  have hfiber'_eq : fiber' = fiber₀ :=
    conj_fiber_eq OE D ρ J hJ_iff G₂' G₂'' hG₂_cut hL₁_eq
      j₀ hj₀_val ι_u_1 hι_u_1_val u_base u_c hu_c_eq hG₂''_eq
      red_base red₁ hred_compat fiber₀ J₂_base hJ₂_base_eq hfiber₀_base b₁ hcoord₁ hli₁
      J₂_OL hJ₂_OL_iff hJ₂_base_sub
  have hg_mem_J₂ : ∀ i, g_OL i ∈ J₂_OL := fun i g hg => by
    refine Submodule.span_induction (p := fun a _ => eval₂ inclL₁ (matPt g) a = 0)
      ?_ (by simp)
      (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
      (fun r a _ ha => by rw [smul_eq_mul, eval₂_mul, ha, mul_zero]) (hg_mem_map i)
    rintro _ ⟨w, hw, rfl⟩
    rw [eval₂_map, show inclL₁.comp ι_u_1 = L_u.subtype.comp (OE.comap L_u.subtype).subtype from RingHom.ext hι_u_1_val]
    exact hJ₂_base_sub w hw g hg
  have hD_span' : ∀ h ∈ fiber', ∃ M : ℕ,
      (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map red₁ (g_OL i)) := fun h hh => by
    obtain ⟨M, hM⟩ := hD_span_k h (hfiber'_eq ▸ hh)
    refine ⟨M, ?_⟩
    rw [hD_red_eq, show (Set.range fun i => MvPolynomial.map red₁ (g_OL i)) = Set.range g_k from by
      ext f; simp [hg_red_eq]]
    exact hM
  have hD_one' : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ≠ 0 := by
    rwa [hD_red_eq]
  have hjac_one' : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red₁ (g_OL i))).det ≠ 0 := by
    have heq_m : (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red₁ (g_OL i))) =
        Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i) :=
      Matrix.ext fun i j => by simp [hg_red_eq]
    rwa [heq_m]
  have hD_eq : D₂ = R₂_pairs :=
    match_root_datum_step ht hd₁_pos hd_sep_1 hval_OE π hπ0_lt red_OE hred_OE_ker
      red_OE' hred_OE'_ker hred_OE'_surj hL₁_eq e₁ π₁ hπ₁_eq hπ₁_irr hdvr₁ heC₁ heX₁
      ι_kd₁_OL₁ hι_val red₁ hred₁_eq w₂ hw_sep hM_R.2.2.2.1
      G₂'' R₂' D₂ R₂_pairs hD₂_data hR₂_data hM_G₂'' hM_R J₂_OL hJ₂_OL_iff hJ₂_E
      hJ₂_OL_tf hunit_J₂_OL fiber' rfl (hvan_R₂'.trans hfiber'_eq.symm)
      hred_G₂''_R₂' cols g_OL D_kd hg_mem_J₂ hD_span' hD_one' hjac_one'
  exact ⟨hD_eq ▸ hM_G₂'', hJ₂_E, hvan_R₂'.trans hfiber'_eq.symm, hg_mem_J₂, hD_span', hD_one', hjac_one'⟩

private lemma exists_mult_d_pair_sep (p t d_base : ℕ) (hp : p.Prime) (ht : 0 < t) (hd_base_pos : 0 < d_base)
    {m r₂ : ℕ} (w₂ : Fin m → Fin r₂ → ℤ) :
    ∃ d_sep : ℕ, 0 < d_sep ∧ d_base ∣ d_sep ∧
      ∀ (ab cd : Fin m × Fin m),
        (∀ r : Fin r₂, (↑((p ^ t) ^ d_sep - 1) : ℤ) ∣ (w₂ ab.1 r - w₂ ab.2 r) - (w₂ cd.1 r - w₂ cd.2 r)) →
        w₂ ab.1 - w₂ ab.2 = w₂ cd.1 - w₂ cd.2 := by
  let B_w : ℕ := Finset.univ.sup fun ab : (Fin m × Fin m) × Fin r₂ => (w₂ ab.1.1 ab.2 - w₂ ab.1.2 ab.2).natAbs
  let d_sep : ℕ := d_base * (2 * B_w + 2)
  refine ⟨d_sep, Nat.mul_pos hd_base_pos (by omega), dvd_mul_right d_base _, fun ab cd hdiv => ?_⟩
  funext r
  have hq2 : 2 ≤ p ^ t := by have := one_lt_pow₀ hp.one_lt ht.ne'; omega
  have hlt_pow : 2 * B_w + 2 < (p ^ t) ^ d_sep := by
    have hd_ge : 2 * B_w + 2 ≤ d_sep := Nat.le_mul_of_pos_left _ hd_base_pos
    calc 2 * B_w + 2 < 2 ^ (2 * B_w + 2) := Nat.lt_two_pow_self
      _ ≤ 2 ^ d_sep := Nat.pow_le_pow_right (by omega) hd_ge
      _ ≤ (p ^ t) ^ d_sep := Nat.pow_le_pow_left hq2 _
  have hb1 : (w₂ ab.1 r - w₂ ab.2 r).natAbs ≤ B_w :=
    Finset.le_sup (f := fun x : (Fin m × Fin m) × Fin r₂ => (w₂ x.1.1 x.2 - w₂ x.1.2 x.2).natAbs) (Finset.mem_univ (ab, r))
  have hb2 : (w₂ cd.1 r - w₂ cd.2 r).natAbs ≤ B_w :=
    Finset.le_sup (f := fun x : (Fin m × Fin m) × Fin r₂ => (w₂ x.1.1 x.2 - w₂ x.1.2 x.2).natAbs) (Finset.mem_univ (cd, r))
  have hdiff_lt : ((w₂ ab.1 r - w₂ ab.2 r) - (w₂ cd.1 r - w₂ cd.2 r)).natAbs < (p ^ t) ^ d_sep - 1 := by
    have htri : ((w₂ ab.1 r - w₂ ab.2 r) - (w₂ cd.1 r - w₂ cd.2 r)).natAbs ≤
        (w₂ ab.1 r - w₂ ab.2 r).natAbs + (w₂ cd.1 r - w₂ cd.2 r).natAbs :=
      Int.natAbs_sub_le _ _
    omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdiv r) (by simpa using hdiff_lt))

private lemma isAlgClosure_of_intermediate {κ kd k : Type} [Field κ] [Field kd] [Field k]
    [Algebra κ kd] [Algebra kd k] [Algebra κ k] [IsScalarTower κ kd k]
    [IsAlgClosed k] [Algebra.IsAlgebraic κ k] :
    IsAlgClosure kd k :=
  ⟨inferInstance, ⟨fun x => IsAlgebraic.tower_top kd (Algebra.IsAlgebraic.isAlgebraic (R := κ) x)⟩⟩

private lemma call_lift_torus_to_all
    {p t₀ m r₂ d_init : ℕ} [Fact p.Prime] (ht₀ : 0 < t₀) (hd_init : 0 < d_init)
    {E L₀ κ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [Field L₀] [Field κ] [Field k] [Algebra κ k] [IsAlgClosed k] [IsAlgClosure κ k]
    {kd₀ : Type} [Field kd₀] [CharP kd₀ p]
    (i_L₀_E : L₀ →+* E) (hi_L₀_E : Function.Injective i_L₀_E)
    (OE : ValuationSubring E) (OL₀ : Subring L₀) (hOL₀_eq : OL₀ = (OE.comap i_L₀_E).toSubring)
    (hkd₀_card : Nat.card kd₀ = p ^ t₀)
    (e_kd₀ : finSubfieldA E p t₀ ≃+* kd₀)
    (k₁_to_O₀ : finSubfieldA E p t₀ →+* OL₀)
    (hk₁_val : ∀ z : finSubfieldA E p t₀, i_L₀_E (k₁_to_O₀ z).1 = z.1)
    (κ_to_kd₀ : κ →+* kd₀) (e_kd₀_k : kd₀ →+* k)
    (hcomm_κ : ∀ z : κ, algebraMap κ k z = e_kd₀_k (κ_to_kd₀ z))
    (e_K0' : constClosure E p t₀ ≃+* k)
    (he_K0_k1 : ∀ z : finSubfieldA E p t₀,
      e_K0' ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = e_kd₀_k (e_kd₀ z))
    (he_K0_symm : ∀ (d' : ℕ) (_hd' : 0 < d') (y : k),
      y ^ (p ^ (t₀ * d')) = y → (e_K0'.symm y).1 ^ (p ^ (t₀ * d')) = (e_K0'.symm y).1)
    (he_K0_fwd : ∀ (d' : ℕ) (_hd' : 0 < d') (x : constClosure E p t₀),
      x.1 ^ (p ^ (t₀ * d')) = x.1 → (e_K0' x) ^ (p ^ (t₀ * d')) = e_K0' x)
    (π₀ : OL₀) (hπ₀_irr : Irreducible π₀)
    (hdigit_O₀ : ∀ x : OL₀, ∃ (c : finSubfieldA E p t₀) (r : OL₀), x = k₁_to_O₀ c + π₀ * r)
    (hOL_data : ∀ d' : ℕ, 0 < d' →
      let q₀ := p ^ t₀
      let L := Subfield.closure (Set.range i_L₀_E ∪ {x : E | x ^ (q₀ ^ d') = x})
      let OL := OE.comap L.subtype
      let j : OL₀ →+* OL := mkHomJ i_L₀_E OE OL₀ hOL₀_eq _ (fun _ h => Or.inl h)
      ∃ (e : PowerSeries (finSubfieldA E p (t₀ * d')) ≃+* OL)
        (ι_b : Type) (_ : Fintype ι_b) (b : ι_b → OL),
        Irreducible (j π₀) ∧ IsDiscreteValuationRing OL ∧ IsAdicComplete (maximalIdeal OL) OL ∧
        (∀ z : finSubfieldA E p (t₀ * d'), (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = j π₀ ∧
        (∀ x : L, ∃ c : ι_b → L₀,
          x.val = ∑ i : ι_b, i_L₀_E (c i) * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, i_L₀_E (c i) ∈ OE)) ∧
        (∀ c : ι_b → L₀, ∑ i : ι_b, i_L₀_E (c i) * (b i).val.val = 0 → ∀ i, c i = 0))
    (H : Type) (embD : H → Bool × Fin m × Fin m → L₀)
    (J₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL₀))
    (hJ₀_iff : ∀ f, f ∈ J₀ ↔ ∀ x : H, eval₂ OL₀.subtype (embD x) f = 0)
    (red₀ : OL₀ →+* k) (hred₀_ker : ∀ x : OL₀, red₀ x = 0 ↔ π₀ ∣ x)
    (hred₀_k1 : ∀ z : finSubfieldA E p t₀, red₀ (k₁_to_O₀ z) = e_kd₀_k (e_kd₀ z))
    (fiber₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber₀.IsPrime]
    (hfiber₀_eq : fiber₀ = Ideal.map (MvPolynomial.map red₀) J₀)
    (hunit_fib₀ : ∀ q₀ ∈ unitEqs k m, q₀ ∈ fiber₀)
    (G₂_0 : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂0_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂_0 ↔ ∀ f ∈ J₀, eval₂ (i_L₀_E.comp OL₀.subtype) (matPtL g) f = 0)
    (hJ₀_E_iff : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ g ∈ G₂_0, eval (matPtL g) f = 0) ↔ ∀ x : H, eval (fun z => i_L₀_E (embD x z)) f = 0)
    (R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR₂'_cut : ∀ g : (Matrix (Fin m) (Fin m) k)ˣ, g ∈ R₂' ↔ ∀ q₀ ∈ fiber₀, eval (matPtL g) q₀ = 0)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hT_in_R₂' : ∀ s : Fin r₂ → kˣ, torUnit w₂ s ∈ R₂') :
    let q₀ := p ^ t₀
    ∃ d : ℕ, 0 < d ∧ d_init ∣ d ∧
    let L := Subfield.closure (Set.range i_L₀_E ∪ {x : E | x ^ (q₀ ^ d) = x})
    let OL := OE.comap L.subtype
    let inclL := L.subtype.comp OL.subtype
    ∃ (u : (Matrix (Fin m) (Fin m) OL)ˣ) (πL : OL) (red : OL →+* k),
      Irreducible πL ∧
      (∀ x : OL, red x = 0 ↔ πL ∣ x) ∧
      (∀ x : OL, red x = 1 ↔ ∃ r : OL, x - 1 = πL * r) ∧
      (∀ x : OL₀, red ⟨⟨i_L₀_E x.1, Subfield.subset_closure (Or.inl ⟨x.1, rfl⟩)⟩, hOL₀_eq ▸ x.2⟩ = red₀ x) ∧
      (∀ i j, red (u.val i j) = (1 : Matrix (Fin m) (Fin m) k) i j) ∧
      (∀ s : Fin r₂ → Eˣ,
        torUnit w₂ s ∈ G₂_0.map (MulAut.conj (um inclL u)).toMonoidHom) := by
  letI : Algebra kd₀ k := e_kd₀_k.toAlgebra
  letI : Algebra κ kd₀ := κ_to_kd₀.toAlgebra
  haveI : IsScalarTower κ kd₀ k := IsScalarTower.of_algebraMap_eq hcomm_κ
  haveI : IsAlgClosure kd₀ k := isAlgClosure_of_intermediate (κ := κ)
  exact lift_torus_to_all ht₀ i_L₀_E hi_L₀_E OE OL₀ hOL₀_eq hkd₀_card
    e_kd₀ k₁_to_O₀ hk₁_val e_K0' he_K0_k1
    he_K0_symm he_K0_fwd π₀ hπ₀_irr hdigit_O₀ hOL_data hd_init H embD J₀ hJ₀_iff
    red₀ hred₀_ker hred₀_k1 fiber₀ hfiber₀_eq hunit_fib₀ G₂_0 hG₂0_cut hJ₀_E_iff
    R₂' hR₂'_cut w₂ hT_in_R₂'

private def mk_κ_to_kd₀ {p t d₀ : ℕ} [Fact p.Prime] {E κ : Type} [Field E] [CharP E p] [Field κ]
    (e_k₁_κ : finSubfieldA E p t ≃+* κ) : κ →+* finSubfieldA E p (t * d₀) where
  toFun z := ⟨(e_k₁_κ.symm z).1, pow_q_dvd_eq_self ⟨d₀, rfl⟩ (e_k₁_κ.symm z).2⟩
  map_one' := Subtype.ext (congrArg (Subtype.val : finSubfieldA E p t → E) (map_one e_k₁_κ.symm))
  map_mul' a b := Subtype.ext (congrArg (Subtype.val : finSubfieldA E p t → E) (map_mul e_k₁_κ.symm a b))
  map_zero' := Subtype.ext (congrArg (Subtype.val : finSubfieldA E p t → E) (map_zero e_k₁_κ.symm))
  map_add' a b := Subtype.ext (congrArg (Subtype.val : finSubfieldA E p t → E) (map_add e_k₁_κ.symm a b))

private lemma charP_finSubfieldA {p m : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP E p] :
    CharP (finSubfieldA E p m) p :=
  ⟨fun k => by
    rw [← map_eq_zero_iff (finSubfieldA E p m).subtype (finSubfieldA E p m).subtype_injective,
      map_natCast, CharP.cast_eq_zero_iff E p]⟩

private lemma constClosure_mul_eq {p t d₀ : ℕ} [Fact p.Prime] (hd₀_pos : 0 < d₀)
    {E : Type} [Field E] [CharP E p] :
    constClosure E p (t * d₀) = constClosure E p t := by
  ext x; constructor
  · rintro ⟨m', hm', hx⟩; exact ⟨d₀ * m', Nat.mul_pos hd₀_pos hm', by rwa [← mul_assoc]⟩
  · rintro ⟨m', hm', hx⟩
    refine ⟨m', hm', ?_⟩
    rw [show t * d₀ * m' = t * m' * d₀ by ring]
    exact pow_q_dvd_eq_self ⟨d₀, rfl⟩ hx

private def eK0_mul {p t d₀ : ℕ} [Fact p.Prime] (hd₀_pos : 0 < d₀)
    {E k : Type} [Field E] [CharP E p] [Field k]
    (e_K0 : constClosure E p t ≃+* k) : constClosure E p (t * d₀) ≃+* k :=
  have h := constClosure_mul_eq (p := p) (t := t) hd₀_pos (E := E)
  { toFun := fun x => e_K0 ⟨x.1, h ▸ x.2⟩
    invFun := fun y => ⟨(e_K0.symm y).1, h.symm ▸ (e_K0.symm y).2⟩
    left_inv := fun x => Subtype.ext (congrArg (Subtype.val : constClosure E p t → E) (e_K0.symm_apply_apply ⟨x.1, h ▸ x.2⟩))
    right_inv := fun y => e_K0.apply_symm_apply y
    map_mul' := fun a b => map_mul e_K0 ⟨a.1, h ▸ a.2⟩ ⟨b.1, h ▸ b.2⟩
    map_add' := fun a b => map_add e_K0 ⟨a.1, h ▸ a.2⟩ ⟨b.1, h ▸ b.2⟩ }

private lemma digit_of_ps_equiv {E kd₀ OL₀ : Type} [Field E] [Field kd₀] [CommRing OL₀]
    (incl : OL₀ →+* E) (hincl : Function.Injective incl)
    (k₁_to_O₀ : kd₀ →+* OL₀) (π₀ : OL₀)
    (e₀ : PowerSeries kd₀ ≃+* OL₀)
    (heC₀ : ∀ z : kd₀, incl (e₀ (PowerSeries.C z)) = incl (k₁_to_O₀ z))
    (heX₀ : e₀ PowerSeries.X = π₀) (x : OL₀) :
    ∃ (c : kd₀) (r : OL₀), x = k₁_to_O₀ c + π₀ * r := by
  let g : PowerSeries kd₀ := e₀.symm x
  refine ⟨g.coeff 0, e₀ (PowerSeries.mk fun n => g.coeff (n + 1)), ?_⟩
  have hg : g = PowerSeries.C (g.coeff 0) + PowerSeries.X * PowerSeries.mk (fun n => g.coeff (n + 1)) := by
    ext n; cases n with
    | zero => simp
    | succ n => simp [PowerSeries.coeff_succ_X_mul]
  calc x = e₀ g := (e₀.apply_symm_apply x).symm
    _ = e₀ (PowerSeries.C (g.coeff 0)) + e₀ PowerSeries.X * e₀ (PowerSeries.mk fun n => g.coeff (n + 1)) := by
        conv_lhs => rw [hg]; rw [map_add, map_mul]
    _ = k₁_to_O₀ (g.coeff 0) + π₀ * e₀ (PowerSeries.mk fun n => g.coeff (n + 1)) := by
        congr 1
        · exact hincl (heC₀ _)
        · rw [heX₀]

private lemma step34_lift_torus
    {p t m r₂ d₀ : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₀_pos : 0 < d₀)
    {E Γ₀ κ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    [Field κ] [Field k] [Algebra κ k] [CharP k p] [IsAlgClosed k] [IsAlgClosure κ k]
    {H : Type} [Monoid H]
    (OE : ValuationSubring E) (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    (D L₀ : Subfield E) (hD_L₀ : D ≤ L₀)
    (π : OE.comap D.subtype) (hπ0_lt : Valued.v (R := E) π.val.val < 1)
    (e_k₁_κ : finSubfieldA E p t ≃+* κ)
    (e_K0 : constClosure E p t ≃+* k)
    (he_K0_k1 : ∀ z : finSubfieldA E p t,
      e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = algebraMap κ k (e_k₁_κ z))
    (he_K0_symm : ∀ (d : ℕ) (_hd : 0 < d) (y : k),
      y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1)
    (he_K0_fwd : ∀ (d : ℕ) (_hd : 0 < d) (x : constClosure E p t),
      x.1 ^ (p ^ (t * d)) = x.1 → (e_K0 x) ^ (p ^ (t * d)) = e_K0 x)
    (red_OE : OE →+* k) (hred_OE_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1)
    (hred_OE_K0 : ∀ (x : constClosure E p t) (hx : x.1 ∈ OE), red_OE ⟨x.1, hx⟩ = e_K0 x)
    (ι_kd₀_OL₀ : finSubfieldA E p (t * d₀) →+* OE.comap L₀.subtype)
    (hι_val : ∀ z : finSubfieldA E p (t * d₀), (ι_kd₀_OL₀ z).val.val = z.1)
    (red₀ : OE.comap L₀.subtype →+* k)
    (hred₀_eq : ∀ x : OE.comap L₀.subtype, red₀ x = red_OE ⟨x.val.val, x.2⟩)
    (e₀ : PowerSeries (finSubfieldA E p (t * d₀)) ≃+* OE.comap L₀.subtype)
    (hπ₀_irr : Irreducible (⟨⟨π.val.val, hD_L₀ π.val.2⟩, π.2⟩ : OE.comap L₀.subtype))
    (hdvr₀ : IsDiscreteValuationRing (OE.comap L₀.subtype))
    (heC₀ : ∀ z : finSubfieldA E p (t * d₀), (e₀ (PowerSeries.C z)).val.val = z.1)
    (heX₀ : e₀ PowerSeries.X = (⟨⟨π.val.val, hD_L₀ π.val.2⟩, π.2⟩ : OE.comap L₀.subtype))
    (hsubext : ∀ d' : ℕ, 0 < d' →
      let q₀ := p ^ (t * d₀)
      let L' := Subfield.closure (Set.range L₀.subtype ∪ {x : E | x ^ (q₀ ^ d') = x})
      let OL' := OE.comap L'.subtype
      let j' : OE.comap L₀.subtype →+* OL' :=
        mkHomJ L₀.subtype OE (OE.comap L₀.subtype).toSubring rfl _ (fun _ h => Or.inl h)
      let π₀ : OE.comap L₀.subtype := ⟨⟨π.val.val, hD_L₀ π.val.2⟩, π.2⟩
      ∃ (e' : PowerSeries (finSubfieldA E p ((t * d₀) * d')) ≃+* OL')
        (ι_b : Type) (_ : Fintype ι_b) (b : ι_b → OL'),
        Irreducible (j' π₀) ∧ IsDiscreteValuationRing OL' ∧ IsAdicComplete (maximalIdeal OL') OL' ∧
        (∀ z : finSubfieldA E p ((t * d₀) * d'), (e' (PowerSeries.C z)).val.val = z.1) ∧
        e' PowerSeries.X = j' π₀ ∧
        (∀ x : L', ∃ c : ι_b → L₀,
          x.val = ∑ i : ι_b, L₀.subtype (c i) * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, L₀.subtype (c i) ∈ OE)) ∧
        (∀ c : ι_b → L₀, ∑ i : ι_b, L₀.subtype (c i) * (b i).val.val = 0 → ∀ i, c i = 0))
    (b₂_OL₀ : (Matrix (Fin m) (Fin m) (OE.comap L₀.subtype))ˣ)
    (b₂_k : (Matrix (Fin m) (Fin m) k)ˣ)
    (hb₂_red : um red₀ b₂_OL₀ = b₂_k)
    (ρ₀ : H →* (Matrix (Fin m) (Fin m) L₀)ˣ)
    (J₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L₀.subtype)))
    (hJ₀_iff : ∀ f, f ∈ J₀ ↔ ∀ x : H, eval₂ (OE.comap L₀.subtype).subtype (matPt (ρ₀ x)) f = 0)
    (fiber₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber₀.IsPrime]
    (hfiber₀_eq : fiber₀ = Ideal.map (MvPolynomial.map red₀) J₀)
    (hunit_fib₀ : ∀ q₀ ∈ unitEqs k m, q₀ ∈ fiber₀)
    (G₂' G₂_0 : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_0_eq : G₂_0 = G₂'.map (MulAut.conj (um (L₀.subtype.comp (OE.comap L₀.subtype).subtype) b₂_OL₀)⁻¹).toMonoidHom)
    (hG₂0_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂_0 ↔ ∀ f ∈ J₀, eval₂ ((L₀.subtype.comp (OE.comap L₀.subtype).subtype)) (matPtL g) f = 0)
    (hJ₀_E_iff : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ g ∈ G₂_0, eval (matPtL g) f = 0) ↔ ∀ x : H, eval (fun z => L₀.subtype (matPt (ρ₀ x) z)) f = 0)
    (R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR₂'_cut : ∀ g : (Matrix (Fin m) (Fin m) k)ˣ, g ∈ R₂' ↔ ∀ q₀ ∈ fiber₀, eval (matPtL g) q₀ = 0)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hT_in_R₂' : ∀ s : Fin r₂ → kˣ, torUnit w₂ s ∈ R₂') :
    ∃ (d_u : ℕ) (_ : 0 < d_u),
      let L_u := Subfield.closure (Set.range L₀.subtype ∪ {x : E | x ^ ((p ^ (t * d₀)) ^ d_u) = x})
      let OL_u := OE.comap L_u.subtype
      let incl_u := L_u.subtype.comp OL_u.subtype
      let hL₀_Lu : L₀ ≤ L_u := fun x hx => Subfield.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩)
      let ι_0_u : OE.comap L₀.subtype →+* OL_u := ((Subfield.inclusion hL₀_Lu).comp (OE.comap L₀.subtype).subtype).codRestrict OL_u (fun x => x.2)
      let red_base : OL_u →+* k := red_OE.comp { toFun := fun x => ⟨x.val.val, x.2⟩
                                                 map_one' := Subtype.ext rfl
                                                 map_mul' := fun _ _ => Subtype.ext rfl
                                                 map_zero' := Subtype.ext rfl
                                                 map_add' := fun _ _ => Subtype.ext rfl }
      ∃ (u_base : (Matrix (Fin m) (Fin m) OL_u)ˣ),
        let G₂'' := G₂'.map (MulAut.conj (um incl_u u_base)⁻¹).toMonoidHom
        um red_base u_base = b₂_k ∧
        (∀ s : Fin r₂ → Eˣ, torUnit w₂ s ∈ G₂'') ∧
        (∀ x : OE.comap L₀.subtype, red_base (ι_0_u x) = red₀ x) ∧
        (∀ i j, (u_base.val i j).val.val ∈ OE) := by
  classical
  have hp : p.Prime := Fact.out
  let OL₀ := OE.comap L₀.subtype
  let inclL₀ := L₀.subtype.comp OL₀.subtype
  let π₀ : OL₀ := ⟨⟨π.val.val, hD_L₀ π.val.2⟩, π.2⟩
  have hkd₀_card : Nat.card (finSubfieldA E p (t * d₀)) = p ^ (t * d₀) :=
    card_finSubfieldA E p (t * d₀) (Nat.mul_pos ht hd₀_pos)
  let e_kd₀_k : finSubfieldA E p (t * d₀) →+* k := red₀.comp ι_kd₀_OL₀
  let κ_to_kd₀ : κ →+* finSubfieldA E p (t * d₀) := mk_κ_to_kd₀ e_k₁_κ
  have hred₀_kd : ∀ z : finSubfieldA E p (t * d₀),
      e_kd₀_k z = e_K0 ⟨z.1, ⟨d₀, hd₀_pos, z.2⟩⟩ := fun z =>
    (hred₀_eq (ι_kd₀_OL₀ z)).trans (by
      have hv : (⟨(ι_kd₀_OL₀ z).val.val, (ι_kd₀_OL₀ z).2⟩ : OE) =
          ⟨z.1, by rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht hd₀_pos) z.2⟩ := Subtype.ext (hι_val z)
      rw [hv]; exact hred_OE_K0 ⟨z.1, ⟨d₀, hd₀_pos, z.2⟩⟩ _)
  have hcomm_κ : ∀ z : κ, algebraMap κ k z = e_kd₀_k (κ_to_kd₀ z) := fun z => by
    rw [hred₀_kd (κ_to_kd₀ z),
      show (⟨(κ_to_kd₀ z).1, ⟨d₀, hd₀_pos, (κ_to_kd₀ z).2⟩⟩ : constClosure E p t) =
        ⟨(e_k₁_κ.symm z).1, ⟨1, one_pos, by rw [mul_one]; exact (e_k₁_κ.symm z).2⟩⟩ from Subtype.ext rfl,
      he_K0_k1, e_k₁_κ.apply_symm_apply]
  have hconst_eq : constClosure E p (t * d₀) = constClosure E p t := constClosure_mul_eq hd₀_pos
  let e_K0' : constClosure E p (t * d₀) ≃+* k := eK0_mul hd₀_pos e_K0
  have hdigit_O₀ : ∀ x : OL₀, ∃ (c : finSubfieldA E p (t * d₀)) (r : OL₀), x = ι_kd₀_OL₀ c + π₀ * r :=
    digit_of_ps_equiv inclL₀ (L₀.subtype_injective.comp OL₀.subtype_injective) ι_kd₀_OL₀ π₀ e₀
      (fun z => (heC₀ z).trans (hι_val z).symm) heX₀
  haveI : IsDiscreteValuationRing OL₀ := hdvr₀
  have hred₀_ker : ∀ x : OL₀, red₀ x = 0 ↔ π₀ ∣ x := fun x => by
    rw [hred₀_eq x]
    exact (dvr_red_ker_and_surj hval_OE (finSubfieldA E p (t * d₀)).subtype inclL₀ (fun y => y.2)
      red_OE hred_OE_ker e₀ π₀ hπ₀_irr heC₀ heX₀ hπ0_lt).1 x
  obtain ⟨d_u, hd_u_pos, -, u_raw, πL_u, red_u, hπu_irr, hredu_ker, -, hredu_j0, hu_raw_red, hall_G₂''⟩ :=
    @call_lift_torus_to_all p (t * d₀) m r₂ 1 _ (Nat.mul_pos ht hd₀_pos) one_pos
      E L₀ κ k _ _ _ _ _ _ _ _ _ (finSubfieldA E p (t * d₀)) _ charP_finSubfieldA
      L₀.subtype L₀.subtype_injective OE OL₀.toSubring rfl
      hkd₀_card (RingEquiv.refl (finSubfieldA E p (t * d₀))) ι_kd₀_OL₀ hι_val κ_to_kd₀ e_kd₀_k hcomm_κ e_K0'
      (fun z => (hred₀_kd z).symm)
      (fun d' hd' y hy => by
        have h := he_K0_symm (d₀ * d') (Nat.mul_pos hd₀_pos hd') y (by rwa [← mul_assoc])
        rwa [mul_assoc])
      (fun d' hd' x hx => by
        have h := he_K0_fwd (d₀ * d') (Nat.mul_pos hd₀_pos hd') ⟨x.1, hconst_eq ▸ x.2⟩ (by rwa [← mul_assoc])
        rwa [mul_assoc])
      π₀ hπ₀_irr hdigit_O₀ hsubext
      H (fun x => matPt (ρ₀ x)) J₀ hJ₀_iff
      red₀ hred₀_ker (fun _ => rfl) fiber₀ ‹fiber₀.IsPrime› hfiber₀_eq hunit_fib₀
      G₂_0 hG₂0_cut hJ₀_E_iff R₂' hR₂'_cut w₂ hT_in_R₂'
  let L_u := Subfield.closure (Set.range L₀.subtype ∪ {x : E | x ^ ((p ^ (t * d₀)) ^ d_u) = x})
  let OL_u := OE.comap L_u.subtype
  let incl_u := L_u.subtype.comp OL_u.subtype
  let hL₀_Lu : L₀ ≤ L_u := fun x hx => Subfield.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩)
  let ι_0_u : OL₀ →+* OL_u := ((Subfield.inclusion hL₀_Lu).comp OL₀.subtype).codRestrict OL_u (fun x => x.2)
  let red_base : OL_u →+* k := red_OE.comp { toFun := fun x => ⟨x.val.val, x.2⟩
                                             map_one' := Subtype.ext rfl
                                             map_mul' := fun _ _ => Subtype.ext rfl
                                             map_zero' := Subtype.ext rfl
                                             map_add' := fun _ _ => Subtype.ext rfl }
  let u_base : (Matrix (Fin m) (Fin m) OL_u)ˣ := um ι_0_u b₂_OL₀ * u_raw⁻¹
  let b₂_E : (Matrix (Fin m) (Fin m) E)ˣ := um inclL₀ b₂_OL₀
  let u_raw_E : (Matrix (Fin m) (Fin m) E)ˣ := um incl_u u_raw
  have hube : um incl_u u_base = b₂_E * u_raw_E⁻¹ := by
    dsimp only [u_base]; rw [um_mul, um_inv]; rfl
  have hG₂_conj_eq : G₂_0.map (MulAut.conj u_raw_E).toMonoidHom =
      G₂'.map (MulAut.conj (um incl_u u_base)⁻¹).toMonoidHom := by
    ext g; rw [hG₂_0_eq]; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      change (um incl_u u_base)⁻¹ * y * um incl_u u_base =
        u_raw_E * (b₂_E⁻¹ * y * b₂_E) * u_raw_E⁻¹
      rw [hube]; group
    · rintro ⟨y, hy, rfl⟩
      refine ⟨b₂_E⁻¹ * y * b₂_E, ⟨y, hy, rfl⟩, ?_⟩
      change u_raw_E * (b₂_E⁻¹ * y * b₂_E) * u_raw_E⁻¹ =
        (um incl_u u_base)⁻¹ * y * um incl_u u_base
      rw [hube]; group
  obtain ⟨e_u, _, _, _, hπu_j_irr, hdvr_u, _, heC_u, heX_u, _, _⟩ := hsubext d_u hd_u_pos
  haveI : IsDiscreteValuationRing OL_u := hdvr_u
  have hker_u_OE : ∀ z : OL_u, red_OE ⟨z.val.val, z.2⟩ = 0 ↔ πL_u ∣ z := fun z => by
    have h1 := (dvr_red_ker_and_surj hval_OE (finSubfieldA E p ((t * d₀) * d_u)).subtype incl_u (fun x => x.2)
      red_OE hred_OE_ker e_u (ι_0_u π₀) hπu_j_irr heC_u heX_u hπ0_lt).1 z
    have h0 : red_u (ι_0_u π₀) = 0 := (hredu_j0 π₀).trans ((hred₀_ker π₀).mpr dvd_rfl)
    have hdvd : πL_u ∣ ι_0_u π₀ := (hredu_ker _).mp h0
    have hassoc : Associated πL_u (ι_0_u π₀) := by
      obtain ⟨r, hr⟩ := hdvd
      have hnr : IsUnit r := (hπu_j_irr.isUnit_or_isUnit hr).resolve_left hπu_irr.not_isUnit
      exact ⟨hnr.unit, by rw [hr]; rfl⟩
    exact h1.trans hassoc.dvd_iff_dvd_left.symm
  have hred_OE_uraw : ∀ i j, red_OE ⟨(u_raw.val i j).val.val, (u_raw.val i j).2⟩ = (1 : Matrix (Fin m) (Fin m) k) i j := by
    intro i j
    have h0 := hu_raw_red i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq] at h0 ⊢
      have hdvd : πL_u ∣ u_raw.val i i - 1 := (hredu_ker _).mp (by rw [map_sub, h0, map_one, sub_self])
      have hsub := (hker_u_OE (u_raw.val i i - 1)).mpr hdvd
      exact sub_eq_zero.mp (by
        rwa [show (⟨(u_raw.val i i - 1).val.val, (u_raw.val i i - 1).2⟩ : OE) =
          ⟨(u_raw.val i i).val.val, (u_raw.val i i).2⟩ - 1 from Subtype.ext rfl, map_sub, map_one] at hsub)
    · simp only [Matrix.one_apply_ne hij] at h0 ⊢
      exact (hker_u_OE (u_raw.val i j)).mpr ((hredu_ker _).mp h0)
  have hu_base_red : um red_base u_base = b₂_k := by
    apply Units.ext; apply Matrix.ext; intro i j
    have hur : um red_base u_raw = 1 :=
      Units.ext (Matrix.ext fun a b => hred_OE_uraw a b)
    have hm : um red_base u_base =
        um red_base (um ι_0_u b₂_OL₀) *
          (um red_base u_raw)⁻¹ := by
      dsimp only [u_base]; rw [um_mul, um_inv]
    rw [hm, hur, inv_one, mul_one]
    have heq_b : um red_base (um ι_0_u b₂_OL₀) =
        um red₀ b₂_OL₀ :=
      Units.ext (Matrix.ext fun a b => (hred₀_eq (b₂_OL₀.val a b)).symm)
    rw [heq_b, hb₂_red]
  refine ⟨d_u, hd_u_pos, u_base, hu_base_red,
    fun s => hG₂_conj_eq ▸ hall_G₂'' s,
    fun x => (hred₀_eq x).symm,
    fun i j => (u_base.val i j).2⟩

private lemma step6_finish_d1
    {p t m r₂ d_base d_sep d₁ c : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₁_pos : 0 < d₁)
    (hd_base_sep : d_base ∣ d_sep) (hd_sep_1 : d_sep ∣ d₁)
    {E Γ₀ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    [Field k] [CharP k p] [IsAlgClosed k]
    {H : Type} [Monoid H]
    (OE : ValuationSubring E) (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    (D L_u L₁ : Subfield E)
    (hD_Lu : D ≤ L_u) (hLu_L1 : L_u ≤ L₁)
    (hL₁_eq : L₁ = Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₁) = x}))
    (π : OE.comap D.subtype) (hπ_ne : π.val.val ≠ 0) (hπ0_lt : Valued.v (R := E) π.val.val < 1)
    (hval_D : ∀ x : D, x ≠ 0 → ∃ n : ℕ, π.val ^ n * x ∈ OE.comap D.subtype)
    (e_K0 : constClosure E p t ≃+* k)
    (he_K0_symm : ∀ (d : ℕ) (_hd : 0 < d) (y : k),
      y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1)
    (red_OE : OE →+* k) (hred_OE_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (redO : OE.comap D.subtype →+* k)
    (hred_OE_O : ∀ x : OE.comap D.subtype, red_OE ⟨x.val.val, x.2⟩ = redO x)
    (hred_OE_K0 : ∀ (x : constClosure E p t) (hx : x.1 ∈ OE), red_OE ⟨x.1, hx⟩ = e_K0 x)
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ (OE.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber.IsPrime]
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map redO) J)
    (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR_eq : ∀ y, y ∈ R ↔ ∀ f ∈ fiber, eval (matPt y) f = 0)
    (G₂' G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q₀ ∈ J, eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q₀ = 0)
    (hG₂_cl : ∀ y : (Matrix (Fin m) (Fin m) E)ˣ, (∀ f ∈ vanIdeal G₂', eval (matPt y) f = 0) → y ∈ G₂')
    (hG₂_irr : ∀ a b, a * b ∈ vanIdeal G₂' → a ∈ vanIdeal G₂' ∨ b ∈ vanIdeal G₂')
    (hG₂_red : ∀ N : Subgroup G₂', N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥)
    (w₂ : Fin m → Fin r₂ → ℤ) (R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hR₂_data : RootS.Data R₂_pairs)
    (b₂_k : (Matrix (Fin m) (Fin m) k)ˣ)
    (R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR₂'_eq : R₂' = R.map (MulAut.conj b₂_k⁻¹).toMonoidHom)
    (hM_R : PinBundle.Model R₂' w₂ R₂_pairs)
    (fiber₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber₀.IsPrime]
    (hvan_R₂' : vanIdeal R₂' = fiber₀)
    (j_u : OE.comap D.subtype →+* OE.comap L_u.subtype)
    (hj_u_val : ∀ x : OE.comap D.subtype, (j_u x).val.val = x.val.val)
    (u_base : (Matrix (Fin m) (Fin m) (OE.comap L_u.subtype))ˣ)
    (hu_base_conj : G₂'' = G₂'.map (MulAut.conj (um (L_u.subtype.comp (OE.comap L_u.subtype).subtype) u_base)⁻¹).toMonoidHom)
    (hall_G₂'' : ∀ s : Fin r₂ → Eˣ, torUnit w₂ s ∈ G₂'')
    (red_base : OE.comap L_u.subtype →+* k)
    (hred_base_eq : ∀ x : OE.comap L_u.subtype, red_base x = red_OE ⟨x.val.val, x.2⟩)
    (hu_base_red : um red_base u_base = b₂_k)
    (J₂_base : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap L_u.subtype)))
    (hJ₂_base_eq : J₂_base = (Ideal.map (MvPolynomial.map j_u) J).map (conjPolyEquiv u_base).toRingHom)
    (hfiber₀_base : fiber₀ = Ideal.map (MvPolynomial.map red_base) J₂_base)
    (hw_sep : ∀ (ab cd : Fin m × Fin m),
      (∀ r : Fin r₂, (↑((p ^ t) ^ d_sep - 1) : ℤ) ∣ (w₂ ab.1 r - w₂ ab.2 r) - (w₂ cd.1 r - w₂ cd.2 r)) →
      w₂ ab.1 - w₂ ab.2 = w₂ cd.1 - w₂ cd.2)
    (hOL₁_data :
      let j₁ : OE.comap D.subtype →+* OE.comap L₁.subtype :=
        ((Subfield.inclusion (le_trans hD_Lu hLu_L1)).comp (OE.comap D.subtype).subtype).codRestrict (OE.comap L₁.subtype) (fun x => x.2)
      let π₁ : OE.comap L₁.subtype := ⟨⟨π.val.val, (le_trans hD_Lu hLu_L1) π.val.2⟩, π.2⟩
      ∃ (e₁ : PowerSeries (finSubfieldA E p (t * d₁)) ≃+* OE.comap L₁.subtype)
        (ι_b₁ : Type) (_ : Fintype ι_b₁) (b₁ : ι_b₁ → OE.comap L₁.subtype),
        Irreducible π₁ ∧ IsDiscreteValuationRing (OE.comap L₁.subtype) ∧
        (∀ z : finSubfieldA E p (t * d₁), (e₁ (PowerSeries.C z)).val.val = z.1) ∧
        e₁ PowerSeries.X = π₁ ∧
        (∀ x : L₁, ∃ c : ι_b₁ → D,
          x.val = ∑ i : ι_b₁, D.subtype (c i) * (b₁ i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b₁, D.subtype (c i) ∈ OE)) ∧
        (∀ c : ι_b₁ → D, ∑ i : ι_b₁, D.subtype (c i) * (b₁ i).val.val = 0 → ∀ i, c i = 0))
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k)
    (D_k : MvPolynomial (Bool × Fin m × Fin m) k)
    (g_rep : Fin c → List (MvPolynomial (Bool × Fin m × Fin m) k × MvPolynomial (Bool × Fin m × Fin m) (OE.comap L_u.subtype)))
    (hg_rep_mem : ∀ i, ∀ pr ∈ g_rep i, pr.2 ∈ J₂_base)
    (hg_rep_eq : ∀ i, g_k i = ((g_rep i).map fun pr => pr.1 * MvPolynomial.map red_base pr.2).sum)
    (hD_span_k : ∀ h ∈ fiber₀, ∃ M : ℕ, D_k ^ M * h ∈ Ideal.span (Set.range g_k))
    (hD_one_k : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) D_k ≠ 0)
    (hjac_one_k : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0)
    (hD_pow : ∀ μ, (D_k.coeff μ) ^ (p ^ (t * d₁)) = D_k.coeff μ)
    (hg_pow : ∀ i, ∀ pr ∈ g_rep i, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d₁)) = pr.1.coeff μ) :
    let OL₁ := OE.comap L₁.subtype
    let inclL₁ := L₁.subtype.comp OL₁.subtype
    let ι_u_1 : OE.comap L_u.subtype →+* OL₁ :=
      ((Subfield.inclusion hLu_L1).comp (OE.comap L_u.subtype).subtype).codRestrict OL₁ (fun x => x.2)
    let u_c : (Matrix (Fin m) (Fin m) OL₁)ˣ := um ι_u_1 u_base
    let red₁ : OL₁ →+* k := red_OE.comp { toFun := fun x => ⟨x.val.val, x.2⟩
                                          map_one' := Subtype.ext rfl
                                          map_mul' := fun _ _ => Subtype.ext rfl
                                          map_zero' := Subtype.ext rfl
                                          map_add' := fun _ _ => Subtype.ext rfl }
    let ι_kd₁_OL₁ : finSubfieldA E p (t * d₁) →+* OL₁ :=
      { toFun := fun z => ⟨⟨z.1, by rw [hL₁_eq]; exact Subfield.subset_closure (Or.inr (by
          change z.1 ^ ((p ^ t) ^ d₁) = z.1; rw [show (p ^ t) ^ d₁ = p ^ (t * d₁) by rw [pow_mul]]; exact z.2))⟩,
          by show z.1 ∈ OE; rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht hd₁_pos) z.2⟩
        map_one' := Subtype.ext (Subtype.ext rfl)
        map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
        map_zero' := Subtype.ext (Subtype.ext rfl)
        map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
    let J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL₁) :=
      { carrier := {f | ∀ g ∈ G₂'', eval₂ inclL₁ (matPt g) f = 0}, add_mem' := fun ha hb g hg => by rw [eval₂_add, ha g hg, hb g hg, add_zero]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun r {a} ha g hg => by rw [smul_eq_mul, eval₂_mul, ha g hg, mul_zero] }
    let fiber' : Ideal (MvPolynomial (Bool × Fin m × Fin m) k) :=
      Ideal.map (MvPolynomial.map red₁) J₂_OL
    ∃ (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL₁)
      (D_kd : MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₁))),
      G₂'' = G₂'.map (MulAut.conj (um inclL₁ u_c)⁻¹).toMonoidHom ∧
      um red₁ u_c = b₂_k ∧
      PinBundle.Model G₂'' w₂ R₂_pairs ∧
      vanIdeal G₂'' = Ideal.map (MvPolynomial.map inclL₁) J₂_OL ∧
      vanIdeal R₂' = fiber' ∧
      (∀ i, g_OL i ∈ J₂_OL) ∧
      (∀ h ∈ fiber', ∃ M : ℕ,
        (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ^ M * h ∈
          Ideal.span (Set.range fun i => MvPolynomial.map red₁ (g_OL i))) ∧
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ≠ 0 ∧
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red₁ (g_OL i))).det ≠ 0 := by
  intro OL₁ inclL₁ ι_u_1 u_c red₁ ι_kd₁_OL₁ J₂_OL fiber'
  have hred₁_kd : ∀ z : finSubfieldA E p (t * d₁), red₁ (ι_kd₁_OL₁ z) = e_K0 ⟨z.1, ⟨d₁, hd₁_pos, z.2⟩⟩ :=
    fun z => hred_OE_K0 ⟨z.1, ⟨d₁, hd₁_pos, z.2⟩⟩ (by rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht hd₁_pos) z.2)
  have hred₁_u : ∀ x : OE.comap L_u.subtype, red₁ (ι_u_1 x) = red_base x :=
    fun x => (hred_base_eq x).symm
  obtain ⟨g_OL, D_kd, hg_mem_map, hg_red_eq, hD_red_eq⟩ :=
    lift_slice_to_OL hd₁_pos e_K0 he_K0_symm ι_kd₁_OL₁ ι_u_1 red_base red₁
      hred₁_kd hred₁_u J₂_base g_k D_k g_rep hg_rep_mem hg_rep_eq hD_pow hg_pow
  obtain ⟨e₁, ι_b₁, hfin₁, b₁, hπ₁_irr, hdvr₁, heC₁, heX₁, hcoord₁, hli₁⟩ := hOL₁_data
  let π₁ : OL₁ := ⟨⟨π.val.val, (le_trans hD_Lu hLu_L1) π.val.2⟩, π.2⟩
  have hG₂''_eq : G₂'' = G₂'.map (MulAut.conj (um inclL₁ u_c)⁻¹).toMonoidHom :=
    hu_base_conj
  have hu_c_red : um red₁ u_c = b₂_k := by
    apply Units.ext; apply Matrix.ext; intro i j
    exact (hred₁_u (u_base.val i j)).trans (congrArg (fun M : (Matrix (Fin m) (Fin m) k)ˣ => M.val i j) hu_base_red)
  have ⟨hM_G₂'', hJ₂_E, hvan_R₂'_eq, hg_mem_J₂, hD_span', hD_one', hjac_one'⟩ :=
    finish_model_and_datum ht hd₁_pos hd_sep_1 OE hval_OE D π hπ_ne hπ0_lt hval_D
      red_OE hred_OE_ker hred_OE_surj redO hred_OE_O ρ J hJ_iff fiber hfiber_eq R hR_eq
      G₂' G₂'' hG₂_cut hG₂_cl hG₂_irr hG₂_red w₂ R₂_pairs hR₂_data b₂_k R₂' hR₂'_eq hM_R
      fiber₀ hvan_R₂' hL₁_eq j_u hj_u_val ι_u_1 (fun _ => rfl)
      u_base u_c rfl hG₂''_eq hall_G₂''
      red_base red₁ (fun _ => rfl) hred₁_u hu_c_red J₂_base hJ₂_base_eq hfiber₀_base
      hw_sep b₁ hcoord₁ hli₁ e₁ π₁ rfl hπ₁_irr hdvr₁ heC₁ heX₁ ι_kd₁_OL₁ (fun _ => rfl)
      cols g_k D_k hD_span_k hD_one_k hjac_one_k g_OL D_kd hg_mem_map hg_red_eq hD_red_eq
  exact ⟨g_OL, D_kd, hG₂''_eq, hu_c_red, hM_G₂'', hJ₂_E, hvan_R₂'_eq,
    hg_mem_J₂, hD_span', hD_one', hjac_one'⟩

private lemma step5_choose_and_finish
    {p t m r₂ d₀ d_u : ℕ} [Fact p.Prime] (ht : 0 < t) (hd₀_pos : 0 < d₀) (hd_u_pos : 0 < d_u)
    {E Γ₀ κ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    [Field κ] [CharP κ p] [Field k] [Algebra κ k] [CharP k p] [IsAlgClosed k] [IsAlgClosure κ k]
    {H : Type} [Monoid H]
    (hκ_card : Nat.card κ = p ^ t)
    (OE : ValuationSubring E) (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    (D L₀ L_u : Subfield E) (hD_L₀ : D ≤ L₀) (hL₀_Lu : L₀ ≤ L_u)
    (hL₀_eq : L₀ = Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ ((p ^ t) ^ d₀) = x}))
    (hLu_eq : L_u = Subfield.closure (Set.range L₀.subtype ∪ {x : E | x ^ ((p ^ (t * d₀)) ^ d_u) = x}))
    (π : OE.comap D.subtype) (hπ_ne : π.val.val ≠ 0) (hπ0_lt : Valued.v (R := E) π.val.val < 1)
    (hval_D : ∀ x : D, x ≠ 0 → ∃ n : ℕ, π.val ^ n * x ∈ OE.comap D.subtype)
    (e_K0 : constClosure E p t ≃+* k)
    (he_K0_symm : ∀ (d : ℕ) (_hd : 0 < d) (y : k),
      y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1)
    (red_OE : OE →+* k) (hred_OE_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (redO : OE.comap D.subtype →+* k)
    (hred_OE_O : ∀ x : OE.comap D.subtype, red_OE ⟨x.val.val, x.2⟩ = redO x)
    (hred_OE_K0 : ∀ (x : constClosure E p t) (hx : x.1 ∈ OE), red_OE ⟨x.1, hx⟩ = e_K0 x)
    (hOL_ext : ∀ (d : ℕ), 0 < d →
      let q := p ^ t
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let j : (OE.comap D.subtype) →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
        Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp (OE.comap D.subtype).subtype
          |>.codRestrict OL (fun x => x.2)
      ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
        (b : ι_b → OL),
        (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
        πL = j π ∧
        Irreducible πL ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (maximalIdeal OL) OL ∧
        Nat.card (ResidueField OL) = q ^ d ∧
        (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = πL ∧
        (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
          ∃ y : OE.comap D.subtype, j y = x) ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0))
    (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ (OE.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber.IsPrime]
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map redO) J)
    (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR_eq : ∀ y, y ∈ R ↔ ∀ f ∈ fiber, eval (matPt y) f = 0)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q₀ ∈ J, eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q₀ = 0)
    (hG₂_cl : ∀ y : (Matrix (Fin m) (Fin m) E)ˣ, (∀ f ∈ vanIdeal G₂', eval (matPt y) f = 0) → y ∈ G₂')
    (hG₂_irr : ∀ a b, a * b ∈ vanIdeal G₂' → a ∈ vanIdeal G₂' ∨ b ∈ vanIdeal G₂')
    (hG₂_red : ∀ N : Subgroup G₂', N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥)
    (w₂ : Fin m → Fin r₂ → ℤ) (R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hR₂_data : RootS.Data R₂_pairs)
    (b₂_k : (Matrix (Fin m) (Fin m) k)ˣ)
    (R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR₂'_eq : R₂' = R.map (MulAut.conj b₂_k⁻¹).toMonoidHom)
    (hM_R : PinBundle.Model R₂' w₂ R₂_pairs)
    (fiber₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber₀.IsPrime]
    (hfiber₀_def : fiber₀ = fiber.map (conjPolyEquiv b₂_k).toRingHom)
    (hR₂'_cut : ∀ g : (Matrix (Fin m) (Fin m) k)ˣ, g ∈ R₂' ↔ ∀ q₀ ∈ fiber₀, eval (matPt g) q₀ = 0)
    (hunit_fib₀ : ∀ q₀ ∈ unitEqs k m, q₀ ∈ fiber₀)
    (j_u : OE.comap D.subtype →+* OE.comap L_u.subtype)
    (hj_u_val : ∀ x : OE.comap D.subtype, (j_u x).val.val = x.val.val)
    (u_base : (Matrix (Fin m) (Fin m) (OE.comap L_u.subtype))ˣ)
    (hu_base_red : um (redSub OE red_OE L_u) u_base = b₂_k)
    (hall_G₂'' : ∀ s : Fin r₂ → Eˣ, torUnit w₂ s ∈
      G₂'.map (MulAut.conj (um (L_u.subtype.comp (OE.comap L_u.subtype).subtype) u_base)⁻¹).toMonoidHom) :
    let q := p ^ t
    ∃ (d₁ : ℕ) (_ : 0 < d₁)
      (u_c : (Matrix (Fin m) (Fin m) (OE.comap (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x})).subtype))ˣ)
      (G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
      (c : ℕ) (cols : Fin c ↪ Bool × Fin m × Fin m)
      (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) (OE.comap (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x})).subtype))
      (D_kd : MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₁))),
      let L₁ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x})
      let OL₁ := OE.comap L₁.subtype
      let inclL₁ := L₁.subtype.comp OL₁.subtype
      let ι_kd₁_OL₁ : finSubfieldA E p (t * d₁) →+* OL₁ :=
        { toFun := fun z => ⟨⟨z.1, Subfield.subset_closure (Or.inr (by
            change z.1 ^ (q ^ d₁) = z.1; rw [show q ^ d₁ = p ^ (t * d₁) by rw [pow_mul]]; exact z.2))⟩,
            by show z.1 ∈ OE; rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht ‹_›) z.2⟩
          map_one' := Subtype.ext (Subtype.ext rfl)
          map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
          map_zero' := Subtype.ext (Subtype.ext rfl)
          map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
      let red₁ : OL₁ →+* k := red_OE.comp { toFun := fun x => ⟨x.val.val, x.2⟩
                                            map_one' := Subtype.ext rfl
                                            map_mul' := fun _ _ => Subtype.ext rfl
                                            map_zero' := Subtype.ext rfl
                                            map_add' := fun _ _ => Subtype.ext rfl }
      let J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL₁) :=
        { carrier := {f | ∀ g ∈ G₂'', eval₂ inclL₁ (matPt g) f = 0}, add_mem' := fun ha hb g hg => by rw [eval₂_add, ha g hg, hb g hg, add_zero]
          zero_mem' := fun _ _ => by simp
          smul_mem' := fun r {a} ha g hg => by rw [smul_eq_mul, eval₂_mul, ha g hg, mul_zero] }
      let fiber' : Ideal (MvPolynomial (Bool × Fin m × Fin m) k) :=
        Ideal.map (MvPolynomial.map red₁) J₂_OL
      G₂'' = G₂'.map (MulAut.conj (um inclL₁ u_c)⁻¹).toMonoidHom ∧
      um red₁ u_c = b₂_k ∧
      PinBundle.Model G₂'' w₂ R₂_pairs ∧
      vanIdeal G₂'' = Ideal.map (MvPolynomial.map inclL₁) J₂_OL ∧
      vanIdeal R₂' = fiber' ∧
      (∀ i, g_OL i ∈ J₂_OL) ∧
      (∀ h ∈ fiber', ∃ M : ℕ,
        (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ^ M * h ∈
          Ideal.span (Set.range fun i => MvPolynomial.map red₁ (g_OL i))) ∧
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ≠ 0 ∧
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red₁ (g_OL i))).det ≠ 0 := by
  classical
  intro q
  have hp : p.Prime := Fact.out
  let OL_u := OE.comap L_u.subtype
  let incl_u := L_u.subtype.comp OL_u.subtype
  let d_base : ℕ := d₀ * d_u
  have hd_base_pos : 0 < d_base := Nat.mul_pos hd₀_pos hd_u_pos
  let G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ :=
    G₂'.map (MulAut.conj (um incl_u u_base)⁻¹).toMonoidHom
  have hvan_R₂' : vanIdeal R₂' = fiber₀ := vanIdeal_eq_of_prime_fiber R₂' fiber₀ hR₂'_cut hunit_fib₀
  obtain ⟨c, cols, g_k, D_k, hg_fib, hD_span_k, hD_one_k, hjac_one_k⟩ :=
    exists_jac_slice_at_one R₂' fiber₀ hvan_R₂'
  let red_base : OL_u →+* k := redSub OE red_OE L_u
  let J₂_base : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL_u) :=
    (Ideal.map (MvPolynomial.map j_u) J).map (conjPolyEquiv u_base).toRingHom
  have hfiber₀_base : fiber₀ = Ideal.map (MvPolynomial.map red_base) J₂_base := by
    rw [hfiber₀_def]; dsimp only [J₂_base]
    rw [Ideal.map_map, Ideal.map_map, hfiber_eq, Ideal.map_map]
    congr 1; apply RingHom.ext; intro p0
    change conjPoly b₂_k (MvPolynomial.map redO p0) =
      MvPolynomial.map red_base (conjPoly u_base (MvPolynomial.map j_u p0))
    rw [map_conjPoly_eq,
      show Units.map red_base.mapMatrix.toMonoidHom u_base = b₂_k from hu_base_red,
      MvPolynomial.map_map,
      show red_base.comp j_u = redO from RingHom.ext fun x => by
        change red_OE ⟨(j_u x).val.val, (j_u x).2⟩ = redO x
        rw [show (⟨(j_u x).val.val, (j_u x).2⟩ : OE) = ⟨x.val.val, x.2⟩ from Subtype.ext (hj_u_val x)]
        exact hred_OE_O x]
  choose g_rep hg_rep_mem hg_rep_eq using fun i : Fin c =>
    ideal_map_list_rep red_base J₂_base (hfiber₀_base ▸ hg_fib i)
  obtain ⟨d_sep, hd_sep_pos, hd_base_sep, hw_sep⟩ :=
    exists_mult_d_pair_sep p t d_base hp ht hd_base_pos w₂
  let polyCoeffs : MvPolynomial (Bool × Fin m × Fin m) k → Finset k := fun f => f.support.image f.coeff
  let S_k : Finset k :=
    polyCoeffs D_k ∪
    (Finset.univ.biUnion fun i : Fin c => (g_rep i).toFinset.biUnion fun pr => polyCoeffs pr.1)
  obtain ⟨d₁, hd₁_pos, hd_sep_1, hS_pow⟩ :=
    exists_d_covering_finset p t d_sep ht hd_sep_pos hκ_card S_k (fun z _ => Algebra.IsAlgebraic.isAlgebraic z)
  have hd_base_1 : d_base ∣ d₁ := dvd_trans hd_base_sep hd_sep_1
  have hD_pow : ∀ μ, (D_k.coeff μ) ^ (p ^ (t * d₁)) = D_k.coeff μ := fun μ => by
    by_cases hμ : μ ∈ D_k.support
    · exact hS_pow _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [notMem_support_iff.mp hμ, zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hg_pow : ∀ i, ∀ pr ∈ g_rep i, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d₁)) = pr.1.coeff μ := fun i pr hpr μ => by
    by_cases hμ : μ ∈ pr.1.support
    · exact hS_pow _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨pr, List.mem_toFinset.mpr hpr, Finset.mem_image_of_mem _ hμ⟩⟩))
    · rw [notMem_support_iff.mp hμ, zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hD_Lu : D ≤ L_u := le_trans hD_L₀ hL₀_Lu
  have hLu_L1 : L_u ≤ Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x}) := by
    have hL0_L1 : L₀ ≤ Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x}) := by
      rw [hL₀_eq]; refine Subfield.closure_le.mpr ?_
      rintro z (⟨w, rfl⟩ | hz)
      · exact Subfield.subset_closure (Or.inl ⟨w, rfl⟩)
      · exact Subfield.subset_closure (Or.inr (pow_q_dvd_eq_self (dvd_trans ⟨d_u, rfl⟩ hd_base_1) hz))
    rw [hLu_eq]; refine Subfield.closure_le.mpr ?_
    rintro x (⟨y, rfl⟩ | hx)
    · exact hL0_L1 y.2
    · exact Subfield.subset_closure (Or.inr (pow_q_dvd_eq_self hd_base_1 (by
        change x ^ (q ^ d_base) = x; rwa [show q ^ d_base = (p ^ (t * d₀)) ^ d_u by simp [q, d_base, pow_mul]])))
  obtain ⟨e₁, ι_b₁, hfin₁, b₁, hπ₁_irr, hdvr₁, _, heC₁, heX₁, hcoord₁, hli₁⟩ := mk_hOL_data hOL_ext d₁ hd₁_pos
  obtain ⟨g_OL, D_kd, hG₂''_eq, hu_c_red, hM_G₂'', hJ₂_E, hvan_R₂'_eq,
    hg_mem_J₂, hD_span', hD_one', hjac_one'⟩ :=
    step6_finish_d1 ht hd₁_pos hd_base_sep hd_sep_1 OE hval_OE D L_u
      (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x}))
      hD_Lu hLu_L1 rfl π hπ_ne hπ0_lt hval_D e_K0 he_K0_symm
      red_OE hred_OE_ker hred_OE_surj redO hred_OE_O hred_OE_K0
      ρ J hJ_iff fiber hfiber_eq R hR_eq G₂' G₂'' hG₂_cut hG₂_cl hG₂_irr hG₂_red
      w₂ R₂_pairs hR₂_data b₂_k R₂' hR₂'_eq hM_R fiber₀ hvan_R₂'
      j_u hj_u_val u_base rfl hall_G₂''
      red_base (fun _ => rfl) hu_base_red J₂_base rfl hfiber₀_base
      hw_sep ⟨e₁, ι_b₁, hfin₁, b₁, hπ₁_irr, hdvr₁, heC₁, heX₁, hcoord₁, hli₁⟩
      cols g_k D_k g_rep hg_rep_mem hg_rep_eq hD_span_k hD_one_k hjac_one_k hD_pow hg_pow
  let ι_u_1_out : OL_u →+* OE.comap (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x})).subtype :=
    ((Subfield.inclusion hLu_L1).comp OL_u.subtype).codRestrict _ (fun x => x.2)
  exact ⟨d₁, hd₁_pos, um ι_u_1_out u_base, G₂'', c, cols, g_OL, D_kd,
    hG₂''_eq, hu_c_red, hM_G₂'', hJ₂_E, hvan_R₂'_eq, hg_mem_J₂, hD_span', hD_one', hjac_one'⟩

lemma lift_torus_and_match_root_datum
    {p t m : ℕ} [Fact p.Prime] (ht : 0 < t)
    {E Γ₀ : Type} [Field E] [CharP E p] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    (OE : ValuationSubring E)
    (D : Subfield E)
    (κ : Type) [Field κ] [CharP κ p]
    (hκ_card : Nat.card κ = p ^ t)
    (e_k₁_κ : finSubfieldA E p t ≃+* κ)
    (k₁_to_O : finSubfieldA E p t →+* OE.comap D.subtype)
    (hk₁_val : ∀ z : finSubfieldA E p t, (k₁_to_O z).val.val = z.1)
    (e_K0 : constClosure E p t ≃+* AlgebraicClosure κ)
    (he_K0_k1 : ∀ z : finSubfieldA E p t,
      e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = algebraMap κ (AlgebraicClosure κ) (e_k₁_κ z))
    (he_K0_symm : ∀ (d : ℕ) (_hd : 0 < d) (y : AlgebraicClosure κ),
      y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1)
    (he_K0_fwd : ∀ (d : ℕ) (_hd : 0 < d) (x : constClosure E p t),
      x.1 ^ (p ^ (t * d)) = x.1 → (e_K0 x) ^ (p ^ (t * d)) = e_K0 x)
    (red_OE : OE →+* AlgebraicClosure κ)
    (hred_OE_ker : ∀ x : OE, red_OE x = 0 ↔ Valued.v (R := E) x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (π : OE.comap D.subtype) (hπ_irr : Irreducible π)
    (hdigit_O : ∀ x : OE.comap D.subtype, ∃ (c : finSubfieldA E p t) (r : OE.comap D.subtype), x = k₁_to_O c + π * r)
    (redO : OE.comap D.subtype →+* AlgebraicClosure κ)
    (hredO_ker : ∀ x : OE.comap D.subtype, redO x = 0 ↔ π ∣ x)
    (hredO_k1 : ∀ z : finSubfieldA E p t, redO (k₁_to_O z) = algebraMap κ (AlgebraicClosure κ) (e_k₁_κ z))
    (hred_OE_O : ∀ x : OE.comap D.subtype, red_OE ⟨x.val.val, x.2⟩ = redO x)
    (hred_OE_K0 : ∀ (x : constClosure E p t) (hx : x.1 ∈ OE), red_OE ⟨x.1, hx⟩ = e_K0 x)
    (hOL_ext : ∀ (d : ℕ), 0 < d →
      let q := p ^ t
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let j : (OE.comap D.subtype) →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
        Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp (OE.comap D.subtype).subtype
          |>.codRestrict OL (fun x => x.2)
      ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
        (b : ι_b → OL),
        (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
        πL = j π ∧
        Irreducible πL ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (maximalIdeal OL) OL ∧
        Nat.card (ResidueField OL) = q ^ d ∧
        (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = πL ∧
        (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
          ∃ y : OE.comap D.subtype, j y = x) ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0))
    (hval_OE : OE = (Valued.v (R := E)).valuationSubring)
    {H : Type} [Monoid H] (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) (OE.comap D.subtype)))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ (OE.comap D.subtype).subtype (matPt (ρ x)) f = 0)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) (AlgebraicClosure κ)))
    [fiber.IsPrime]
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map redO) J)
    (R : Subgroup (Matrix (Fin m) (Fin m) (AlgebraicClosure κ))ˣ)
    (hR_eq : ∀ y, y ∈ R ↔ ∀ f ∈ fiber, eval (matPt y) f = 0)
    (hR_red : ∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1) ^ m = 0) → N = ⊥)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ y, y ∈ G₂' ↔ ∀ q ∈ J, eval₂ (D.subtype.comp (OE.comap D.subtype).subtype) (matPt y) q = 0)
    (hG₂_dense : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ x : H, eval (fun z => D.subtype (matPt (ρ x) z)) f = 0) → f ∈ vanIdeal G₂')
    (hG₂_cl : ∀ y : (Matrix (Fin m) (Fin m) E)ˣ, (∀ f ∈ vanIdeal G₂', eval (matPt y) f = 0) → y ∈ G₂')
    (hG₂_irr : ∀ a b, a * b ∈ vanIdeal G₂' → a ∈ vanIdeal G₂' ∨ b ∈ vanIdeal G₂')
    (hG₂_red : ∀ N : Subgroup G₂', N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ m = 0) → N = ⊥) :
    let O := OE.comap D.subtype
    let k := AlgebraicClosure κ
    let q := p ^ t
    ∃ (d₁ : ℕ) (_ : 0 < d₁)
      (r₂ : ℕ) (w₂ : Fin m → Fin r₂ → ℤ) (R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
      (b₂_k : (Matrix (Fin m) (Fin m) k)ˣ)
      (u_c : (Matrix (Fin m) (Fin m) (OE.comap (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x})).subtype))ˣ)
      (G₂'' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
      (R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
      (c : ℕ) (cols : Fin c ↪ Bool × Fin m × Fin m)
      (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) (OE.comap (Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x})).subtype))
      (D_kd : MvPolynomial (Bool × Fin m × Fin m) (finSubfieldA E p (t * d₁))),
      let L₁ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₁) = x})
      let OL₁ := OE.comap L₁.subtype
      let inclL₁ := L₁.subtype.comp OL₁.subtype
      let ι_kd₁_OL₁ : finSubfieldA E p (t * d₁) →+* OL₁ :=
        { toFun := fun z => ⟨⟨z.1, Subfield.subset_closure (Or.inr (by
            change z.1 ^ (q ^ d₁) = z.1; rw [show q ^ d₁ = p ^ (t * d₁) by rw [pow_mul]]; exact z.2))⟩,
            by show z.1 ∈ OE; rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht ‹_›) z.2⟩
          map_one' := Subtype.ext (Subtype.ext rfl)
          map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
          map_zero' := Subtype.ext (Subtype.ext rfl)
          map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
      let red₁ : OL₁ →+* k := red_OE.comp { toFun := fun x => ⟨x.val.val, x.2⟩
                                            map_one' := Subtype.ext rfl
                                            map_mul' := fun _ _ => Subtype.ext rfl
                                            map_zero' := Subtype.ext rfl
                                            map_add' := fun _ _ => Subtype.ext rfl }
      let J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL₁) :=
        { carrier := {f | ∀ g ∈ G₂'', eval₂ inclL₁ (matPt g) f = 0}, add_mem' := fun ha hb g hg => by rw [eval₂_add, ha g hg, hb g hg, add_zero]
          zero_mem' := fun _ _ => by simp
          smul_mem' := fun r {a} ha g hg => by rw [smul_eq_mul, eval₂_mul, ha g hg, mul_zero] }
      let fiber' : Ideal (MvPolynomial (Bool × Fin m × Fin m) k) :=
        Ideal.map (MvPolynomial.map red₁) J₂_OL
      G₂'' = G₂'.map (MulAut.conj (um inclL₁ u_c)⁻¹).toMonoidHom ∧
      R₂' = R.map (MulAut.conj b₂_k⁻¹).toMonoidHom ∧
      Units.map (red₁.mapMatrix.toMonoidHom) u_c = b₂_k ∧
      RootS.Data R₂_pairs ∧
      PinBundle.Model G₂'' w₂ R₂_pairs ∧
      PinBundle.Model R₂' w₂ R₂_pairs ∧
      vanIdeal G₂'' = Ideal.map (MvPolynomial.map inclL₁) J₂_OL ∧
      vanIdeal R₂' = fiber' ∧
      (∀ i, g_OL i ∈ J₂_OL) ∧
      (∀ h ∈ fiber', ∃ M : ℕ,
        (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ^ M * h ∈
          Ideal.span (Set.range fun i => MvPolynomial.map red₁ (g_OL i))) ∧
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map (red₁.comp ι_kd₁_OL₁) D_kd) ≠ 0 ∧
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red₁ (g_OL i))).det ≠ 0 := by
  classical
  intro O k q
  have hp : p.Prime := Fact.out
  have hval_OE' : ∀ x : E, x ∈ OE ↔ Valued.v (R := E) x ≤ 1 := fun x => by rw [hval_OE]; rfl
  haveI : Finite κ := Nat.finite_of_card_ne_zero (by rw [hκ_card]; exact pow_ne_zero t hp.ne_zero)
  haveI : CharP k p := charP_of_injective_ringHom (algebraMap κ k).injective p
  haveI : Algebra.IsAlgebraic κ k := IsAlgClosure.isAlgebraic
  -- Helper: `π.val.val ≠ 0` and `hval_D` from DVR structure on `O`.
  have hπ_ne : π.val.val ≠ 0 := fun h0 => hπ_irr.ne_zero (Subtype.ext (Subtype.ext h0))
  obtain ⟨eO_ps, _, _, _, _, hdvr_O, _, _, _, _, _⟩ := mk_hOL_data hOL_ext 1 one_pos
  haveI : IsDiscreteValuationRing O := by
    have hL1_eq : Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ 1) = x}) = D := by
      apply le_antisymm
      · refine Subfield.closure_le.mpr ?_
        rintro x (⟨y, rfl⟩ | hx)
        · exact y.2
        · have hx1 : x ^ (p ^ t) = x := by simpa [q] using hx
          have hmem : x ∈ finSubfieldA E p t := hx1
          change x ∈ D
          have h1 : (k₁_to_O ⟨x, hmem⟩).val.val = x := hk₁_val ⟨x, hmem⟩
          have h2 : (k₁_to_O ⟨x, hmem⟩).val.val ∈ D := (k₁_to_O ⟨x, hmem⟩).val.2
          rwa [h1] at h2
      · intro x hx; exact Subfield.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩)
    exact dvr_of_subfield_eq _ D hL1_eq hdvr_O
  have hval_D : ∀ x : D, x ≠ 0 → ∃ k : ℕ, π.val.val ^ k * x.val ∈ OE := fun x hx => by
    by_cases hmem : x.val ∈ OE
    · exact ⟨0, by simpa using hmem⟩
    · have hinv : x.val⁻¹ ∈ OE := by
        rw [hval_OE] at hmem ⊢; change Valued.v (R := E) x.val⁻¹ ≤ 1
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.mp hmem).le
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (show (⟨x⁻¹, hinv⟩ : O) ≠ 0 from fun h0 => inv_ne_zero hx (congrArg Subtype.val h0)) hπ_irr
      refine ⟨k, ?_⟩
      have hval := congrArg (fun z : O => z.val.val) hu
      change x.val⁻¹ = u.val.val.val * π.val.val ^ k at hval
      have hx0 : x.val ≠ 0 := fun h0 => hx (Subtype.ext h0)
      have hmul : π.val.val ^ k * x.val = u.inv.val.val := by
        have h1 : x.val⁻¹ * (π.val.val ^ k * x.val) = x.val⁻¹ * u.inv.val.val := by
          rw [show x.val⁻¹ * (π.val.val ^ k * x.val) = π.val.val ^ k * (x.val⁻¹ * x.val) by ring,
            inv_mul_cancel₀ hx0, mul_one, hval,
            show u.val.val.val * π.val.val ^ k * u.inv.val.val =
              (u.val.val.val * u.inv.val.val) * π.val.val ^ k by ring,
            show u.val.val.val * u.inv.val.val = 1 from congrArg (fun z : O => z.val.val) u.mul_inv, one_mul]
        exact mul_left_cancel₀ (inv_ne_zero hx0) h1
      rw [hmul]; exact u.inv.2
  -- Step 1: Extract split reductive model `(b₂_k, r₂, w₂, R₂_pairs)` for `R`.
  have ⟨hunit_J, hunit_fib⟩ := unitEqs_mem_J_and_fiber ρ J hJ_iff redO
  have hvan_R : vanIdeal R = fiber := vanIdeal_eq_of_prime_fiber R fiber hR_eq (hfiber_eq ▸ hunit_fib)
  have hR_cl : ∀ g : (Matrix (Fin m) (Fin m) k)ˣ, (∀ f ∈ vanIdeal R, eval (matPt g) f = 0) → g ∈ R :=
    fun g hg => (hR_eq g).mpr fun f hf => hg f (hvan_R.symm ▸ hf)
  have hR_irr : ∀ f g, f * g ∈ vanIdeal R → f ∈ vanIdeal R ∨ g ∈ vanIdeal R := fun f g hfg => by
    rw [hvan_R] at hfg ⊢; exact (inferInstance : fiber.IsPrime).mem_or_mem hfg
  obtain ⟨b₂_k, r₂, w₂, R₂_pairs, hR₂_data, hM_R⟩ := model_of_reductive R hR_cl hR_irr hR_red
  let R₂' : Subgroup (Matrix (Fin m) (Fin m) k)ˣ := R.map (MulAut.conj b₂_k⁻¹).toMonoidHom
  -- Step 2: Lift `b₂_k` verbatim to `b₂_OL₀ ∈ GL_m(OL₀)` over `d₀ > 0`.
  let S_b : Finset k :=
    Finset.univ.biUnion fun pr : Fin m × Fin m => {b₂_k.val pr.1 pr.2, b₂_k.inv pr.1 pr.2}
  obtain ⟨d₀, hd₀_pos, _, hSb_pow⟩ :=
    exists_d_covering_finset p t 1 ht one_pos hκ_card S_b (fun z _ => Algebra.IsAlgebraic.isAlgebraic z)
  let L₀ := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₀) = x})
  let OL₀ := OE.comap L₀.subtype
  let inclL₀ := L₀.subtype.comp OL₀.subtype
  let j₀ : O →+* OL₀ := mkHomJ D.subtype OE O.toSubring rfl (Set.range D.subtype ∪ {x : E | x ^ (q ^ d₀) = x}) (fun _ h => Or.inl h)
  let ι_kd₀_OL₀ : finSubfieldA E p (t * d₀) →+* OL₀ :=
    { toFun := fun z => ⟨⟨z.1, Subfield.subset_closure (Or.inr (by
        change z.1 ^ (q ^ d₀) = z.1; rw [show q ^ d₀ = p ^ (t * d₀) by rw [pow_mul]]; exact z.2))⟩,
        by show z.1 ∈ OE; rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht hd₀_pos) z.2⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_zero' := Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  let red₀ : OL₀ →+* k := red_OE.comp { toFun := fun x => ⟨x.val.val, x.2⟩
                                        map_one' := Subtype.ext rfl
                                        map_mul' := fun _ _ => Subtype.ext rfl
                                        map_zero' := Subtype.ext rfl
                                        map_add' := fun _ _ => Subtype.ext rfl }
  have hred₀_kd : ∀ z : finSubfieldA E p (t * d₀),
      red₀ (ι_kd₀_OL₀ z) = e_K0 ⟨z.1, ⟨d₀, hd₀_pos, z.2⟩⟩ := fun z =>
    hred_OE_K0 ⟨z.1, ⟨d₀, hd₀_pos, z.2⟩⟩ (by
      rw [hval_OE]; exact mem_OE_of_pow_eq (Nat.mul_pos ht hd₀_pos) z.2)
  have hred₀_j₀ : ∀ x : O, red₀ (j₀ x) = redO x := fun x => hred_OE_O x
  obtain ⟨b₂_OL₀, hb₂_red⟩ := lift_unit_to_ol hd₀_pos e_K0 he_K0_symm ι_kd₀_OL₀ red₀ hred₀_kd b₂_k
    (fun i j =>
      ⟨by simpa [q, pow_mul] using hSb_pow _ (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by simp⟩),
       by simpa [q, pow_mul] using hSb_pow _ (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by simp⟩)⟩)
  -- Step 3: Conjugate `G₂', ρ, J, fiber` by `b₂_OL₀⁻¹` and run `TorusLiftG.lift_torus_to_all` over `(L₀, OL₀, t * d₀)`!
  let b₂_E : (Matrix (Fin m) (Fin m) E)ˣ := um inclL₀ b₂_OL₀
  let G₂_0 : Subgroup (Matrix (Fin m) (Fin m) E)ˣ := G₂'.map (MulAut.conj b₂_E⁻¹).toMonoidHom
  let hD_L₀ : D ≤ L₀ := fun x hx => Subfield.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩)
  let i_D_L₀ : D →+* L₀ := Subfield.inclusion hD_L₀
  let b₂_L₀ : (Matrix (Fin m) (Fin m) L₀)ˣ := um OL₀.subtype b₂_OL₀
  let ρ₀ : H →* (Matrix (Fin m) (Fin m) L₀)ˣ :=
    (MulAut.conj b₂_L₀⁻¹).toMonoidHom.comp ((Units.map i_D_L₀.mapMatrix.toMonoidHom).comp ρ)
  let J₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL₀) :=
    (Ideal.map (MvPolynomial.map j₀) J).map (conjPolyEquiv b₂_OL₀).toRingHom
  let fiber₀ : Ideal (MvPolynomial (Bool × Fin m × Fin m) k) :=
    fiber.map (conjPolyEquiv b₂_k).toRingHom
  obtain ⟨e₀, ι_b₀, hfin₀, b₀, hπ₀_irr, hdvr₀, hcomp₀, heC₀, heX₀, hcoord₀, hli₀⟩ :=
    mk_hOL_data hOL_ext d₀ hd₀_pos
  obtain ⟨hprime₀, hJ₀_iff, hfiber₀_eq, hR₂'_cut, hunit_fib₀, hG₂0_cut, hJ₀_E_iff⟩ :=
    conj_model_setup OE i_D_L₀ L₀.subtype L₀.subtype_injective O.toSubring (fun _ => Iff.rfl)
      OL₀.toSubring (fun _ => Iff.rfl) j₀ (fun _ => rfl) b₀ hcoord₀ hli₀
      redO red₀ hred₀_j₀ b₂_OL₀ b₂_k hb₂_red ρ J hJ_iff fiber hfiber_eq (hfiber_eq ▸ hunit_fib) R hR_eq
      G₂' hG₂_cut hG₂_dense
  haveI : fiber₀.IsPrime := hprime₀
  have hπ0_lt : Valued.v (R := E) π.val.val < 1 :=
    (hred_OE_ker ⟨π.val.val, π.2⟩).mp ((hred_OE_O π).trans ((hredO_ker π).mpr dvd_rfl))
  have hT_in_R₂' : ∀ s : Fin r₂ → kˣ, torUnit w₂ s ∈ R₂' := fun s => by
    obtain ⟨g, hg, hge⟩ := hM_R.2.2.2.2.1 s
    have : g = torUnit w₂ s := Units.ext hge; rwa [← this]
  obtain ⟨d_u, hd_u_pos, u_base, hu_base_red, hall_G₂'', hred_base_0, _⟩ :=
    step34_lift_torus ht hd₀_pos OE hval_OE D L₀ hD_L₀ π hπ0_lt e_k₁_κ e_K0
      he_K0_k1 he_K0_symm he_K0_fwd red_OE hred_OE_ker hred_OE_K0
      ι_kd₀_OL₀ (fun _ => rfl) red₀ (fun _ => rfl) e₀ hπ₀_irr hdvr₀ heC₀ heX₀
      (fun d' hd' => ol_basis_subext ht hd₀_pos hd' hOL_ext hval_OE)
      b₂_OL₀ b₂_k hb₂_red ρ₀ J₀ hJ₀_iff fiber₀ hfiber₀_eq hunit_fib₀
      G₂' G₂_0 rfl hG₂0_cut hJ₀_E_iff R₂' hR₂'_cut w₂ hT_in_R₂'
  let L_u := Subfield.closure (Set.range L₀.subtype ∪ {x : E | x ^ ((p ^ (t * d₀)) ^ d_u) = x})
  let OL_u := OE.comap L_u.subtype
  have hL₀_Lu : L₀ ≤ L_u := fun x hx => Subfield.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩)
  let ι_0_u : OL₀ →+* OL_u := ((Subfield.inclusion hL₀_Lu).comp OL₀.subtype).codRestrict OL_u (fun x => x.2)
  obtain ⟨d₁, hd₁_pos, u_c_out, G₂'', c, cols, g_OL, D_kd,
    hG₂''_eq, hu_c_red, hM_G₂'', hJ₂_E, hvan_R₂'_eq, hg_mem_J₂, hD_span', hD_one', hjac_one'⟩ :=
    step5_choose_and_finish ht hd₀_pos hd_u_pos hκ_card OE hval_OE D L₀ L_u hD_L₀ hL₀_Lu rfl rfl
      π hπ_ne hπ0_lt hval_D e_K0 he_K0_symm red_OE hred_OE_ker hred_OE_surj redO hred_OE_O hred_OE_K0
      hOL_ext ρ J hJ_iff fiber hfiber_eq R hR_eq G₂' hG₂_cut hG₂_cl hG₂_irr hG₂_red
      w₂ R₂_pairs hR₂_data b₂_k R₂' rfl hM_R fiber₀ rfl hR₂'_cut hunit_fib₀
      (ι_0_u.comp j₀) (fun _ => rfl) u_base hu_base_red hall_G₂''
  exact ⟨d₁, hd₁_pos, r₂, w₂, R₂_pairs, b₂_k, u_c_out, G₂'', R₂', c, cols, g_OL, D_kd,
    hG₂''_eq, rfl, hu_c_red, hR₂_data, hM_G₂'', hM_R, hJ₂_E, hvan_R₂'_eq,
    hg_mem_J₂, hD_span', hD_one', hjac_one'⟩

end
end V4UMPA
