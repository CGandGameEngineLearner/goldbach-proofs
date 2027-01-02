import Conjectures.Liuxiv.ShapiroSectionTransport

noncomputable section
namespace Liuxiv.DualCenterLocalKernel

variable {Γ V I E k : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Field k] [IsAlgClosed k] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    [Finite I] [MulAction Γ I] [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]
    (D : V → Subgroup Γ) (α : Γ →* MulAut E) (p : E →* (I → kˣ))

def Cocy (c : Γ → E) : Prop :=
  Continuous c ∧ ∀ g h, c (g*h) = c g * α g (c h)

def Triv (c : Γ → E) (H : Subgroup Γ) (e : E) : Prop :=
  ∀ g ∈ H, c g * α g e = e

def Local (c : Γ → E) : Prop :=
  Cocy α c ∧ ∀ v, ∃ e, Triv α c (D v) e

theorem permutation (hi : ∀ i : I, IsLocallyConstant (fun g : Γ => g • i))
    (dense : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (c : Γ → I → kˣ) (hc : Continuous c)
    (law : ∀ g h i, c (g*h) i = c g i * c h (g⁻¹ • i))
    (loc : ∀ v, ∃ b : I → kˣ, ∀ g ∈ D v, ∀ i, c g i * b (g⁻¹ • i) = b i) :
    ∃ b : I → kˣ, ∀ g i, c g i * b (g⁻¹ • i) = b i := by
  classical
  have _ : True := (fun (_ : IsTopologicalGroup Γ) (_ : IsAlgClosed k)
      (_ : IsTopologicalRing k) (_ : Finite I) => trivial)
    inferInstance inferInstance inferInstance inferInstance
  have hstab : ∀ i : I, ∀ g : Γ, g • i = i → c g i = 1 := by
    intro i
    let S : Set Γ := {g : Γ | g • i = i}
    have hSopen : IsOpen S := (hi i).isOpen_fiber i
    let U : Set Γ := {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v}
    have hSU_dense : Dense ({g : S | (g.1 : Γ) ∈ U}) := by
      rw [dense_iff_inter_open]
      intro t ht hne
      rcases hne with ⟨⟨g0, hg0⟩, hgt⟩
      rcases isOpen_induced_iff.mp ht with ⟨W, hWopen, rfl⟩
      have hWS_open : IsOpen (W ∩ S) := hWopen.inter hSopen
      have hWS_ne : (W ∩ S).Nonempty := ⟨g0, hgt, hg0⟩
      rcases dense.inter_open_nonempty (W ∩ S) hWS_open hWS_ne with ⟨g, ⟨hgW, hgS⟩, hgU⟩
      exact ⟨⟨g, hgS⟩, hgW, hgU⟩
    have heq_on : ∀ g : S, (g.1 : Γ) ∈ U → c g.1 i = 1 := by
      rintro ⟨g, hgS⟩ ⟨v, r, hvr⟩
      obtain ⟨bv, hbv⟩ := loc v
      let h := r⁻¹ * g * r
      have hhfix : h⁻¹ • (r⁻¹ • i) = r⁻¹ • i := by
        have h1 : h • (r⁻¹ • i) = r⁻¹ • i := by
          change (r⁻¹ * g * r) • (r⁻¹ • i) = r⁻¹ • i
          rw [mul_smul, mul_smul, smul_inv_smul, hgS]
        exact inv_smul_eq_iff.mpr h1.symm
      have hch : c h (r⁻¹ • i) = 1 := by
        have h1 := hbv h hvr (r⁻¹ • i)
        rw [hhfix] at h1
        exact mul_eq_right.mp h1
      have hginv : g⁻¹ • i = i := inv_smul_eq_iff.mpr hgS.symm
      have hgr1 : c (g * r) i = c g i * c r i := by
        rw [law g r i, hginv]
      have hgr2 : c (g * r) i = c r i := by
        have hgr : g * r = r * h := by
          dsimp only [h]
          group
        rw [hgr, law r h i, hch, mul_one]
      exact mul_right_cancel (by rw [← hgr1, hgr2, one_mul])
    have hcont_i : Continuous (fun g : S => (c g.1 i : k)) :=
      Units.continuous_val.comp ((continuous_apply i).comp (hc.comp continuous_subtype_val))
    have hcl : IsClosed {g : S | (c g.1 i : k) = 1} := isClosed_eq hcont_i continuous_const
    have hsub : {g : S | (g.1 : Γ) ∈ U} ⊆ {g : S | (c g.1 i : k) = 1} := fun g hg => by
      change (c g.1 i : k) = 1
      rw [heq_on g hg, Units.val_one]
    have hall : closure {g : S | (g.1 : Γ) ∈ U} ⊆ {g : S | (c g.1 i : k) = 1} :=
      hcl.closure_subset_iff.mpr hsub
    intro g hgS
    apply Units.ext
    exact hall (hSU_dense ⟨g, hgS⟩)
  -- Pick one representative per orbit using Quotient of MulAction.orbitRel
  let rep : Quotient (MulAction.orbitRel Γ I) → I := fun q => Quotient.out q
  have hmem_orb : ∀ i : I, ∃ g : Γ, g • rep (Quotient.mk (MulAction.orbitRel Γ I) i) = i := by
    intro i
    have hrel : MulAction.orbitRel Γ I (rep (Quotient.mk (MulAction.orbitRel Γ I) i)) i :=
      Quotient.exact (Quotient.out_eq _)
    rcases hrel with ⟨g, hg⟩
    exact ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩
  choose g0 hg0 using hmem_orb
  let b : I → kˣ := fun i => c (g0 i) i
  have hb_indep : ∀ (i : I) (g : Γ),
      g • rep (Quotient.mk (MulAction.orbitRel Γ I) i) = i → c g i = b i := by
    intro i g hg
    let s := (g0 i)⁻¹ * g
    have hs : s • rep (Quotient.mk (MulAction.orbitRel Γ I) i) =
        rep (Quotient.mk (MulAction.orbitRel Γ I) i) := by
      dsimp only [s]
      rw [mul_smul, hg, inv_smul_eq_iff, hg0 i]
    have hcs : c s (rep (Quotient.mk (MulAction.orbitRel Γ I) i)) = 1 := hstab _ s hs
    have hgs : g = g0 i * s := by
      dsimp only [s]
      group
    rw [hgs, law (g0 i) s i]
    have hinv : (g0 i)⁻¹ • i = rep (Quotient.mk (MulAction.orbitRel Γ I) i) :=
      inv_smul_eq_iff.mpr (hg0 i).symm
    rw [hinv, hcs, mul_one]
  refine ⟨b, fun g i => ?_⟩
  have horb_eq : Quotient.mk (MulAction.orbitRel Γ I) (g⁻¹ • i) =
      Quotient.mk (MulAction.orbitRel Γ I) i :=
    Quotient.sound ⟨g⁻¹, rfl⟩
  have hrep_eq : (g⁻¹ * g0 i) • rep (Quotient.mk (MulAction.orbitRel Γ I) (g⁻¹ • i)) =
      g⁻¹ • i := by
    rw [horb_eq, mul_smul, hg0 i]
  rw [← hb_indep (g⁻¹ • i) (g⁻¹ * g0 i) hrep_eq, ← law g (g⁻¹ * g0 i) i, mul_inv_cancel_left]

omit [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] in
private lemma exists_units_root (n : ℕ) (hn : 0 < n) (u : kˣ) : ∃ v : kˣ, v ^ n = u := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) hn
  have hrne : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hr
    exact u.ne_zero hr.symm
  refine ⟨Units.mk0 r hrne, ?_⟩
  apply Units.ext
  simpa [Units.val_pow_eq_pow_val] using hr

theorem comparison (hi : ∀ i : I, IsLocallyConstant (fun g : Γ => g • i))
    (dense : Dense {g : Γ | ∃ (v : V) (r : Γ), r⁻¹ * g * r ∈ D v})
    (fin : Set.Finite (Set.range α)) (ha : ∀ e, Continuous (fun g => α g e))
    (hp : Continuous p) (onto : Function.Surjective p)
    (eqv : ∀ g e i, p (α g e) i = p e (g⁻¹ • i)) :
    (∀ H : Subgroup Γ, ∀ b : I → kˣ, (∀ g ∈ H, ∀ i, b (g⁻¹ • i) = b i) →
      ∃ e : E, p e = b ∧ ∀ g ∈ H, α g e = e) ∧
    (∀ H : Subgroup Γ, ∀ c : Γ → E, (∀ g ∈ H, p (c g) = 1) →
      (∃ e, Triv α c H e) → ∃ e, p e = 1 ∧ Triv α c H e) ∧
    ∀ c : Γ → E, Local D α c →
      ∃ (a : Γ → E) (e : E), Cocy α a ∧ (∀ g, p (a g) = 1) ∧
        (∀ v, ∃ z, p z = 1 ∧ Triv α a (D v) z) ∧
        (∀ g, a g = e⁻¹ * c g * α g e) := by
  classical
  have h1 : ∀ H : Subgroup Γ, ∀ b : I → kˣ, (∀ g ∈ H, ∀ i, b (g⁻¹ • i) = b i) →
      ∃ e : E, p e = b ∧ ∀ g ∈ H, α g e = e := by
    intro H b hb
    let M : Subgroup (MulAut E) := (α.comp H.subtype).range
    have hMfin : Set.Finite (M : Set (MulAut E)) := by
      refine fin.subset ?_
      rintro _ ⟨⟨g, _⟩, rfl⟩
      exact ⟨g, rfl⟩
    let : Fintype M := hMfin.fintype
    have hn : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨1⟩
    -- Choose an n-th root of b constant on each H-orbit of I
    let bOrb : Quotient (MulAction.orbitRel H I) → kˣ :=
      Quotient.lift b (fun i₁ i₂ hrel => by
        rcases hrel with ⟨⟨g, hg⟩, rfl⟩
        have h := hb g⁻¹ (H.inv_mem hg) i₂
        simpa using h)
    choose rOrb hrOrb using fun q => exists_units_root (k := k) (Fintype.card M) hn (bOrb q)
    let b' : I → kˣ := fun i => rOrb (Quotient.mk (MulAction.orbitRel H I) i)
    have hb'pow : ∀ i, b' i ^ Fintype.card M = b i := fun i =>
      hrOrb (Quotient.mk (MulAction.orbitRel H I) i)
    have hb'inv : ∀ g ∈ H, ∀ i, b' (g⁻¹ • i) = b' i := by
      intro g hg i
      dsimp only [b']
      congr 1
      exact Quotient.sound ⟨⟨g⁻¹, H.inv_mem hg⟩, rfl⟩
    obtain ⟨e', he'⟩ := onto b'
    let e : E := ∏ σ : M, σ.1 e'
    refine ⟨e, ?_, ?_⟩
    · funext i
      have hp_e : p e = ∏ σ : M, p (σ.1 e') := map_prod p (fun σ : M => σ.1 e') Finset.univ
      rw [hp_e, Finset.prod_apply]
      have hterm : ∀ σ : M, p (σ.1 e') i = b' i := by
        rintro ⟨σ, ⟨g, hg⟩, rfl⟩
        change p (α g e') i = b' i
        rw [eqv g e' i, he', hb'inv g hg i]
      rw [Finset.prod_congr rfl fun σ _ => hterm σ, Finset.prod_const, Finset.card_univ, hb'pow i]
    · intro g hg
      let τ : M := ⟨α g, ⟨g, hg⟩, rfl⟩
      have hmap : α g e = ∏ σ : M, (τ * σ).1 e' := by
        dsimp only [e]
        rw [map_prod]
        rfl
      rw [hmap]
      exact Equiv.prod_comp (Equiv.mulLeft τ) (fun σ : M => σ.1 e')
  have h2 : ∀ H : Subgroup Γ, ∀ c : Γ → E, (∀ g ∈ H, p (c g) = 1) →
      (∃ e, Triv α c H e) → ∃ e, p e = 1 ∧ Triv α c H e := by
    rintro H c hc ⟨e0, he0⟩
    have hbinv : ∀ g ∈ H, ∀ i, p e0 (g⁻¹ • i) = p e0 i := by
      intro g hg i
      have h := congrFun (congrArg p (he0 g hg)) i
      rw [map_mul, Pi.mul_apply, hc g hg, Pi.one_apply, one_mul, eqv g e0 i] at h
      exact h
    obtain ⟨e1, he1p, he1fix⟩ := h1 H (p e0) hbinv
    refine ⟨e0 * e1⁻¹, by rw [map_mul, map_inv, he1p, mul_inv_cancel], fun g hg => ?_⟩
    rw [map_mul, map_inv, he1fix g hg, ← mul_assoc, he0 g hg]
  refine ⟨h1, h2, fun c ⟨⟨hc_cont, hc_law⟩, hc_loc⟩ => ?_⟩
  have hpc_cont : Continuous (fun g => p (c g)) := hp.comp hc_cont
  have hpc_law : ∀ g h i, p (c (g * h)) i = p (c g) i * p (c h) (g⁻¹ • i) := by
    intro g h i
    rw [hc_law g h, map_mul, Pi.mul_apply, eqv g (c h) i]
  have hpc_loc : ∀ v, ∃ b : I → kˣ, ∀ g ∈ D v, ∀ i, p (c g) i * b (g⁻¹ • i) = b i := by
    intro v
    obtain ⟨ev, hev⟩ := hc_loc v
    refine ⟨p ev, fun g hg i => ?_⟩
    have h := congrFun (congrArg p (hev g hg)) i
    rw [map_mul, Pi.mul_apply, eqv g ev i] at h
    exact h
  obtain ⟨b, hb⟩ := permutation D hi dense (fun g => p (c g)) hpc_cont hpc_law hpc_loc
  obtain ⟨e, he⟩ := onto b
  let a : Γ → E := fun g => e⁻¹ * c g * α g e
  have ha_cocy : Cocy α a := by
    refine ⟨?_, fun g h => ?_⟩
    · exact (continuous_const.mul hc_cont).mul (ha e)
    · dsimp only [a]
      rw [hc_law g h, map_mul, map_mul, map_mul, map_inv, MulAut.mul_apply]
      group
  have ha_p : ∀ g, p (a g) = 1 := by
    intro g
    funext i
    dsimp only [a]
    rw [map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Pi.one_apply,
      eqv g e i, he, mul_assoc, hb g i, inv_mul_cancel]
  have ha_loc : ∀ v, ∃ z, p z = 1 ∧ Triv α a (D v) z := by
    intro v
    obtain ⟨ev, hev⟩ := hc_loc v
    apply h2 (D v) a (fun g _ => ha_p g)
    refine ⟨e⁻¹ * ev, fun g hg => ?_⟩
    dsimp only [a]
    rw [map_mul, map_inv]
    have h := hev g hg
    calc e⁻¹ * c g * α g e * ((α g e)⁻¹ * α g ev)
        = e⁻¹ * (c g * α g ev) := by group
      _ = e⁻¹ * ev := by rw [h]
  exact ⟨a, e, ha_cocy, ha_p, ha_loc, fun _ => rfl⟩

end Liuxiv.DualCenterLocalKernel
