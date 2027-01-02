import Conjectures.Liuxiv.AbelianCharacterDescent
import Conjectures.Liuxiv.OrbitProjectorIso
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient

noncomputable section
namespace Liuxiv.SelfTwistRestriction
open Liuxiv.OrbitProjectorIso

variable {B X Y k Λ : Type} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Field k] [CharZero k] [IsAlgClosed k] (p : X → B) (i : Y → X)
    (V : Λ → Submodule k (X → k)) (s : Λ) (S : Subgroup (B →* kˣ))

def SupportData (f : X → k) : Prop :=
  ∃ L : Subgroup B, CompactSpace (B ⧸ L) ∧ T2Space (B ⧸ L) ∧
    ZeroDimensionalSpace (B ⧸ L) ∧
    IsCompact ((fun x => QuotientGroup.mk' L (p x)) '' Function.support f) ∧
    ∀ x, p x ∈ L → ∃ y, f x = f (i y)

private lemma finite_quotient_of_isOpen_compact {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (M : Subgroup G) (hM : IsOpen (M : Set G)) : Finite (G ⧸ M) := by
  classical
  have hcov : (Set.univ : Set G) ⊆ ⋃ g : G, (fun x => g * x) '' (M : Set G) := by
    intro g _
    exact Set.mem_iUnion.mpr ⟨g, 1, M.one_mem, mul_one g⟩
  have hopen : ∀ g : G, IsOpen ((fun x => g * x) '' (M : Set G)) := fun g =>
    (Homeomorph.mulLeft g).isOpenMap _ hM
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hsurj : Function.Surjective (fun g : F => (g.1 : G ⧸ M)) := by
    intro z
    refine Quotient.inductionOn' z fun x => ?_
    rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ x)) with ⟨g, hgF, m, hm, rfl⟩
    refine ⟨⟨g, hgF⟩, ?_⟩
    symm
    change (g : G ⧸ M) * (m : G ⧸ M) = (g : G ⧸ M)
    rw [(QuotientGroup.eq_one_iff m).mpr hm, mul_one]
  exact Finite.of_surjective _ hsurj

theorem exactRestriction [Fintype S] [Invertible (Fintype.card S : k)]
    (r : (X → k) →ₗ[k] (Y → k)) (res : ∀ f y, r f y = f (i y))
    (fiber : ∀ y, p (i y) = 1) (supp : ∀ f ∈ V s, SupportData p i f)
    (indep : iSupIndep V) (label : (B →* kˣ) → Λ)
    (stab : ∀ χ : B →* kˣ, IsOpen (χ.ker : Set B) → Set.Finite (Set.range χ) →
      (label χ = s ↔ χ ∈ S))
    (move : ∀ χ : B →* kˣ, IsOpen (χ.ker : Set B) → Set.Finite (Set.range χ) →
      ∀ f ∈ V s, (fun x => (χ (p x)).val * f x) ∈ V (label χ))
    (T : S →* Module.End k (X → k))
    (act : ∀ χ f x, T χ f x = (χ.val (p x)).val * f x)
    (pres : ∀ χ, ∀ f ∈ V s, T χ f ∈ V s) :
    let W := ⨅ χ : S, LinearMap.ker (T χ - 1)
    (∀ f ∈ V s, f ∈ W → r f = 0 → f = 0) ∧
    ∀ U : Submodule k (X → k), (∀ χ, ∀ f ∈ U, T χ f ∈ U) →
      ∃ e : ((V s ⊓ U) ⊓ W : Submodule k (X → k)) ≃ₗ[k] ((V s ⊓ U).map r),
        (∀ f, (e f).val = r f.val) ∧
        ∀ f ∈ V s ⊓ U, ∀ y : (V s ⊓ U).map r, y.val = r f →
          (e.symm y).val = avgProjector T f := by
  classical
  intro W
  have hpart1 : ∀ f ∈ V s, f ∈ W → r f = 0 → f = 0 := by
    intro f hf hfW hrf
    obtain ⟨L, hcomp, ht2, hzd, hsupp_comp, hL⟩ := supp f hf
    let K : Set (B ⧸ L) := (fun x => QuotientGroup.mk' L (p x)) '' Function.support f
    have hKclosed : IsClosed K := hsupp_comp.isClosed
    have h1notK : (1 : B ⧸ L) ∉ K := by
      rintro ⟨x, hx, hpx⟩
      have hpL : p x ∈ L := (QuotientGroup.eq_one_iff (p x)).mp hpx
      obtain ⟨y, hy⟩ := hL x hpL
      have h0 : f (i y) = 0 := by
        rw [← res f y, hrf]
        rfl
      exact hx (hy.trans h0)
    obtain ⟨M, hMK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      hKclosed.isOpen_compl h1notK
    let Q := (B ⧸ L) ⧸ M.toSubgroup
    have hfinQ : Finite Q := finite_quotient_of_isOpen_compact M.toSubgroup M.isOpen'
    let π : B →* Q := (QuotientGroup.mk' M.toSubgroup).comp (QuotientGroup.mk' L)
    have hπ_cont : Continuous (QuotientGroup.mk' L : B → B ⧸ L) := continuous_quot_mk
    have hπker_open : IsOpen (π.ker : Set B) := by
      have heq : (π.ker : Set B) = (QuotientGroup.mk' L) ⁻¹' (M.toSubgroup : Set (B ⧸ L)) := by
        ext b
        change QuotientGroup.mk' M.toSubgroup (QuotientGroup.mk' L b) = 1 ↔ _
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        rfl
      rw [heq]
      exact M.isOpen'.preimage hπ_cont
    have hvan_ker : ∀ x : X, π (p x) = 1 → f x = 0 := by
      intro x hx
      by_contra hfx
      have hmemM : QuotientGroup.mk' L (p x) ∈ (M.toSubgroup : Set (B ⧸ L)) := by
        change QuotientGroup.mk' M.toSubgroup (QuotientGroup.mk' L (p x)) = 1 at hx
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
        exact hx
      exact hMK hmemM ⟨x, hfx, rfl⟩
    have hfinDual : Finite (Q →* kˣ) := AbelianCharacterDescent.finite_hom_units_of_finite
    let : Fintype (Q →* kˣ) := Fintype.ofFinite (Q →* kˣ)
    let g : (Q →* kˣ) → (X → k) := fun ψ x => ((ψ.comp π) (p x)).val * f x
    have hg_mem : ∀ ψ : Q →* kˣ, g ψ ∈ V (label (ψ.comp π)) := by
      intro ψ
      have hopen : IsOpen ((ψ.comp π).ker : Set B) :=
        Subgroup.isOpen_mono (fun b hb => by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hb, map_one])
          hπker_open
      have hfin : Set.Finite (Set.range (ψ.comp π)) :=
        (Set.finite_range ψ).subset (by rintro _ ⟨b, rfl⟩; exact ⟨π b, rfl⟩)
      exact move (ψ.comp π) hopen hfin f hf
    have hdiv : ∀ (d : kˣ) (n : ℕ), 0 < n → ∃ r : kˣ, r ^ n = d :=
      fun d _ hn => AbelianCharacterDescent.units_divisible_of_isAlgClosed d hn
    have hroot : ∀ n : ℕ, 1 < n → ∃ ζ : kˣ, ζ ^ n = 1 ∧ ζ ≠ 1 :=
      fun _ hn => AbelianCharacterDescent.exists_nontrivial_root_of_unity hn
    have hsum0 : ∑ ψ : Q →* kˣ, g ψ = 0 := by
      funext x
      rw [Finset.sum_apply, Pi.zero_apply]
      by_cases h1 : π (p x) = 1
      · simp [g, hvan_ker x h1]
      · dsimp only [g]
        simp_rw [MonoidHom.comp_apply, ← Finset.sum_mul]
        rw [AbelianCharacterDescent.sum_char_eq_zero_of_ne_one hdiv hroot h1, zero_mul]
    -- Split sum into s-component and non-s-component; use iSupIndep V
    let Fs : Finset (Q →* kˣ) := Finset.univ.filter (fun ψ => label (ψ.comp π) = s)
    let Fns : Finset (Q →* kˣ) := Finset.univ.filter (fun ψ => label (ψ.comp π) ≠ s)
    have hsum_split : ∑ ψ ∈ Fs, g ψ + ∑ ψ ∈ Fns, g ψ = 0 := by
      have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun ψ : Q →* kˣ => label (ψ.comp π) = s) g
      exact h.trans hsum0
    have hmem_s : ∑ ψ ∈ Fs, g ψ ∈ V s :=
      Submodule.sum_mem (V s) fun ψ hψ => by
        have hlbl : label (ψ.comp π) = s := (Finset.mem_filter.mp hψ).2
        rw [← hlbl]
        exact hg_mem ψ
    let Tset : Set Λ := {t | t ≠ s}
    have hmem_ns : ∑ ψ ∈ Fns, g ψ ∈ ⨆ t ∈ Tset, V t :=
      Submodule.sum_mem _ fun ψ hψ =>
        le_iSup₂ (f := fun (t : Λ) (_ : t ∈ Tset) => V t) (label (ψ.comp π))
          (Finset.mem_filter.mp hψ).2 (hg_mem ψ)
    have hdisj : Disjoint (V s) (⨆ t ∈ Tset, V t) :=
      indep.disjoint_biSup (fun (h : s ∈ Tset) => h rfl)
    have hs_eq0 : ∑ ψ ∈ Fs, g ψ = 0 := by
      have hneg : ∑ ψ ∈ Fs, g ψ = -(∑ ψ ∈ Fns, g ψ) := eq_neg_of_add_eq_zero_left hsum_split
      have hboth : ∑ ψ ∈ Fs, g ψ ∈ V s ⊓ ⨆ t ∈ Tset, V t :=
        ⟨hmem_s, hneg ▸ Submodule.neg_mem _ hmem_ns⟩
      rw [hdisj.eq_bot] at hboth
      exact hboth
    have hg_eq_f : ∀ ψ ∈ Fs, g ψ = f := by
      intro ψ hψ
      have hlbl : label (ψ.comp π) = s := (Finset.mem_filter.mp hψ).2
      have hopen : IsOpen ((ψ.comp π).ker : Set B) :=
        Subgroup.isOpen_mono (fun b hb => by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hb, map_one])
          hπker_open
      have hfin : Set.Finite (Set.range (ψ.comp π)) :=
        (Set.finite_range ψ).subset (by rintro _ ⟨b, rfl⟩; exact ⟨π b, rfl⟩)
      have hmemS : ψ.comp π ∈ S := (stab (ψ.comp π) hopen hfin).mp hlbl
      have hfix : T ⟨ψ.comp π, hmemS⟩ f = f := by
        have hker : f ∈ LinearMap.ker (T ⟨ψ.comp π, hmemS⟩ - 1) :=
          iInf_le (fun χ : S => LinearMap.ker (T χ - 1)) ⟨ψ.comp π, hmemS⟩ hfW
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hker
        exact hker
      funext x
      have hx := congrFun hfix x
      rw [act ⟨ψ.comp π, hmemS⟩ f x] at hx
      exact hx
    have h1_mem_Fs : (1 : Q →* kˣ) ∈ Fs := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcomp1 : (1 : Q →* kˣ).comp π = 1 := rfl
      rw [hcomp1]
      have hfin1 : Set.Finite (Set.range (1 : B →* kˣ)) :=
        (Set.finite_singleton (1 : kˣ)).subset (by rintro _ ⟨b, rfl⟩; rfl)
      exact (stab 1 (by simp) hfin1).mpr S.one_mem
    have hcard_pos : 0 < Fs.card := Finset.card_pos.mpr ⟨1, h1_mem_Fs⟩
    have hmul0 : (Fs.card : k) • f = 0 := by
      rw [Nat.cast_smul_eq_nsmul k, ← Finset.sum_const, ← Finset.sum_congr rfl hg_eq_f]
      exact hs_eq0
    exact (smul_eq_zero.mp hmul0).resolve_left (Nat.cast_ne_zero.mpr hcard_pos.ne')
  refine ⟨hpart1, fun U hU => ?_⟩
  have havg_mem : ∀ f ∈ V s ⊓ U, avgProjector T f ∈ (V s ⊓ U) ⊓ W := by
    rintro f ⟨hfV, hfU⟩
    have havgV : avgProjector T f ∈ V s := by
      change ⅟(Fintype.card S : k) • ∑ χ : S, T χ f ∈ V s
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun χ _ => pres χ f hfV)
    have havgU : avgProjector T f ∈ U := by
      change ⅟(Fintype.card S : k) • ∑ χ : S, T χ f ∈ U
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun χ _ => hU χ f hfU)
    have havgW : avgProjector T f ∈ W := by
      rw [Submodule.mem_iInf]
      intro χ
      rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self,
        action_comp_avgProjector T χ f, sub_self]
    exact ⟨⟨havgV, havgU⟩, havgW⟩
  have hr_avg : ∀ f : X → k, r (avgProjector T f) = r f := by
    intro f
    have hrT : ∀ χ : S, r (T χ f) = r f := by
      intro χ
      funext y
      rw [res, res, act χ f (i y), fiber y, map_one, Units.val_one, one_mul]
    change r (⅟(Fintype.card S : k) • ∑ χ : S, T χ f) = r f
    rw [map_smul, map_sum]
    simp_rw [hrT, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      invOf_mul_self, one_smul]
  let φ : ((V s ⊓ U) ⊓ W : Submodule k (X → k)) →ₗ[k] ((V s ⊓ U).map r) :=
    { toFun := fun f => ⟨r f.1, ⟨f.1, f.2.1, rfl⟩⟩
      map_add' := fun f g => Subtype.ext (map_add r f.1 g.1)
      map_smul' := fun c f => Subtype.ext (map_smul r c f.1) }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro f g hfg
      apply Subtype.ext
      have hdiff : r (f.1 - g.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hfg
      have h0 := hpart1 (f.1 - g.1) (Submodule.sub_mem _ f.2.1.1 g.2.1.1)
        (Submodule.sub_mem _ f.2.2 g.2.2) hdiff
      exact sub_eq_zero.mp h0
    · rintro ⟨y, ⟨f, hf, rfl⟩⟩
      exact ⟨⟨avgProjector T f, havg_mem f hf⟩, Subtype.ext (hr_avg f)⟩
  let e := LinearEquiv.ofBijective φ hφ_bij
  refine ⟨e, fun _ => rfl, fun f hf y hy => ?_⟩
  have heq : e ⟨avgProjector T f, havg_mem f hf⟩ = y := by
    apply Subtype.ext
    change r (avgProjector T f) = y.1
    rw [hr_avg f, hy]
  exact congrArg Subtype.val ((e.symm_apply_eq.mpr heq.symm))

end Liuxiv.SelfTwistRestriction
