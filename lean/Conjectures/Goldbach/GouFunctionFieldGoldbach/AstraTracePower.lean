import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIncD1
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Finite.BaseChange
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Monomial
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChange
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRetMod
import Mathlib.AlgebraicGeometry.PullbackCarrier

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_GWXMod2TruncatedSimplexExact
section
section





open scoped Classical


namespace GouGWXMod2TruncatedSimplexExact


noncomputable section


section SimplexComplex


variable {α : Type*} (S : Finset α)



abbrev SubsetsOfSize (j : ℕ) : Type _ :=
  { T : Finset α // T ∈ S.powersetCard j }



abbrev Cochain (j : ℕ) : Type _ :=
  SubsetsOfSize S j → ZMod 2



def aug : ZMod 2 →ₗ[ZMod 2] Cochain S 1 where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl




def diff (j : ℕ) : Cochain S j →ₗ[ZMod 2] Cochain S (j + 1) where
  toFun φ T :=
    ∑ x : T.1, φ ⟨T.1.erase x.1, by
      have hT := Finset.mem_powersetCard.mp T.2
      rw [Finset.mem_powersetCard]
      refine ⟨(Finset.erase_subset x.1 T.1).trans hT.1, ?_⟩
      rw [Finset.card_erase_of_mem x.2, hT.2]
      omega⟩
  map_add' φ ψ := by
    funext T
    simp [Finset.sum_add_distrib]
  map_smul' c φ := by
    funext T
    simp [Finset.mul_sum]



theorem diff_one_comp_aug (c : ZMod 2) :
    diff S 1 (aug S c) = 0 := by
  funext T
  change (∑ _x : T.1, c) = 0
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    (Finset.mem_powersetCard.mp T.2).2]
  change (2 : ℕ) • c = 0
  rw [nsmul_eq_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]



theorem diff_comp_diff (j : ℕ) (φ : Cochain S j) :
    diff S (j + 1) (diff S j φ) = 0 := by
  funext U
  have hU := Finset.mem_powersetCard.mp U.2
  change (∑ x : U.1, ∑ y : (U.1.erase x.1),
      φ ⟨(U.1.erase x.1).erase y.1, _⟩) = 0
  let f : α → α → ZMod 2 := fun x y =>
    if h : x ∈ U.1 ∧ y ∈ U.1 ∧ x ≠ y then
      φ ⟨(U.1.erase x).erase y, by
        rw [Finset.mem_powersetCard]
        refine ⟨((Finset.erase_subset y _).trans (Finset.erase_subset x _)).trans hU.1, ?_⟩
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
          Finset.card_erase_of_mem h.1, hU.2]
        omega⟩
    else 0
  have hsym : ∀ x y, f x y = f y x := by
    intro x y
    dsimp only [f]
    by_cases h : x ∈ U.1 ∧ y ∈ U.1 ∧ x ≠ y
    · have h' : y ∈ U.1 ∧ x ∈ U.1 ∧ y ≠ x := ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
      congr 1
      apply Subtype.ext
      exact Finset.erase_right_comm
    · have h' : ¬ (y ∈ U.1 ∧ x ∈ U.1 ∧ y ≠ x) := fun ⟨hy, hx, hne⟩ => h ⟨hx, hy, hne.symm⟩
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
  have hoff_eq : U.1.offDiag = U.1.biUnion (fun x => (U.1.erase x).map
      ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨x, hx, y, ⟨hxy.symm, hy⟩, rfl⟩
    · rintro ⟨x', hx', y', ⟨hy'x', hy'⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨hx', hy', hy'x'.symm⟩
  have hlhs : (∑ x : U.1, ∑ y : (U.1.erase x.1),
      φ ⟨(U.1.erase x.1).erase y.1, by
        rw [Finset.mem_powersetCard]
        refine ⟨((Finset.erase_subset y.1 _).trans (Finset.erase_subset x.1 _)).trans hU.1, ?_⟩
        rw [Finset.card_erase_of_mem y.2, Finset.card_erase_of_mem x.2, hU.2]
        omega⟩) =
      ∑ p ∈ U.1.offDiag, f p.1 p.2 := by
    rw [hoff_eq, Finset.sum_biUnion]
    · rw [← Finset.sum_coe_sort U.1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_map, ← Finset.sum_coe_sort (U.1.erase x.1)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : y.1 ≠ x.1 ∧ y.1 ∈ U.1 := Finset.mem_erase.mp y.2
      have hcond : x.1 ∈ U.1 ∧ y.1 ∈ U.1 ∧ x.1 ≠ y.1 := ⟨x.2, hy.2, hy.1.symm⟩
      change φ _ = f x.1 y.1
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hxy (congrArg Prod.fst heq).symm
  rw [hlhs]
  have hfiber : ∀ e ∈ U.1.powersetCard 2,
      (∑ p ∈ U.1.offDiag.filter (fun p => ({p.1, p.2} : Finset α) = e), f p.1 p.2) = 0 := by
    intro e he
    rw [Finset.mem_powersetCard] at he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he.2
    have ha : a ∈ U.1 := he.1 (by simp)
    have hb : b ∈ U.1 := he.1 (by simp)
    have hfilt : U.1.offDiag.filter (fun p => ({p.1, p.2} : Finset α) = {a, b}) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy, hxy⟩, heq⟩
        have hxab : x = a ∨ x = b := by
          have : x ∈ ({a, b} : Finset α) := heq ▸ (by simp)
          simpa using this
        have hyab : y = a ∨ y = b := by
          have : y ∈ ({a, b} : Finset α) := heq ▸ (by simp)
          simpa using this
        rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
        · exact (hxy rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hxy rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨ha, hb, hab⟩, rfl⟩
        · exact ⟨⟨hb, ha, hab.symm⟩, Finset.pair_comm _ _⟩
    rw [hfilt, Finset.sum_pair (by intro h; exact hab (congrArg Prod.fst h)), hsym b a]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    exact h2 _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : α × α => ({p.1, p.2} : Finset α))
    (t := U.1.powersetCard 2)]
  · exact Finset.sum_eq_zero hfiber
  · intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hp.2.2⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hp.1
    · exact hp.2.1




def homotopy {x₀ : α} (hx₀ : x₀ ∈ S) (j : ℕ) : Cochain S (j + 1) →ₗ[ZMod 2] Cochain S j where
  toFun φ T :=
    if hx : x₀ ∈ T.1 then 0
    else φ ⟨insert x₀ T.1, by
      have hT := Finset.mem_powersetCard.mp T.2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hx₀, hT.1⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hx, hT.2]⟩
  map_add' φ ψ := by
    funext T
    by_cases hx : x₀ ∈ T.1 <;> simp [hx]
  map_smul' c φ := by
    funext T
    by_cases hx : x₀ ∈ T.1 <;> simp [hx]



theorem homotopy_degree_one {x₀ : α} (hx₀ : x₀ ∈ S) (φ : Cochain S 1) :
    aug S (φ ⟨{x₀}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hx₀, Finset.card_singleton x₀⟩⟩) +
      homotopy S hx₀ 1 (diff S 1 φ) = φ := by
  funext T
  have hT := Finset.mem_powersetCard.mp T.2
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hT.2
  by_cases hxy : x₀ = y
  · subst hxy
    have hxT : x₀ ∈ T.1 := by rw [hy]; simp
    have hTeq : T = ⟨{x₀}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hx₀, Finset.card_singleton x₀⟩⟩ :=
      Subtype.ext hy
    simp only [Pi.add_apply, aug, homotopy, LinearMap.coe_mk, AddHom.coe_mk, hxT, ↓reduceDIte,
      (add_zero)]
    rw [hTeq]
  · have hxT : x₀ ∉ T.1 := by rw [hy]; simp [hxy]
    simp only [Pi.add_apply, aug, homotopy, diff, LinearMap.coe_mk, AddHom.coe_mk, hxT, ↓reduceDIte]
    have hins : insert x₀ T.1 = {x₀, y} := by rw [hy]
    have hx_mem : x₀ ∈ insert x₀ T.1 := Finset.mem_insert_self x₀ T.1
    have hy_mem : y ∈ insert x₀ T.1 := Finset.mem_insert_of_mem (by rw [hy]; simp)
    have huniv : (Finset.univ : Finset ↥(insert x₀ T.1)) =
        {⟨x₀, hx_mem⟩, ⟨y, hy_mem⟩} := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      rw [hins, Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz
    have hsum : (∑ x : ↥(insert x₀ T.1), φ ⟨(insert x₀ T.1).erase x.1, by
        rw [Finset.mem_powersetCard]
        refine ⟨(Finset.erase_subset x.1 _).trans (Finset.insert_subset_iff.mpr ⟨hx₀, hT.1⟩), ?_⟩
        rw [Finset.card_erase_of_mem x.2, Finset.card_insert_of_notMem hxT, hT.2]⟩) =
        φ T + φ ⟨{x₀}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hx₀, Finset.card_singleton x₀⟩⟩ := by
      rw [huniv, Finset.sum_pair (by intro h; exact hxy (congrArg Subtype.val h))]
      congr 1
      · congr 1
        exact Subtype.ext (Finset.erase_insert hxT)
      · congr 1
        apply Subtype.ext
        change (insert x₀ T.1).erase y = {x₀}
        rw [hins, Finset.pair_comm, Finset.erase_insert (by simp [Ne.symm hxy])]
    rw [hsum]
    have h2 : ∀ a b : ZMod 2, a + (b + a) = b := by decide
    exact h2 _ _



theorem homotopy_degree_succ {x₀ : α} (hx₀ : x₀ ∈ S) (j : ℕ) (φ : Cochain S (j + 1)) :
    diff S j (homotopy S hx₀ j φ) + homotopy S hx₀ (j + 1) (diff S (j + 1) φ) = φ := by
  funext T
  have hT := Finset.mem_powersetCard.mp T.2
  by_cases hxT : x₀ ∈ T.1
  · simp only [Pi.add_apply, homotopy, diff, LinearMap.coe_mk, AddHom.coe_mk, hxT, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single ⟨x₀, hxT⟩]
    · have hnot : x₀ ∉ T.1.erase x₀ := Finset.notMem_erase x₀ T.1
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      exact Finset.insert_erase hxT
    · intro x _ hne
      have hne' : x.1 ≠ x₀ := fun h => hne (Subtype.ext h)
      have hmem : x₀ ∈ T.1.erase x.1 := Finset.mem_erase.mpr ⟨hne'.symm, hxT⟩
      simp only [hmem, ↓reduceDIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [Pi.add_apply, homotopy, diff, LinearMap.coe_mk, AddHom.coe_mk, hxT, ↓reduceDIte]
    have hx_mem : x₀ ∈ insert x₀ T.1 := Finset.mem_insert_self x₀ T.1
    have hsplit : (∑ x : ↥(insert x₀ T.1), φ ⟨(insert x₀ T.1).erase x.1, by
        rw [Finset.mem_powersetCard]
        refine ⟨(Finset.erase_subset x.1 _).trans (Finset.insert_subset_iff.mpr ⟨hx₀, hT.1⟩), ?_⟩
        rw [Finset.card_erase_of_mem x.2, Finset.card_insert_of_notMem hxT, hT.2]
        omega⟩) =
        φ T + ∑ x : T.1, φ ⟨insert x₀ (T.1.erase x.1), by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hx₀, (Finset.erase_subset x.1 T.1).trans hT.1⟩, ?_⟩
          rw [Finset.card_insert_of_notMem (fun h => hxT (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem x.2, hT.2]
          omega⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨x₀, hx_mem⟩)]
      congr 1
      · congr 1; apply Subtype.ext; exact Finset.erase_insert hxT
      · refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
          (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : ↥T.1 → α) h)
        · intro y _
          have hne : y.1 ≠ x₀ := fun h => hxT (h ▸ y.2)
          refine ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
            Finset.mem_erase.mpr ⟨fun h => hne (congrArg Subtype.val h), Finset.mem_univ _⟩,
            Subtype.ext rfl⟩
        · intro x hx
          have hne : x.1 ≠ x₀ := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
          congr 1
          apply Subtype.ext
          exact Finset.erase_insert_of_ne hne.symm
    have hfirst : (∑ x : T.1, if h : x₀ ∈ T.1.erase x.1 then (0 : ZMod 2) else
        φ ⟨insert x₀ (T.1.erase x.1), by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hx₀, (Finset.erase_subset x.1 T.1).trans hT.1⟩, ?_⟩
          rw [Finset.card_insert_of_notMem h, Finset.card_erase_of_mem x.2, hT.2]
          omega⟩) =
        ∑ x : T.1, φ ⟨insert x₀ (T.1.erase x.1), by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hx₀, (Finset.erase_subset x.1 T.1).trans hT.1⟩, ?_⟩
          rw [Finset.card_insert_of_notMem (fun h => hxT (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem x.2, hT.2]
          omega⟩ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hnot : x₀ ∉ T.1.erase x.1 := fun h => hxT (Finset.mem_of_mem_erase h)
      simp only [hnot, ↓reduceDIte]
    rw [hfirst, hsplit]
    have h2 : ∀ a b : ZMod 2, a + (b + a) = b := by decide
    exact h2 _ _



theorem aug_injective (hS : S.Nonempty) : Function.Injective (aug S) := by
  obtain ⟨x₀, hx₀⟩ := hS
  intro c₁ c₂ h
  exact congrFun h ⟨{x₀}, Finset.mem_powersetCard.mpr
    ⟨Finset.singleton_subset_iff.mpr hx₀, Finset.card_singleton x₀⟩⟩



theorem exact_at_degree_zero (hS : S.Nonempty) (φ : Cochain S 1) (hφ : diff S 1 φ = 0) :
    ∃ c : ZMod 2, aug S c = φ := by
  obtain ⟨x₀, hx₀⟩ := hS
  refine ⟨φ ⟨{x₀}, Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hx₀,
    Finset.card_singleton x₀⟩⟩, ?_⟩
  have h := homotopy_degree_one S hx₀ φ
  rw [hφ, map_zero, add_zero] at h
  exact h



theorem exact_at_degree_succ (hS : S.Nonempty) (j : ℕ) (φ : Cochain S (j + 1))
    (hφ : diff S (j + 1) φ = 0) :
    ∃ ψ : Cochain S j, diff S j ψ = φ := by
  obtain ⟨x₀, hx₀⟩ := hS
  refine ⟨homotopy S hx₀ j φ, ?_⟩
  have h := homotopy_degree_succ S hx₀ j φ
  rw [hφ, map_zero, add_zero] at h
  exact h






theorem top_diff_surjective_of_card_le (hS : S.Nonempty) {j : ℕ} (hcard : S.card ≤ j + 1)
    (φ : Cochain S (j + 1)) :
    ∃ ψ : Cochain S j, diff S j ψ = φ := by
  have hzero : diff S (j + 1) φ = 0 := by
    funext U
    have hU := Finset.mem_powersetCard.mp U.2
    have hle : U.1.card ≤ S.card := Finset.card_le_card hU.1
    omega
  exact exact_at_degree_succ S hS j φ hzero


end SimplexComplex


end


end GouGWXMod2TruncatedSimplexExact
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_GWXOnePointSheafComplex
section
section





open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointD1Stalk GouGWXOnePointD1FactorAndDescent GouGWXMod2TruncatedSimplexExact
open scoped Etale MonoidalCategory


namespace GouGWXOnePointSheafComplex


noncomputable section


universe u


private lemma isIso_stalk_ε_comp_stalkRestrict {Λ : Type (u + 1)} [CommRing Λ]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (u : Scheme.Hom.GeometricFiber f y) :
    IsIso ((pointSmallEtale y).sheafFiber.map (Functor.LaxMonoidal.ε (f)_*[ModuleCat.{u + 1} Λ]) ≫
      Etale.stalkRestrict (ModuleCat.{u + 1} Λ) f y u (𝟙_ _)) := by
  rcases u with ⟨u, rfl⟩
  exact Etale.isIso_sheafFiber_map_ε_comp_stalkRestrict f u


private lemma preservesKernel_iso_hom_comp_ι {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {X Y : C} (g : X ⟶ Y) [HasKernel g] [HasKernel (F.map g)] [PreservesLimit (parallelPair g 0) F] :
    (PreservesKernel.iso F g).hom ≫ kernel.ι (F.map g) = F.map (kernel.ι g) := by
  simp [PreservesKernel.iso]





section StalkwiseToSheaf


variable {Y : Scheme.{u}} {Λ : Type (u + 1)} [CommRing Λ]



lemma isZero_of_isZero_uliftSheafFiber
    (H : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (hH : ∀ x : Y, IsZero (((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj H)) :
    IsZero H := by
  have hiso0 : IsIso (0 : H ⟶ H) := by
    refine Scheme.isIso_of_isIso_sheafFiber_map (0 : H ⟶ H) fun x ↦ ?_
    have hid : ((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)).map (0 : H ⟶ H) =
        𝟙 (((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj H) := by
      rw [Functor.map_zero, (IsZero.iff_id_eq_zero _).mp (hH x)]
    rw [hid]
    infer_instance
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 H = (0 : H ⟶ H) ≫ inv (0 : H ⟶ H) := (IsIso.hom_inv_id (0 : H ⟶ H)).symm
    _ = 0 := Limits.zero_comp



lemma eq_zero_of_uliftSheafFiber_map_eq_zero
    {F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (f : F ⟶ G)
    (hf : ∀ x : Y,
      ((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)).map f = 0) :
    f = 0 := by
  have hiso : IsIso (kernel.ι f) := by
    refine Scheme.isIso_of_isIso_sheafFiber_map (kernel.ι f) fun x ↦ ?_
    let fib := (Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)
    have hcomp : (PreservesKernel.iso fib f).hom ≫ kernel.ι (fib.map f) = fib.map (kernel.ι f) :=
      preservesKernel_iso_hom_comp_ι fib f
    have hker : IsIso (kernel.ι (fib.map f)) := by
      refine ⟨⟨kernel.lift (fib.map f) (𝟙 _) (by rw [Category.id_comp]; exact hf x), ?_, ?_⟩⟩
      · apply equalizer.hom_ext; simp
      · simp
    rw [← hcomp]
    infer_instance
  calc f = 𝟙 F ≫ f := (Category.id_comp f).symm
    _ = (inv (kernel.ι f) ≫ kernel.ι f) ≫ f := by rw [IsIso.inv_hom_id]
    _ = inv (kernel.ι f) ≫ (kernel.ι f ≫ f) := Category.assoc _ _ _
    _ = inv (kernel.ι f) ≫ 0 := by rw [kernel.condition]
    _ = 0 := Limits.comp_zero




lemma mono_of_mono_uliftSheafFiber
    {F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (f : F ⟶ G)
    (hf : ∀ x : Y,
      Mono (((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)).map f)) :
    Mono f := by
  have hker0 : IsZero (kernel f) := by
    refine isZero_of_isZero_uliftSheafFiber (kernel f) fun x ↦ ?_
    let fib := (Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)
    have _ : Mono (fib.map f) := hf x
    have hzeroK : IsZero (kernel (fib.map f)) :=
      (IsZero.iff_id_eq_zero _).mpr (by
        rw [← cancel_mono (kernel.ι (fib.map f)), Category.id_comp, Limits.zero_comp,
          ← cancel_mono (fib.map f), kernel.condition, Limits.zero_comp])
    exact hzeroK.of_iso (PreservesKernel.iso fib f)
  have hki0 : kernel.ι f = 0 := hker0.eq_of_src _ _
  exact Preadditive.mono_of_kernel_zero hki0




lemma epi_of_epi_uliftSheafFiber
    {F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (f : F ⟶ G)
    (hf : ∀ x : Y,
      Epi (((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)).map f)) :
    Epi f := by
  have hcoker0 : IsZero (cokernel f) := by
    refine isZero_of_isZero_uliftSheafFiber (cokernel f) fun x ↦ ?_
    let fib := (Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)
    have _ : Epi (fib.map f) := hf x
    have hzeroC : IsZero (cokernel (fib.map f)) :=
      (IsZero.iff_id_eq_zero _).mpr (by
        rw [← cancel_epi (cokernel.π (fib.map f)), Category.comp_id, Limits.comp_zero,
          ← cancel_epi (fib.map f), cokernel.condition, Limits.comp_zero])
    exact hzeroC.of_iso (PreservesCokernel.iso fib f)
  have hcp0 : cokernel.π f = 0 := hcoker0.eq_of_tgt _ _
  exact Preadditive.epi_of_cokernel_zero hcp0




theorem shortComplex_exact_of_stalkwise_exact
    (S : ShortComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (hS : ∀ x : Y,
      (S.map ((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ))).Exact) :
    S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine isZero_of_isZero_uliftSheafFiber S.homology fun x ↦ ?_
  let fib := (Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ)
  have hzero : IsZero (S.map fib).homology :=
    (ShortComplex.exact_iff_isZero_homology (S.map fib)).mp (hS x)
  exact hzero.of_iso (S.mapHomologyIso fib).symm


end StalkwiseToSheaf





section GeneralFiniteGDescent


variable {U I : Scheme.{u}} {Λ : Type (u + 1)} [CommRing Λ]





def gDiffMap (ϖ : U ⟶ I) [IsFinite ϖ] {G : Type} [Fintype G]
    (σ : G → (U ⟶ U)) [∀ g, IsFinite (σ g)] (hσ : ∀ g, σ g ≫ ϖ = ϖ) :
    (ϖ)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _) ⟶
      ∏ᶜ (fun _ : G ↦ (ϖ)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _)) :=
  Pi.lift fun g ↦
    𝟙 ((ϖ)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _)) -
      Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g)


lemma ε_comp_gDiffMap_eq_zero (ϖ : U ⟶ I) [IsFinite ϖ] {G : Type} [Fintype G]
    (σ : G → (U ⟶ U)) [∀ g, IsFinite (σ g)] (hσ : ∀ g, σ g ≫ ϖ = ϖ) :
    Functor.LaxMonoidal.ε (ϖ)_*[ModuleCat.{u + 1} Λ] ≫
      gDiffMap (Λ := Λ) ϖ σ hσ = 0 := by
  apply Pi.hom_ext
  intro g
  simp only [gDiffMap, Category.assoc, Pi.lift_comp_π, Limits.zero_comp]
  exact ε_comp_sub_involution_eq_zero (Λ := Λ) ϖ (σ g) (hσ g)






def isLimit_kernelFork_GInvariants
    (ϖ : U ⟶ I) [IsFinite ϖ] {G : Type} [Fintype G]
    (σ : G → (U ⟶ U)) [∀ g, IsFinite (σ g)] (hσ : ∀ g, σ g ≫ ϖ = ϖ)
    (hNonempty : ∀ x : I, Nonempty (Scheme.Hom.GeometricFiber ϖ (I.algClosurePoint x)))
    (hTrans : ∀ (x : I) (u₁ u₂ : Scheme.Hom.GeometricFiber ϖ (I.algClosurePoint x)),
      ∃ g : G, u₂.1 = u₁.1 ≫ σ g) :
    IsLimit (KernelFork.ofι (Functor.LaxMonoidal.ε (ϖ)_*[ModuleCat.{u + 1} Λ])
      (ε_comp_gDiffMap_eq_zero (Λ := Λ) ϖ σ hσ)) := by
  let A := ModuleCat.{u + 1} Λ
  let εϖ := Functor.LaxMonoidal.ε (ϖ)_*[A]
  let diffG := gDiffMap (Λ := Λ) ϖ σ hσ
  let h0 := ε_comp_gDiffMap_eq_zero (Λ := Λ) ϖ σ hσ
  refine isLimit_kernelFork_of_isIso_uliftSheafFiber_lift εϖ diffG h0 fun x ↦ ?_
  let y := I.algClosurePoint x
  let F := ((pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := A)
  have : PreservesFiniteLimits F := inferInstance
  have e_iso := ((pointSmallEtale y).uliftSheafFiberIso.{u + 1} A)
  obtain ⟨u₀⟩ := hNonempty x
  let θ₀ : (pointSmallEtale y).sheafFiber.obj (𝟙_ _) ⟶ (pointSmallEtale u₀.1).sheafFiber.obj (𝟙_ _) :=
    (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _)
  have : IsIso θ₀ := isIso_stalk_ε_comp_stalkRestrict ϖ y u₀
  let proj : F.obj (kernel diffG) ⟶ F.obj (𝟙_ _) :=
    F.map (kernel.ι diffG) ≫ (e_iso.app _).hom ≫
      Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) ≫ inv θ₀ ≫ (e_iso.app _).inv
  change IsIso (F.map (kernel.lift diffG εϖ h0))
  refine ⟨⟨proj, ?_, ?_⟩⟩
  · dsimp [proj]
    rw [← Category.assoc, ← F.map_comp, kernel.lift_ι,
      e_iso.hom.naturality_assoc εϖ]
    have hθ₀ : (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) = θ₀ := rfl
    rw [← Category.assoc ((pointSmallEtale y).sheafFiber.map εϖ), hθ₀,
      IsIso.hom_inv_id_assoc, e_iso.hom_inv_id_app _]
  · have : Mono (F.map (kernel.ι diffG)) := by
      have he : (PreservesKernel.iso F diffG).hom ≫ kernel.ι (F.map diffG) =
          F.map (kernel.ι diffG) := preservesKernel_iso_hom_comp_ι F diffG
      rw [← he]; infer_instance
    rw [← cancel_mono (F.map (kernel.ι diffG)), Category.id_comp, Category.assoc,
      ← F.map_comp, kernel.lift_ι]
    rw [← cancel_mono ((e_iso.app ((ϖ)_*[A].obj (𝟙_ _))).hom),
      ← cancel_mono ((Etale.stalkIsoPi A ϖ y (𝟙_ _)).hom)]
    apply Pi.hom_ext
    intro u
    simp only [Category.assoc, Etale.stalkIsoPi_hom, Pi.lift_comp_π]
    obtain ⟨g, huσ⟩ := hTrans x u₀ u
    let diffg := 𝟙 ((ϖ)_*[A].obj (𝟙_ _)) - Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g)
    have hk_g : kernel.ι diffG ≫ diffg = 0 := by
      have hπ : diffG ≫ Pi.π (fun _ : G ↦ (ϖ)_*[A].obj (𝟙_ _)) g = diffg := Pi.lift_comp_π _ g
      rw [← hπ, ← Category.assoc, kernel.condition, Limits.zero_comp]
    have hdiff0 : F.map (kernel.ι diffG) ≫ (e_iso.app _).hom ≫
        (pointSmallEtale y).sheafFiber.map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g)) =
        F.map (kernel.ι diffG) ≫ (e_iso.app _).hom := by
      have hk0 : F.map (kernel.ι diffG) ≫ F.map diffg = 0 := by
        rw [← F.map_comp, hk_g, F.map_zero]
      have hnat : F.map diffg ≫ (e_iso.app _).hom =
          (e_iso.app _).hom ≫ (pointSmallEtale y).sheafFiber.map diffg :=
        e_iso.hom.naturality diffg
      have hadd : (pointSmallEtale y).sheafFiber.map diffg =
          𝟙 _ - (pointSmallEtale y).sheafFiber.map
            (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g)) := by
        let α₁ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft
          (𝟙 (((ϖ)_*[A].obj (𝟙_ _)).obj))
        let α₂ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft
          (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g)).hom
        have hwhisk : (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft diffg.hom =
            α₁ - α₂ := by ext j; rfl
        have hcolim : colimMap (α₁ - α₂) = colimMap α₁ - colimMap α₂ :=
          colimit.hom_ext fun j ↦ by
            rw [Preadditive.comp_sub, ι_colimMap, ι_colimMap, ι_colimMap]
            exact Preadditive.sub_comp _ _ _
        have h1 : colimMap α₁ = 𝟙 _ := colimit.hom_ext fun j ↦ by simp [α₁]
        exact ((congrArg colimMap hwhisk).trans hcolim).trans (by rw [h1]; rfl)
      have hsub0 : F.map (kernel.ι diffG) ≫ (e_iso.app _).hom -
          F.map (kernel.ι diffG) ≫ (e_iso.app _).hom ≫
            (pointSmallEtale y).sheafFiber.map
              (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g)) = 0 := by
        calc F.map (kernel.ι diffG) ≫ (e_iso.app _).hom -
              F.map (kernel.ι diffG) ≫ (e_iso.app _).hom ≫
                (pointSmallEtale y).sheafFiber.map
                  (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g))
            = F.map (kernel.ι diffG) ≫ (e_iso.app _).hom ≫
                (𝟙 _ - (pointSmallEtale y).sheafFiber.map
                  (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g))) := by
              rw [Preadditive.comp_sub, Category.comp_id, Preadditive.comp_sub]
          _ = F.map (kernel.ι diffG) ≫ (e_iso.app _).hom ≫
                (pointSmallEtale y).sheafFiber.map diffg := by rw [← hadd]
          _ = F.map (kernel.ι diffG) ≫ F.map diffg ≫ (e_iso.app _).hom := by rw [← hnat]
          _ = 0 := by rw [← Category.assoc, hk0, Limits.zero_comp]
      exact (sub_eq_zero.mp hsub0).symm
    have hEnd := Etale.sheafFiber_map_lowerStarConstantSheafEndOfOver_stalkRestrict
      (Λ := Λ) ϖ (σ g) (hσ g) y u₀
    have hu_eq : (⟨u₀.1 ≫ σ g, by rw [Category.assoc, hσ g, u₀.2]⟩ : Scheme.Hom.GeometricFiber ϖ y) = u :=
      Subtype.ext huσ.symm
    have hθ : (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) =
        (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u (𝟙_ _) ≫
          (pointSmallEtale u.1).sheafFiber.map (Functor.LaxMonoidal.ε (σ g)_*[A]) ≫
            Etale.stalkRestrict A (σ g) u.1 ⟨u₀.1, huσ.symm⟩ (𝟙_ _) := by
      have hcomp_ε := ε_comp_sub_involution_eq_zero (Λ := Λ) ϖ (σ g) (hσ g)
      have hε_eq : εϖ ≫ Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g) = εϖ := by
        rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hcomp_ε
        exact hcomp_ε.symm
      calc (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _)
          = (pointSmallEtale y).sheafFiber.map
              (εϖ ≫ Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g)) ≫
              Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) := by rw [hε_eq]
        _ = (pointSmallEtale y).sheafFiber.map εϖ ≫
              (pointSmallEtale y).sheafFiber.map
                (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g)) ≫
              Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) := by rw [Functor.map_comp, Category.assoc]
        _ = (pointSmallEtale y).sheafFiber.map εϖ ≫
              Etale.stalkRestrict A ϖ y ⟨u₀.1 ≫ σ g, by rw [Category.assoc, hσ g, u₀.2]⟩ (𝟙_ _) ≫
              (pointSmallEtale (u₀.1 ≫ σ g)).sheafFiber.map (Functor.LaxMonoidal.ε (σ g)_*[A]) ≫
              Etale.stalkRestrict A (σ g) (u₀.1 ≫ σ g) ⟨u₀.1, rfl⟩ (𝟙_ _) := by rw [hEnd]
        _ = _ := by
            cases hu_eq
            rfl
    let τ : (pointSmallEtale u.1).sheafFiber.obj (𝟙_ _) ⟶
        (pointSmallEtale u₀.1).sheafFiber.obj (𝟙_ _) :=
      (pointSmallEtale u.1).sheafFiber.map (Functor.LaxMonoidal.ε (σ g)_*[A]) ≫
        Etale.stalkRestrict A (σ g) u.1 ⟨u₀.1, huσ.symm⟩ (𝟙_ _)
    have : IsIso τ := isIso_stalk_ε_comp_stalkRestrict (σ g) u.1 ⟨u₀.1, huσ.symm⟩
    rw [← cancel_mono τ]
    dsimp [proj]
    simp only [Category.assoc]
    rw [e_iso.hom.naturality_assoc εϖ, e_iso.inv_hom_id_app_assoc]
    have hθ' : (pointSmallEtale y).sheafFiber.map εϖ ≫
        Etale.stalkRestrict A ϖ y u (𝟙_ _) ≫ τ = θ₀ := hθ.symm
    rw [hθ', IsIso.inv_hom_id, Category.comp_id]
    have hEnd' : (pointSmallEtale y).sheafFiber.map
        (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σ g) (hσ g)) ≫
        Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) =
        Etale.stalkRestrict A ϖ y u (𝟙_ _) ≫ τ := by
      cases hu_eq
      exact hEnd
    rw [← hEnd']
    exact (congrArg (· ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _)) hdiff0).symm


end GeneralFiniteGDescent





section MultiDiagonalKernel


variable {U P : Scheme.{u}} {Λ : Type (u + 1)} [CommRing Λ]



def multiDiagMap {E : Type} [Fintype E] {Z : E → Scheme.{u}}
    (Δ : ∀ e : E, Z e ⟶ P) [∀ e, IsFinite (Δ e)] :
    (𝟙_ (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) ⟶
      ∏ᶜ (fun e : E ↦ (Δ e)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _)) :=
  Pi.lift fun e ↦ Functor.LaxMonoidal.ε (Δ e)_*[ModuleCat.{u + 1} Λ]


lemma openImmersionCounit_comp_multiDiagMap_eq_zero
    (j : U ⟶ P) [IsOpenImmersion j]
    {E : Type} [Fintype E] {Z : E → Scheme.{u}}
    (Δ : ∀ e : E, Z e ⟶ P) [∀ e, IsFinite (Δ e)]
    (hdisj : ∀ e : E, Disjoint (Set.range j.base) (Set.range (Δ e).base)) :
    (Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app (𝟙_ _) ≫
      multiDiagMap (Λ := Λ) Δ = 0 := by
  apply Pi.hom_ext
  intro e
  simp only [multiDiagMap, Category.assoc, Pi.lift_comp_π, Limits.zero_comp]
  exact openImmersionCounit_comp_ε_eq_zero (Λ := Λ) j (Δ e) (hdisj e)





def isLimit_kernelFork_openImmersionCounit_multi
    (j : U ⟶ P) [IsOpenImmersion j]
    {E : Type} [Fintype E] {Z : E → Scheme.{u}}
    (Δ : ∀ e : E, Z e ⟶ P) [∀ e, IsFinite (Δ e)]
    (hdisj : ∀ e : E, Disjoint (Set.range j.base) (Set.range (Δ e).base))
    (hLift : ∀ x : P, (P.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉ Set.range j.base →
      ∃ (e : E) (t : Spec (.of (AlgebraicClosure (P.residueField x))) ⟶ Z e),
        t ≫ Δ e = P.algClosurePoint x) :
    IsLimit (KernelFork.ofι
      ((Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        (𝟙_ (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))))
      (openImmersionCounit_comp_multiDiagMap_eq_zero (Λ := Λ) j Δ hdisj)) := by
  let A := ModuleCat.{u + 1} Λ
  let ι := (Etale.openImmersionLowerShriekUpperStarAdjunction A j).counit.app (𝟙_ _)
  let εAll := multiDiagMap (Λ := Λ) Δ
  let h0 := openImmersionCounit_comp_multiDiagMap_eq_zero (Λ := Λ) j Δ hdisj
  refine isLimit_kernelFork_of_isIso_uliftSheafFiber_lift ι εAll h0 fun x ↦ ?_
  let s := P.algClosurePoint x
  let F := ((pointSmallEtale s).ulift.{u + 1}).sheafFiber (A := A)
  have : PreservesFiniteLimits F := inferInstance
  by_cases hs : s.base (IsLocalRing.closedPoint _) ∈ Set.range j.base
  ·                                                                                  
    have hIso_jι : IsIso ((j)^*[A].map ι) := by
      have htri := (Etale.openImmersionLowerShriekUpperStarAdjunction A j).right_triangle_components
        (Y := (𝟙_ (Sheaf P.smallEtaleTopology A)))
      have : IsIso ((Etale.openImmersionLowerShriekUpperStarAdjunction A j).unit.app _ ≫
          (j)^*[A].map ι) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_left
        ((Etale.openImmersionLowerShriekUpperStarAdjunction A j).unit.app _) ((j)^*[A].map ι)
    have hIso_Fι : IsIso (F.map ι) := by
      let t := IsOpenImmersion.lift j s (Scheme.range_base_subset_of_closedPoint_mem s hs)
      have ht : t ≫ j = s := IsOpenImmersion.lift_fac j s _
      have h := Etale.isIso_uliftSheafFiber_comp_map_of_isIso_upperStar_map A j ι hIso_jι t
      rwa [ht] at h
    have hZero_each : ∀ e : E, IsZero (F.obj ((Δ e)_*[A].obj (𝟙_ _))) := by
      intro e
      have hEmpty : IsEmpty (Scheme.Hom.GeometricFiber (Δ e) s) := by
        refine ⟨fun t ↦ ?_⟩
        have hmem : s.base (IsLocalRing.closedPoint _) ∈ Set.range (Δ e).base := by
          refine ⟨t.1.base (IsLocalRing.closedPoint _), ?_⟩
          exact congrArg (fun f : Spec _ ⟶ P ↦ f.base (IsLocalRing.closedPoint _)) t.2
        exact Set.disjoint_left.mp (hdisj e) hs hmem
      have e₁ : F.obj ((Δ e)_*[A].obj (𝟙_ _)) ≅ (pointSmallEtale s).sheafFiber.obj ((Δ e)_*[A].obj (𝟙_ _)) :=
        ((pointSmallEtale s).uliftSheafFiberIso.{u + 1} A).app _
      have e₂ := Etale.stalkIsoPi A (Δ e) s (𝟙_ _)
      have hZeroPi : IsZero (∏ᶜ fun t : Scheme.Hom.GeometricFiber (Δ e) s ↦
          (pointSmallEtale t.1).sheafFiber.obj (𝟙_ (Sheaf (Z e).smallEtaleTopology A))) :=
        (IsZero.iff_id_eq_zero _).mpr (by apply Pi.hom_ext; intro t; exact hEmpty.elim t)
      exact hZeroPi.of_iso (e₁ ≪≫ e₂)
    have hZero_all : IsZero (F.obj (∏ᶜ fun e : E ↦ (Δ e)_*[A].obj (𝟙_ _))) := by
      have ePi := PreservesProduct.iso F (fun e : E ↦ (Δ e)_*[A].obj (𝟙_ _))
      have hZeroPi : IsZero (∏ᶜ fun e : E ↦ F.obj ((Δ e)_*[A].obj (𝟙_ _))) :=
        (IsZero.iff_id_eq_zero _).mpr (by
          apply Pi.hom_ext; intro e
          exact (hZero_each e).eq_of_tgt _ _)
      exact hZeroPi.of_iso ePi
    have hZero_Fε : F.map εAll = 0 := hZero_all.eq_of_tgt _ _
    have hIso_ki : IsIso (F.map (kernel.ι εAll)) := by
      have hIso_k : IsIso (kernel.ι (F.map εAll)) := by
        refine ⟨⟨kernel.lift (F.map εAll) (𝟙 _) (by simp [hZero_Fε]), ?_, ?_⟩⟩
        · apply equalizer.hom_ext; simp
        · simp
      have he : (PreservesKernel.iso F εAll).hom ≫ kernel.ι (F.map εAll) = F.map (kernel.ι εAll) :=
        preservesKernel_iso_hom_comp_ι F εAll
      rw [← he]; infer_instance
    have hcomp : IsIso (F.map (kernel.lift εAll ι h0) ≫ F.map (kernel.ι εAll)) := by
      rw [← F.map_comp, kernel.lift_ι]; exact hIso_Fι
    exact IsIso.of_isIso_comp_right (F.map (kernel.lift εAll ι h0)) (F.map (kernel.ι εAll))
  ·                                                                                          

    have hZero_src : IsZero (F.obj ((j)_!open[A].obj ((j)^*[A].obj (𝟙_ _)))) :=
      Etale.isZero_uliftSheafFiber_openImmersionLowerShriek_obj A j s hs _
    obtain ⟨e, t₀, ht₀⟩ := hLift x hs
    have hMono_Fε : Mono (F.map εAll) := by
      have e_iso := (pointSmallEtale s).uliftSheafFiberIso.{u + 1} A
      have hπ : εAll ≫ Pi.π (fun e' : E ↦ (Δ e')_*[A].obj (𝟙_ _)) e =
          Functor.LaxMonoidal.ε (Δ e)_*[A] := Pi.lift_comp_π _ e
      have hIso_comp : IsIso (F.map εAll ≫ F.map (Pi.π (fun e' : E ↦ (Δ e')_*[A].obj (𝟙_ _)) e) ≫
          (e_iso.app _).hom ≫ Etale.stalkRestrict A (Δ e) s ⟨t₀, ht₀⟩ (𝟙_ _)) := by
        rw [← Category.assoc (F.map εAll), ← F.map_comp, hπ]
        dsimp only [F]
        change IsIso ((pointSmallEtale s).ulift.sheafFiber.map (Functor.LaxMonoidal.ε (Δ e)_*[A]) ≫
          e_iso.hom.app _ ≫ Etale.stalkRestrict A (Δ e) s ⟨t₀, ht₀⟩ (𝟙_ _))
        rw [e_iso.hom.naturality_assoc (Functor.LaxMonoidal.ε (Δ e)_*[A])]
        have : IsIso ((pointSmallEtale s).sheafFiber.map (Functor.LaxMonoidal.ε (Δ e)_*[A]) ≫
            Etale.stalkRestrict A (Δ e) s ⟨t₀, ht₀⟩ (𝟙_ _)) :=
          isIso_stalk_ε_comp_stalkRestrict (Λ := Λ) (Δ e) s ⟨t₀, ht₀⟩
        infer_instance
      exact mono_of_mono (F.map εAll)
        (F.map (Pi.π (fun e' : E ↦ (Δ e')_*[A].obj (𝟙_ _)) e) ≫
          (e_iso.app _).hom ≫ Etale.stalkRestrict A (Δ e) s ⟨t₀, ht₀⟩ (𝟙_ _))
    have hZero_tgt : IsZero (F.obj (kernel εAll)) := by
      have hZeroK : IsZero (kernel (F.map εAll)) :=
        (IsZero.iff_id_eq_zero _).mpr (by
          rw [← cancel_mono (kernel.ι (F.map εAll)), Category.id_comp, Limits.zero_comp,
            ← cancel_mono (F.map εAll), kernel.condition, Limits.zero_comp])
      exact hZeroK.of_iso (PreservesKernel.iso F εAll)
    exact ⟨⟨0, hZero_src.eq_of_src _ _, hZero_tgt.eq_of_src _ _⟩⟩


end MultiDiagonalKernel





section GeneralUnorderedDj


variable {Y Pj Psucc Usucc Isucc PbarSucc : Scheme.{u}}
variable {Λ : Type (u + 1)} [CommRing Λ]




def orderedDj {j : ℕ}
    {Fj : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (qj : Pj ⟶ Y) [IsFinite qj]
    (qsucc : Psucc ⟶ Y) [IsFinite qsucc]
    (pullback_j : Fj ⟶ (qj)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _))
    (π : Fin (j + 1) → (Psucc ⟶ Pj)) [∀ i, IsFinite (π i)]
    (hπ : ∀ i, π i ≫ qj = qsucc) :
    Fj ⟶ (qsucc)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _) :=
  ∑ i : Fin (j + 1),
    pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj qsucc (π i) (hπ i)












def unorderedDj {j : ℕ}
    {Fj : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (qj : Pj ⟶ Y) [IsFinite qj]
    (qsucc : Psucc ⟶ Y) [IsFinite qsucc]
    (pullback_j : Fj ⟶ (qj)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _))
    (π : Fin (j + 1) → (Psucc ⟶ Pj)) [∀ i, IsFinite (π i)]
    (hπ : ∀ i, π i ≫ qj = qsucc)
    {Z : {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2} → Scheme.{u}}
    (Δ : ∀ e, Z e ⟶ Psucc) [∀ e, IsFinite (Δ e)]
    (hΔ_pair : ∀ e, Δ e ≫ π e.1.1 = Δ e ≫ π e.1.2)
    (hΔ_other : ∀ e (i : Fin (j + 1)), i ≠ e.1.1 → i ≠ e.1.2 →
      pullback_j ≫
        lowerStarConstantSheafPullback (Λ := Λ) qj (Δ e ≫ qsucc) (Δ e ≫ π i)
          (by rw [Category.assoc, hπ i]) = 0)
    (jU : Usucc ⟶ Psucc) [IsOpenImmersion jU]
    (ϖ : Usucc ⟶ Isucc) [IsFinite ϖ]
    (ϖbar : Psucc ⟶ PbarSucc) [IsFinite ϖbar]
    (jI : Isucc ⟶ PbarSucc) [IsOpenImmersion jI]
    (qbar : PbarSucc ⟶ Y) [IsFinite qbar]
    (hpb : IsPullback jU ϖ ϖbar jI)
    (hqbar : ϖbar ≫ qbar = qsucc)
    (σU : Equiv.Perm (Fin (j + 1)) → (Usucc ⟶ Usucc)) [∀ g, IsFinite (σU g)]
    (hσU : ∀ g, σU g ≫ ϖ = ϖ)
    (σP : Equiv.Perm (Fin (j + 1)) → (Psucc ⟶ Psucc)) [∀ g, IsFinite (σP g)]
    (hσP : ∀ g, σP g ≫ ϖbar = ϖbar)
    (hσj : ∀ g, σU g ≫ jU = jU ≫ σP g)
    (hσπ : ∀ g i, σP g ≫ π i = π (g i))
    (hdisj : ∀ e, Disjoint (Set.range jU.base) (Set.range (Δ e).base))
    (hLift : ∀ x : Psucc, (Psucc.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉ Set.range jU.base →
      ∃ (e : {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2})
        (t : Spec (.of (AlgebraicClosure (Psucc.residueField x))) ⟶ Z e),
        t ≫ Δ e = Psucc.algClosurePoint x)
    (hNonempty : ∀ x : Isucc, Nonempty (Scheme.Hom.GeometricFiber ϖ (Isucc.algClosurePoint x)))
    (hTrans : ∀ (x : Isucc) (u₁ u₂ : Scheme.Hom.GeometricFiber ϖ (Isucc.algClosurePoint x)),
      ∃ g : Equiv.Perm (Fin (j + 1)), u₂.1 = u₁.1 ≫ σU g)
    (h2 : (2 : Λ) = 0) :
    Fj ⟶ (qbar)_*[ModuleCat.{u + 1} Λ].obj ((jI)_!open[ModuleCat.{u + 1} Λ].obj (𝟙_ _)) := by
  let A := ModuleCat.{u + 1} Λ
  let E := {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2}
  let G := Equiv.Perm (Fin (j + 1))

  have hvanish : orderedDj (Λ := Λ) qj qsucc pullback_j π hπ ≫
      (qsucc)_*[A].map (multiDiagMap (Λ := Λ) Δ) = 0 := by
    have hPi := isLimitOfPreserves ((qsucc)_*[A]) (limit.isLimit (Discrete.functor fun e : E ↦ (Δ e)_*[A].obj (𝟙_ _)))
    refine hPi.hom_ext fun ⟨e⟩ ↦ ?_
    change (orderedDj (Λ := Λ) qj qsucc pullback_j π hπ ≫
        (qsucc)_*[A].map (multiDiagMap (Λ := Λ) Δ)) ≫
        (qsucc)_*[A].map (Pi.π (fun e' : E ↦ (Δ e')_*[A].obj (𝟙_ _)) e) =
      0 ≫ (qsucc)_*[A].map (Pi.π (fun e' : E ↦ (Δ e')_*[A].obj (𝟙_ _)) e)
    rw [Category.assoc, ← Functor.map_comp, multiDiagMap, Pi.lift_comp_π, Limits.zero_comp]


    have hterm : ∀ i : Fin (j + 1),
        (pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj qsucc (π i) (hπ i)) ≫
          (qsucc)_*[A].map (Functor.LaxMonoidal.ε (Δ e)_*[A]) =
        (pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj (Δ e ≫ qsucc) (Δ e ≫ π i)
          (by rw [Category.assoc, hπ i])) ≫
          (Etale.lowerStarComp A (Δ e) qsucc (Δ e ≫ qsucc) rfl).inv.app (𝟙_ _) := by
      intro i
      rw [Category.assoc, Category.assoc]
      congr 1
      have hcomp := lowerStarConstantSheafPullback_comp (Λ := Λ) qj qsucc (Δ e ≫ qsucc)
        (π i) (Δ e) (Δ e ≫ π i) (hπ i) rfl rfl
      have hcomp' := congrArg
        (· ≫ (Etale.lowerStarComp A (Δ e) qsucc (Δ e ≫ qsucc) rfl).inv.app (𝟙_ _)) hcomp
      dsimp only [lowerStarConstantSheafPullback] at hcomp' ⊢
      simpa [A, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using hcomp'
    rw [orderedDj, Preadditive.sum_comp]
    have hsum_eq : ∑ i : Fin (j + 1),
        (pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj qsucc (π i) (hπ i)) ≫
          (qsucc)_*[A].map (Functor.LaxMonoidal.ε (Δ e)_*[A]) =
      (∑ i : Fin (j + 1),
        pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj (Δ e ≫ qsucc) (Δ e ≫ π i)
          (by rw [Category.assoc, hπ i])) ≫
        (Etale.lowerStarComp A (Δ e) qsucc (Δ e ≫ qsucc) rfl).inv.app (𝟙_ _) := by
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hsum_eq]
    have hinner : ∑ i : Fin (j + 1),
        pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj (Δ e ≫ qsucc) (Δ e ≫ π i)
          (by rw [Category.assoc, hπ i]) = 0 := by
      have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.1.1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e.1.2⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase e.1.1).erase e.1.2,
          pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj (Δ e ≫ qsucc) (Δ e ≫ π x)
            (by rw [Category.assoc, hπ x]) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx2 : x ≠ e.1.2 := (Finset.mem_erase.mp hx).1
        have hx1 : x ≠ e.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        exact hΔ_other e x hx1 hx2
      rw [hrest, add_zero]
      have heq : lowerStarConstantSheafPullback (Λ := Λ) qj (Δ e ≫ qsucc) (Δ e ≫ π e.1.2)
            (by rw [Category.assoc, hπ e.1.2]) =
          lowerStarConstantSheafPullback (Λ := Λ) qj (Δ e ≫ qsucc) (Δ e ≫ π e.1.1)
            (by rw [Category.assoc, hπ e.1.1]) :=
        lowerStarConstantSheafPullback_congr (Λ := Λ) qj (Δ e ≫ qsucc) (hΔ_pair e).symm _ _
      rw [heq]
      ext U x
      change ((pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj (Δ e ≫ qsucc) (Δ e ≫ π e.1.1) _).hom.app U x +
          (pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj (Δ e ≫ qsucc) (Δ e ≫ π e.1.1) _).hom.app U x) = 0
      rw [← two_smul Λ, h2, zero_smul]
    rw [hinner, Limits.zero_comp]
  have : PreservesLimits (qsucc)_*[A] := (Etale.upperStarLowerStarAdjunction A qsucc).rightAdjoint_preservesLimits
  let eKOpen := IsLimit.conePointUniqueUpToIso
    (isLimit_kernelFork_openImmersionCounit_multi (Λ := Λ) jU Δ hdisj hLift)
    (limit.isLimit (parallelPair (multiDiagMap (Λ := Λ) Δ) 0))
  let liftOpen : Fj ⟶ (qsucc)_*[A].obj ((jU)_!open[A].obj ((jU)^*[A].obj (𝟙_ _))) :=
    kernel.lift ((qsucc)_*[A].map (multiDiagMap (Λ := Λ) Δ))
      (orderedDj (Λ := Λ) qj qsucc pullback_j π hπ) hvanish ≫
      (PreservesKernel.iso (qsucc)_*[A] (multiDiagMap (Λ := Λ) Δ)).inv ≫
      (qsucc)_*[A].map eKOpen.inv
  have hliftOpen : liftOpen ≫
      (qsucc)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _)) =
      orderedDj (Λ := Λ) qj qsucc pullback_j π hπ := by
    dsimp only [liftOpen]
    have hfac : eKOpen.inv ≫
        (Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _) =
        kernel.ι (multiDiagMap (Λ := Λ) Δ) := by
      have := IsLimit.conePointUniqueUpToIso_inv_comp
        (isLimit_kernelFork_openImmersionCounit_multi (Λ := Λ) jU Δ hdisj hLift)
        (limit.isLimit (parallelPair (multiDiagMap (Λ := Λ) Δ) 0)) WalkingParallelPair.zero
      simpa [eKOpen] using this
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hfac,
      ← preservesKernel_iso_hom_comp_ι (qsucc)_*[A] (multiDiagMap (Λ := Λ) Δ),
      ← Category.assoc ((PreservesKernel.iso (qsucc)_*[A] _).inv),
      Iso.inv_hom_id, Category.id_comp, kernel.lift_ι]
  have hmono_counit_raw : Mono ((qsucc)_*[A].map
      ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))) := by
    have hfac : eKOpen.hom ≫ kernel.ι (multiDiagMap (Λ := Λ) Δ) =
        (Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _) := by
      exact IsLimit.conePointUniqueUpToIso_hom_comp
        (isLimit_kernelFork_openImmersionCounit_multi (Λ := Λ) jU Δ hdisj hLift)
        (limit.isLimit (parallelPair (multiDiagMap (Λ := Λ) Δ) 0)) WalkingParallelPair.zero
    rw [← hfac, Functor.map_comp]
    have : Mono ((qsucc)_*[A].map (kernel.ι (multiDiagMap (Λ := Λ) Δ))) := by
      rw [← preservesKernel_iso_hom_comp_ι (qsucc)_*[A] (multiDiagMap (Λ := Λ) Δ)]
      infer_instance
    infer_instance


  let e_jU := Functor.Monoidal.εIso (jU)^*[A]
  let e_comp := Etale.lowerStarComp A ϖbar qbar qsucc hqbar.symm
  let bc := (Etale.finiteOpenComparison A hpb).app (𝟙_ _)
  haveI : IsIso bc := Etale.isIso_finiteOpenComparison_app A hpb (𝟙_ _)


  let target : Fj ⟶ (qbar)_*[A].obj ((jI)_!open[A].obj ((ϖ)_*[A].obj (𝟙_ _))) :=
    liftOpen ≫ (qsucc)_*[A].map ((jU)_!open[A].map e_jU.inv) ≫
      (e_comp.inv.app _) ≫ (qbar)_*[A].map (inv bc)

  have hGinv : target ≫
      (qbar)_*[A].map ((jI)_!open[A].map (gDiffMap (Λ := Λ) ϖ σU hσU)) = 0 := by



    have hPi_jI : IsLimit (((jI)_!open[A]).mapCone
        (limit.cone (Discrete.functor fun _ : G ↦ (ϖ)_*[A].obj (𝟙_ _)))) :=
      isLimitOfPreserves ((jI)_!open[A]) (limit.isLimit _)
    have hPi_all : IsLimit (((qbar)_*[A]).mapCone (((jI)_!open[A]).mapCone
        (limit.cone (Discrete.functor fun _ : G ↦ (ϖ)_*[A].obj (𝟙_ _))))) :=
      isLimitOfPreserves ((qbar)_*[A]) hPi_jI
    refine hPi_all.hom_ext fun ⟨g⟩ ↦ ?_
    change (target ≫ (qbar)_*[A].map ((jI)_!open[A].map (gDiffMap (Λ := Λ) ϖ σU hσU))) ≫
        (qbar)_*[A].map ((jI)_!open[A].map (Pi.π (fun _ : G ↦ (ϖ)_*[A].obj (𝟙_ _)) g)) =
      0 ≫ (qbar)_*[A].map ((jI)_!open[A].map (Pi.π (fun _ : G ↦ (ϖ)_*[A].obj (𝟙_ _)) g))
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, gDiffMap, Pi.lift_comp_π, Limits.zero_comp]
    have _ : Mono ((qsucc)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))) := hmono_counit_raw
    have hmono_all : Mono ((qbar)_*[A].map bc ≫ e_comp.hom.app _ ≫
        (qsucc)_*[A].map ((jU)_!open[A].map e_jU.hom) ≫
        (qsucc)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))) :=
      inferInstance
    rw [← cancel_mono ((qbar)_*[A].map bc ≫ e_comp.hom.app _ ≫
        (qsucc)_*[A].map ((jU)_!open[A].map e_jU.hom) ≫
        (qsucc)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))),
      Limits.zero_comp]
    have hcomm := finiteOpenComparison_comp_counit_comm_endOfOver (Λ := Λ)
      hpb (σU g) (hσU g) (σP g) (hσP g) (hσj g)
    have hcomm_qbar := congrArg ((qbar)_*[A].map) hcomm
    simp only [Functor.map_comp] at hcomm_qbar
    have hord_inv : orderedDj (Λ := Λ) qj qsucc pullback_j π hπ ≫
        lowerStarConstantSheafPullback (Λ := Λ) qsucc qsucc (σP g)
          (by rw [← hqbar, ← Category.assoc, hσP g]) =
        orderedDj (Λ := Λ) qj qsucc pullback_j π hπ := by
      rw [orderedDj, Preadditive.sum_comp]
      have hterm : ∀ i : Fin (j + 1),
          (pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj qsucc (π i) (hπ i)) ≫
            lowerStarConstantSheafPullback (Λ := Λ) qsucc qsucc (σP g)
              (by rw [← hqbar, ← Category.assoc, hσP g]) =
          pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj qsucc (π (g i)) (hπ (g i)) := by
        intro i
        rw [Category.assoc,
          lowerStarConstantSheafPullback_comp (Λ := Λ) qj qsucc qsucc (π i) (σP g) (σP g ≫ π i)
            (hπ i) (by rw [← hqbar, ← Category.assoc, hσP g]) rfl]
        congr 1
        exact lowerStarConstantSheafPullback_congr (Λ := Λ) qj qsucc (hσπ g i) _ _
      calc ∑ i : Fin (j + 1),
            (pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj qsucc (π i) (hπ i)) ≫
              lowerStarConstantSheafPullback (Λ := Λ) qsucc qsucc (σP g)
                (by rw [← hqbar, ← Category.assoc, hσP g])
          = ∑ i : Fin (j + 1),
              pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj qsucc (π (g i)) (hπ (g i)) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ i : Fin (j + 1),
              pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj qsucc (π i) (hπ i) :=
            Equiv.sum_comp g (fun i ↦ pullback_j ≫ lowerStarConstantSheafPullback (Λ := Λ) qj qsucc (π i) (hπ i))
    have htarget_comp : target ≫ (qbar)_*[A].map bc ≫ e_comp.hom.app _ ≫
        (qsucc)_*[A].map ((jU)_!open[A].map e_jU.hom) ≫
        (qsucc)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _)) =
        orderedDj (Λ := Λ) qj qsucc pullback_j π hπ := by
      dsimp only [target]
      simp only [Category.assoc]
      rw [← Category.assoc ((qbar)_*[A].map (inv bc)), ← CategoryTheory.Functor.map_comp,
        IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
        ← Category.assoc (e_comp.inv.app _), e_comp.inv_hom_id_app, Category.id_comp,
        ← Category.assoc ((qsucc)_*[A].map ((jU)_!open[A].map e_jU.inv)),
        ← CategoryTheory.Functor.map_comp ((qsucc)_*[A]),
        ← CategoryTheory.Functor.map_comp ((jU)_!open[A]),
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, hliftOpen]

    rw [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, htarget_comp]

    have hsecond : target ≫
        (qbar)_*[A].map ((jI)_!open[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σU g) (hσU g))) ≫
        (qbar)_*[A].map bc ≫ e_comp.hom.app _ ≫
        (qsucc)_*[A].map ((jU)_!open[A].map e_jU.hom) ≫
        (qsucc)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _)) =
        orderedDj (Λ := Λ) qj qsucc pullback_j π hπ := by

      have hpull_ecomp : e_comp.hom.app _ ≫
          (qsucc)_*[A].map ((jU)_!open[A].map e_jU.hom) ≫
          (qsucc)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _)) =
          (qbar)_*[A].map ((ϖbar)_*[A].map ((jU)_!open[A].map e_jU.hom)) ≫
          (qbar)_*[A].map ((ϖbar)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))) ≫
          e_comp.hom.app (𝟙_ _) := by
        rw [← e_comp.hom.naturality_assoc, ← e_comp.hom.naturality]; rfl
      rw [hpull_ecomp]
      simp only [← Category.assoc]
      have hmid : (qbar)_*[A].map ((jI)_!open[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σU g) (hσU g))) ≫
          (qbar)_*[A].map bc ≫
          (qbar)_*[A].map ((ϖbar)_*[A].map ((jU)_!open[A].map e_jU.hom)) ≫
          (qbar)_*[A].map ((ϖbar)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))) =
          (qbar)_*[A].map bc ≫
          (qbar)_*[A].map ((ϖbar)_*[A].map ((jU)_!open[A].map e_jU.hom)) ≫
          (qbar)_*[A].map ((ϖbar)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))) ≫
          (qbar)_*[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖbar (σP g) (hσP g)) := by
        simpa only [Category.assoc] using hcomm_qbar
      have hσq : σP g ≫ qsucc = qsucc := by rw [← hqbar, ← Category.assoc, hσP g]
      have hσ_eq : (qbar)_*[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖbar (σP g) (hσP g)) ≫
          e_comp.hom.app (𝟙_ _) =
          e_comp.hom.app (𝟙_ _) ≫
            lowerStarConstantSheafPullback (Λ := Λ) qsucc qsucc (σP g) hσq := by
        rw [Etale.lowerStarConstantSheafEndOfOver_eq]
        dsimp only [lowerStarConstantSheafPullback, e_comp]
        have key := congr_app (Etale.lowerStarComp_assoc' A (σP g) ϖbar qbar ϖbar qsucc qsucc
          (hσP g).symm hqbar.symm hqbar.symm) (𝟙_ _)
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at key
        rw [CategoryTheory.Functor.map_comp, Category.assoc, key]
        rw [← (Etale.lowerStarComp A ϖbar qbar qsucc hqbar.symm).hom.naturality_assoc]
        rfl
      calc target ≫
            (qbar)_*[A].map ((jI)_!open[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σU g) (hσU g))) ≫
            (qbar)_*[A].map bc ≫
            (qbar)_*[A].map ((ϖbar)_*[A].map ((jU)_!open[A].map e_jU.hom)) ≫
            (qbar)_*[A].map ((ϖbar)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))) ≫
            e_comp.hom.app (𝟙_ _)
          = target ≫
            ((qbar)_*[A].map ((jI)_!open[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ (σU g) (hσU g))) ≫
              (qbar)_*[A].map bc ≫
              (qbar)_*[A].map ((ϖbar)_*[A].map ((jU)_!open[A].map e_jU.hom)) ≫
              (qbar)_*[A].map ((ϖbar)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _)))) ≫
            e_comp.hom.app (𝟙_ _) := by simp only [Category.assoc]
        _ = target ≫
            ((qbar)_*[A].map bc ≫
              (qbar)_*[A].map ((ϖbar)_*[A].map ((jU)_!open[A].map e_jU.hom)) ≫
              (qbar)_*[A].map ((ϖbar)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))) ≫
              (qbar)_*[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖbar (σP g) (hσP g))) ≫
            e_comp.hom.app (𝟙_ _) := by rw [hmid]
        _ = (target ≫ (qbar)_*[A].map bc ≫ e_comp.hom.app _ ≫
              (qsucc)_*[A].map ((jU)_!open[A].map e_jU.hom) ≫
              (qsucc)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A jU).counit.app (𝟙_ _))) ≫
            lowerStarConstantSheafPullback (Λ := Λ) qsucc qsucc (σP g) hσq := by
            simp only [Category.assoc]
            rw [hσ_eq]
            simp only [← Category.assoc]
            congr 1
            simp only [Category.assoc]
            rw [hpull_ecomp]
        _ = orderedDj (Λ := Λ) qj qsucc pullback_j π hπ := by
            rw [htarget_comp, hord_inv]
    rw [Category.assoc, hsecond, sub_self]
  have : PreservesLimits (qbar)_*[A] := (Etale.upperStarLowerStarAdjunction A qbar).rightAdjoint_preservesLimits
  let eKG := IsLimit.conePointUniqueUpToIso
    (isLimit_mapKernelFork_openImmersionLowerShriek (Λ := Λ) jI
      (Functor.LaxMonoidal.ε (ϖ)_*[A]) (gDiffMap (Λ := Λ) ϖ σU hσU)
      (ε_comp_gDiffMap_eq_zero (Λ := Λ) ϖ σU hσU)
      (isLimit_kernelFork_GInvariants (Λ := Λ) ϖ σU hσU hNonempty hTrans))
    (limit.isLimit (parallelPair ((jI)_!open[A].map (gDiffMap (Λ := Λ) ϖ σU hσU)) 0))
  exact kernel.lift ((qbar)_*[A].map ((jI)_!open[A].map (gDiffMap (Λ := Λ) ϖ σU hσU))) target hGinv ≫
    (PreservesKernel.iso (qbar)_*[A] ((jI)_!open[A].map (gDiffMap (Λ := Λ) ϖ σU hσU))).inv ≫
    (qbar)_*[A].map eKG.inv


end GeneralUnorderedDj





section Mod2SheafComplex



abbrev Λ₂ : Type (u + 1) := ULift.{u + 1} (ZMod 2)



def Λ₂EquivZMod2 : Λ₂.{u} ≃+* ZMod 2 := ULift.ringEquiv


lemma two_eq_zero_Λ₂ : (2 : Λ₂.{u}) = 0 := by
  apply ULift.ext
  change (2 : ZMod 2) = 0
  rfl





structure Mod2SimplexSheafComplex (Y : Scheme.{u}) where

  F : ℕ → Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ₂.{u})

  d : ∀ j : ℕ, F j ⟶ F (j + 1)

  α : Y → Type u
  S : ∀ x : Y, Finset (α x)

  e0 : ∀ x : Y,
    (((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ₂.{u})).obj (F 0) : Type (u + 1)) ≃+
      ZMod 2

  eSucc : ∀ (x : Y) (j : ℕ),
    (((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ₂.{u})).obj (F (j + 1)) : Type (u + 1)) ≃+
      Cochain (S x) (j + 1)

  hd0 : ∀ (x : Y) (v),
    eSucc x 0 (((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ₂.{u})).map (d 0) v) =
      aug (S x) (e0 x v)

  hdSucc : ∀ (x : Y) (j : ℕ) (v),
    eSucc x (j + 1)
        (((Y.uliftPointSmallEtale x).sheafFiber (A := ModuleCat.{u + 1} Λ₂.{u})).map (d (j + 1)) v) =
      diff (S x) (j + 1) (eSucc x j v)


namespace Mod2SimplexSheafComplex


variable {Y : Scheme.{u}} (C : Mod2SimplexSheafComplex Y)



theorem d_zero_comp_one : C.d 0 ≫ C.d 1 = 0 := by
  refine eq_zero_of_uliftSheafFiber_map_eq_zero (C.d 0 ≫ C.d 1) fun x ↦ ?_
  ext v
  apply (C.eSucc x 1).injective
  rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    C.hdSucc x 0, C.hd0 x, diff_one_comp_aug]
  simp



theorem d_succ_comp_succ (j : ℕ) : C.d (j + 1) ≫ C.d (j + 2) = 0 := by
  refine eq_zero_of_uliftSheafFiber_map_eq_zero (C.d (j + 1) ≫ C.d (j + 2)) fun x ↦ ?_
  ext v
  apply (C.eSucc x (j + 2)).injective
  rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    C.hdSucc x (j + 1), C.hdSucc x j, diff_comp_diff]
  simp




theorem mono_d_zero (hS : ∀ x : Y, (C.S x).Nonempty) : Mono (C.d 0) := by
  refine mono_of_mono_uliftSheafFiber (C.d 0) fun x ↦ ?_
  rw [ModuleCat.mono_iff_injective]
  intro v₁ v₂ h
  apply (C.e0 x).injective
  apply aug_injective (C.S x) (hS x)
  rw [← C.hd0 x v₁, ← C.hd0 x v₂, h]




theorem exact_at_degree_zero (hS : ∀ x : Y, (C.S x).Nonempty) :
    (ShortComplex.mk (C.d 0) (C.d 1) C.d_zero_comp_one).Exact := by
  refine shortComplex_exact_of_stalkwise_exact _ fun x ↦ ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  have hdiff0 : diff (C.S x) 1 (C.eSucc x 0 v) = 0 := by
    dsimp only [ShortComplex.map_g] at hv
    exact (C.hdSucc x 0 v).symm.trans
      ((congrArg (C.eSucc x 1) hv).trans (map_zero _))
  obtain ⟨c, hc⟩ := GouGWXMod2TruncatedSimplexExact.exact_at_degree_zero (C.S x) (hS x) (C.eSucc x 0 v) hdiff0
  refine ⟨(C.e0 x).symm c, ?_⟩
  apply (C.eSucc x 0).injective
  dsimp only [ShortComplex.map_f]
  exact (C.hd0 x ((C.e0 x).symm c)).trans (by rw [AddEquiv.apply_symm_apply, hc])




theorem exact_at_degree_succ (hS : ∀ x : Y, (C.S x).Nonempty) (j : ℕ) :
    (ShortComplex.mk (C.d (j + 1)) (C.d (j + 2)) (C.d_succ_comp_succ j)).Exact := by
  refine shortComplex_exact_of_stalkwise_exact _ fun x ↦ ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  have hdiff0 : diff (C.S x) (j + 2) (C.eSucc x (j + 1) v) = 0 := by
    dsimp only [ShortComplex.map_g] at hv
    exact (C.hdSucc x (j + 1) v).symm.trans
      ((congrArg (C.eSucc x (j + 2)) hv).trans (map_zero _))
  obtain ⟨ψ, hψ⟩ := GouGWXMod2TruncatedSimplexExact.exact_at_degree_succ (C.S x) (hS x) (j + 1) (C.eSucc x (j + 1) v) hdiff0
  refine ⟨(C.eSucc x j).symm ψ, ?_⟩
  apply (C.eSucc x (j + 1)).injective
  dsimp only [ShortComplex.map_f]
  exact (C.hdSucc x j ((C.eSucc x j).symm ψ)).trans (by rw [AddEquiv.apply_symm_apply, hψ])




theorem epi_top_of_card_le (hS : ∀ x : Y, (C.S x).Nonempty) {j : ℕ}
    (hcard : ∀ x : Y, (C.S x).card ≤ j + 2) :
    Epi (C.d (j + 1)) := by
  refine epi_of_epi_uliftSheafFiber (C.d (j + 1)) fun x ↦ ?_
  rw [ModuleCat.epi_iff_surjective]
  intro w
  obtain ⟨ψ, hψ⟩ := top_diff_surjective_of_card_le (C.S x) (hS x) (j := j + 1) (hcard x)
    (C.eSucc x (j + 1) w)
  refine ⟨(C.eSucc x j).symm ψ, ?_⟩
  apply (C.eSucc x (j + 1)).injective
  dsimp only [ShortComplex.map_f]
  exact (C.hdSucc x j ((C.eSucc x j).symm ψ)).trans (by rw [AddEquiv.apply_symm_apply, hψ])


end Mod2SimplexSheafComplex


end Mod2SheafComplex


end


end GouGWXOnePointSheafComplex
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTrace
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointD1FactorAndDescent GouGWXOnePointSheafComplex
open scoped AlgebraicGeometry.Etale MonoidalCategory
namespace AstraTrace
noncomputable section

variable {U I : Scheme} (f : U ⟶ I) [IsFinite f] (g : U ⟶ U) [IsFinite g]
    (hg : g ≫ f = f)
    (hs : g ≫ g = 𝟙 _)
    (hne : ∀ x : I, Nonempty (Scheme.Hom.GeometricFiber f (I.algClosurePoint x)))
    (htrans : ∀ (x : I) (u v : Scheme.Hom.GeometricFiber f (I.algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)
    (hfree : ∀ (x : I) (u : Scheme.Hom.GeometricFiber f (I.algClosurePoint x)), u.1 ≠ u.1 ≫ g)
set_option maxHeartbeats 2000000 in
abbrev A := ModuleCat.{1} Λ₂.{0}
set_option maxHeartbeats 2000000 in
abbrev ε := Functor.LaxMonoidal.ε (f)_*[A]
set_option maxHeartbeats 2000000 in
abbrev τ := Etale.lowerStarConstantSheafEndOfOver (Λ := Λ₂.{0}) f g hg
set_option maxHeartbeats 2000000 in
abbrev d := 𝟙 ((f)_*[A].obj (𝟙_ _)) - τ f g hg
include hs in
set_option maxHeartbeats 2000000 in
lemma sq : d f g hg ≫ d f g hg = 0 := by
  have h : τ f g hg ≫ τ f g hg = 𝟙 _ := by
    unfold τ
    rw [← Etale.lowerStarConstantSheafEndOfOver_comp]
    exact Etale.lowerStarConstantSheafEndOfOver_of_eq_id f _ hs _
  have h2 (X : Sheaf I.smallEtaleTopology A) (a : X ⟶ X) : a+a=0 := by
    apply Sheaf.hom_ext
    ext V x
    change a.hom.app V x + a.hom.app V x = 0
    rw [← two_smul Λ₂.{0}]
    have hz : (2:Λ₂.{0}) = 0 := by apply Λ₂EquivZMod2.injective; simp; decide
    rw [hz,zero_smul]
  unfold d
  rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id, h,
    sub_eq_zero, sub_eq_sub_iff_add_eq_add, h2, h2]

include hne hfree in
set_option maxHeartbeats 2000000 in
lemma epiTrace (tr : (f)_*[A].obj (𝟙_ _) ⟶ 𝟙_ _) (ht : tr ≫ ε f = d f g hg) : Epi tr := by
  classical
  apply epi_of_epi_uliftSheafFiber
  intro x
  let y := I.algClosurePoint x
  obtain ⟨u⟩ := hne x
  let v : Scheme.Hom.GeometricFiber f y := ⟨u.1 ≫ g, by rw [Category.assoc,hg,u.2]⟩
  have huv : u ≠ v := fun e => hfree x u (congrArg Subtype.val e)
  let F := (pointSmallEtale y).sheafFiber (A := A)
  let P := fun z : Scheme.Hom.GeometricFiber f y => (pointSmallEtale z.1).sheafFiber.obj (𝟙_ _ : Sheaf U.smallEtaleTopology A)
  let e := Etale.stalkIsoPi A f y (𝟙_ _)
  let a := Pi.ι P u ≫ e.inv
  let b := fun z => Etale.stalkRestrict A f y z (𝟙_ _)
  have ab (z) : a ≫ b z = Pi.ι P u ≫ Pi.π P z := by
    have he : e.hom ≫ Pi.π P z = b z := by simp [e,P,b]
    rw [← he, ← Category.assoc, show a ≫ e.hom = Pi.ι P u by simp [a]]
  let θ := F.map (ε f) ≫ b u
  have : IsIso θ := GouGWXOnePointD1FactorAndDescent.isIso_stalk_ε_comp_stalkRestrict f y u
  have hzero : a ≫ F.map (τ f g hg) ≫ b u = 0 := by
    have hh := Etale.sheafFiber_map_lowerStarConstantSheafEndOfOver_stalkRestrict
      (Λ := Λ₂.{0}) f g hg y u
    change F.map (τ f g hg) ≫ b u = b v ≫ _ at hh
    rw [hh, ← Category.assoc, ab, Pi.ι_π_of_ne P huv, Limits.zero_comp]
  have hh : a ≫ F.map tr ≫ θ = 𝟙 _ := by
    dsimp only [θ]
    rw [← Category.assoc (F.map tr), ← F.map_comp, ht]
    let α₁ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft
      (𝟙 (((f)_*[A].obj (𝟙_ _)).obj))
    let α₂ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft (τ f g hg).hom
    have hwhisk : (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft (d f g hg).hom =
        α₁ - α₂ := by ext j; rfl
    have hcolim : colimMap (α₁ - α₂) = colimMap α₁ - colimMap α₂ :=
      colimit.hom_ext fun j ↦ by
        rw [Preadditive.comp_sub, ι_colimMap, ι_colimMap, ι_colimMap]
        exact Preadditive.sub_comp _ _ _
    have h1 : colimMap α₁ = 𝟙 _ := colimit.hom_ext fun j ↦ by simp [α₁]
    have hadd : F.map (d f g hg) = 𝟙 _ - F.map (τ f g hg) :=
      ((congrArg colimMap hwhisk).trans hcolim).trans (by rw [h1]; rfl)
    rw [hadd, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      hzero, sub_zero, ab, Pi.ι_π_eq_id]
  have : Epi (F.map tr) := by
    have hfac : a ≫ F.map tr = inv θ := by
      rw [← cancel_mono θ,Category.assoc,hh,IsIso.inv_hom_id]
    exact epi_of_epi_fac hfac
  let z := (pointSmallEtale y).uliftSheafFiberIso.{1} A
  have hepi : Epi ((pointSmallEtale y).sheafFiber.map tr) := by exact ‹Epi (F.map tr)›
  have hz : Epi (z.inv.app (𝟙_ (Sheaf I.smallEtaleTopology A))) := by infer_instance
  have hc : Epi (F.map tr ≫ z.inv.app (𝟙_ (Sheaf I.smallEtaleTopology A))) := by infer_instance
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ hc (z.inv.naturality tr).symm

include hg hs hne htrans hfree in
set_option maxHeartbeats 2000000 in
theorem doubleSES : ∃ tr : (f)_*[A].obj (𝟙_ _) ⟶ 𝟙_ _, ∃ h : ε f ≫ tr = 0,
    (ShortComplex.mk _ _ h).ShortExact := by
  let H := isLimit_kernelFork_S2Invariants (Λ := Λ₂.{0}) f g hg hne htrans
  obtain ⟨tr,ht⟩ := KernelFork.IsLimit.lift' H (d f g hg) (sq f g hg hs)
  change tr ≫ ε f = d f g hg at ht
  have hm : Mono (ε f) := mono_of_isLimit_fork H
  have h : ε f ≫ tr = 0 := by
    rw [← cancel_mono (ε f),Category.assoc,ht,Limits.zero_comp]
    exact ε_comp_sub_involution_eq_zero f g hg
  refine ⟨tr,h,ShortComplex.ShortExact.mk' ?_ hm (epiTrace f g hg hne hfree tr ht)⟩
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι' (ε f) h ?_
  intro V v hv
  exact KernelFork.IsLimit.lift' H v (by change v ≫ d f g hg = 0; rw [← ht, ← Category.assoc, hv, Limits.zero_comp])

end
end AstraTrace

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraK2
section
section
open Polynomial AdjoinRoot
namespace AstraK2
noncomputable section
variable {R : Type} [CommRing R] (d : R)
abbrev pol := X^2 - C d
abbrev B := AdjoinRoot (pol d)
abbrev ι := AdjoinRoot.of (pol d)
abbrev x := AdjoinRoot.root (pol d)
lemma monic : (pol d).Monic := monic_X_pow_sub_C _ (by decide)
instance : Module.Finite R (B d) := (monic d).finite_adjoinRoot
lemma sq : x d ^ 2 = ι d d := by
  have h := eval₂_root (pol d)
  simpa [pol,sub_eq_zero,x,ι] using h
def τ : B d →+* B d := AdjoinRoot.lift (f:=pol d) (ι d) (-x d) (by
  simp only [pol, eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,neg_sq]
  exact sub_eq_zero.mpr (sq d))
@[simp] lemma τ_x : τ d (x d) = -x d := lift_root _
@[simp] lemma τ_ι : (τ d).comp (ι d) = ι d := lift_comp_of _
lemma invol : (τ d).comp (τ d) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc,τ_ι,τ_ι,RingHom.id_comp]
  · change τ d (τ d (x d)) = x d
    rw [τ_x,map_neg,τ_x,neg_neg]
variable {K : Type} [Field K] (a : R →+* K)
lemma valSq (f : B d →+* K) (h : f.comp (ι d) = a) : f (x d) ^ 2 = a d := by
  rw [← map_pow,sq,← RingHom.comp_apply,h]
theorem exist [IsAlgClosed K] : ∃ f : B d →+* K, f.comp (ι d) = a := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a d) (by decide : 0 < (2:ℕ))
  have hv : (pol d).eval₂ a z = 0 := by simp [pol,hz]
  exact ⟨AdjoinRoot.lift a z hv,lift_comp_of _⟩
theorem trans (f g : B d →+* K) (h : f.comp (ι d) = a) (j : g.comp (ι d) = a) :
    g = f ∨ g = f.comp (τ d) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((valSq d a g j).trans (valSq d a f h).symm) with e|e
  · exact Or.inl (AdjoinRoot.ringHom_ext (j.trans h.symm) e)
  · right
    apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,τ_ι,h,j]
    · change g (x d) = f (τ d (x d))
      rw [τ_x,map_neg,e]
theorem free (hn : (2:K) ≠ 0) (hd : a d ≠ 0) (f : B d →+* K) (h : f.comp (ι d) = a) :
    f ≠ f.comp (τ d) := by
  intro e
  have hv := DFunLike.congr_fun e (x d)
  rw [RingHom.comp_apply,τ_x,map_neg] at hv
  have hz : (2:K) * f (x d) = 0 := by rw [two_mul,← sub_neg_eq_add,sub_eq_zero]; exact hv
  apply hd
  rw [← valSq d a f h,(mul_eq_zero.mp hz).resolve_left hn,zero_pow (by decide)]



end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraKSpec
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraK2
noncomputable section

set_option maxHeartbeats 1200000 in
abbrev sp (T : Type) [CommRing T] := Spec (.of T)
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
set_option maxHeartbeats 1200000 in
def sm (f : R →+* S) : sp S ⟶ sp R := Spec.map (CommRingCat.ofHom f)
set_option maxHeartbeats 1200000 in
def ev (u : sp S ⟶ sp R) : R →+* S := (Scheme.Spec.preimage u).unop.hom
set_option maxHeartbeats 1200000 in
lemma sm_ev (u : sp S ⟶ sp R) : sm (ev u) = u := Scheme.Spec.map_preimage u
set_option maxHeartbeats 1200000 in
lemma sm_comp (f : R →+* S) (g : S →+* T) : sm (g.comp f) = sm g ≫ sm f := by
  unfold sm
  rw [CommRingCat.ofHom_comp,Spec.map_comp]
set_option maxHeartbeats 1200000 in
lemma inj {a b : R →+* S} (h : sm a = sm b) : a = b :=
  congrArg (fun f => f.unop.hom) (Scheme.Spec.map_injective h)
variable (d : R)
set_option maxHeartbeats 1200000 in
instance finite : IsFinite (sm (ι d)) := by
  rw [sm,IsFinite.SpecMap_iff]
  exact (RingHom.finite_algebraMap (A:=R) (B:=B d)).mpr inferInstance
set_option maxHeartbeats 1200000 in
lemma flip : sm (τ d) ≫ sm (ι d) = sm (ι d) := by rw [← sm_comp,τ_ι]
set_option maxHeartbeats 1200000 in
lemma order : sm (τ d) ≫ sm (τ d) = 𝟙 _ := by rw [← sm_comp,invol]; exact Spec.map_id _
variable {Y : Scheme} (j : Y ⟶ sp R)
set_option maxHeartbeats 1200000 in
abbrev Z := pullback j (sm (ι d))
set_option maxHeartbeats 1200000 in
abbrev π : Z d j ⟶ Y := pullback.fst _ _
set_option maxHeartbeats 1200000 in
abbrev z : Z d j ⟶ sp (B d) := pullback.snd _ _
set_option maxHeartbeats 1200000 in
def deck : Z d j ⟶ Z d j :=
  pullback.lift (π d j) (z d j ≫ sm (τ d)) (by
    rw [Category.assoc,flip]; exact pullback.condition)
set_option maxHeartbeats 1200000 in
@[simp] lemma deckπ : deck d j ≫ π d j = π d j := pullback.lift_fst _ _ _
set_option maxHeartbeats 1200000 in
@[simp] lemma deckz : deck d j ≫ z d j = z d j ≫ sm (τ d) := pullback.lift_snd _ _ _
set_option maxHeartbeats 1200000 in
lemma deckSq : deck d j ≫ deck d j = 𝟙 _ := by
  apply pullback.hom_ext
  · change _ ≫ π d j = _
    rw [Category.assoc,deckπ,deckπ,Category.id_comp]
  · change _ ≫ z d j = _
    rw [Category.assoc,deckz,← Category.assoc,deckz,Category.assoc,order,Category.comp_id,Category.id_comp]
set_option maxHeartbeats 1200000 in
instance : IsIso (deck d j) := ⟨deck d j,deckSq d j,deckSq d j⟩
set_option maxHeartbeats 1200000 in
instance : IsFinite (deck d j) := by infer_instance
set_option maxHeartbeats 1200000 in
instance : IsFinite (π d j) := by unfold π; infer_instance

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraKFiber
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraK2
noncomputable section

variable {R : Type} [CommRing R] (d : R) {Y : Scheme} (j : Y ⟶ sp R)
    {K : Type} [Field K] (y : sp K ⟶ Y)
set_option maxHeartbeats 1600000 in
abbrev fiber := Scheme.Hom.GeometricFiber (π d j) y
set_option maxHeartbeats 1600000 in
def coord (u : fiber d j y) := ev (u.1 ≫ z d j)
set_option maxHeartbeats 1600000 in
lemma coord_over (u : fiber d j y) :
    (coord d j y u).comp (ι d) = ev (y ≫ j) := by
  apply inj
  rw [sm_comp,coord,sm_ev,sm_ev,Category.assoc]
  have e : z d j ≫ sm (ι d) = π d j ≫ j := pullback.condition.symm
  rw [e,← Category.assoc,u.2]
set_option maxHeartbeats 1600000 in
lemma inhabited [IsAlgClosed K] : Nonempty (fiber d j y) := by
  obtain ⟨f,h⟩ := exist d (ev (y ≫ j))
  have c : y ≫ j = sm f ≫ sm (ι d) := by rw [← sm_comp,h,sm_ev]
  exact ⟨⟨pullback.lift y (sm f) c,pullback.lift_fst _ _ _⟩⟩
set_option maxHeartbeats 1600000 in
lemma transitive (u v : fiber d j y) : v = u ∨ v.1 = u.1 ≫ deck d j := by
  rcases trans d (ev (y ≫ j)) _ _ (coord_over d j y u) (coord_over d j y v) with h|h
  · left
    apply Subtype.ext
    apply pullback.hom_ext
    · exact v.2.trans u.2.symm
    · exact (sm_ev _).symm.trans ((congrArg sm h).trans (sm_ev _))
  · right
    apply pullback.hom_ext
    · change v.1 ≫ π d j = (u.1 ≫ deck d j) ≫ π d j
      rw [Category.assoc,deckπ,u.2,v.2]
    · have e := congrArg sm h
      rw [sm_comp,coord,coord,sm_ev,sm_ev,Category.assoc] at e
      change v.1 ≫ z d j = (u.1 ≫ deck d j) ≫ z d j
      rw [Category.assoc,deckz,e]
set_option maxHeartbeats 1600000 in
lemma freeDeck (hn : (2:K) ≠ 0) (hd : ev (y ≫ j) d ≠ 0) (u : fiber d j y) :
    u.1 ≠ u.1 ≫ deck d j := by
  intro e
  apply free d _ hn hd _ (coord_over d j y u)
  apply inj
  rw [sm_comp,coord,sm_ev,Category.assoc,← deckz,← Category.assoc,← e]



end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLift
section
section
open Polynomial AdjoinRoot
namespace AstraK2
noncomputable section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {d : R} {e : S} {f : T}
def raise (σ : R →+* S) (u : S) (h : σ d = u^2 * e) : B d →+* B e :=
  AdjoinRoot.lift ((ι e).comp σ) (ι e u * x e) (by
    simp only [pol,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,mul_pow,sq,RingHom.comp_apply,h,map_mul,map_pow,sub_self])
@[simp] lemma raise_x (σ : R →+* S) (u : S) (h : σ d = u^2 * e) :
    raise σ u h (x d) = ι e u * x e := lift_root _
@[simp] lemma raise_ι (σ : R →+* S) (u : S) (h : σ d = u^2 * e) :
    (raise σ u h).comp (ι d) = (ι e).comp σ := lift_comp_of _
theorem lift_mul (σ : R →+* S) (u : S) (h : σ d = u^2 * e)
    (ρ : S →+* T) (v : T) (g : ρ e = v^2 * f) :
    (raise ρ v g).comp (raise σ u h) = raise (ρ.comp σ) (ρ u * v) (d:=d) (e:=f)
      (by rw [RingHom.comp_apply,h,map_mul,map_pow,g,mul_pow,mul_assoc]) := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc,raise_ι,raise_ι,← RingHom.comp_assoc,raise_ι,RingHom.comp_assoc]
  · change raise ρ v g (raise σ u h (x d)) = _
    rw [raise_x,raise_x,map_mul,← RingHom.comp_apply,raise_ι,RingHom.comp_apply,raise_x,map_mul,mul_assoc]
lemma lift_one (d : R) : raise (RingHom.id R) 1 (d:=d) (e:=d) (by simp) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · simp
  · rw [raise_x,map_one,one_mul,RingHom.id_apply]
lemma lift_neg (d : R) : raise (RingHom.id R) (-1) (d:=d) (e:=d) (by simp) = τ d := by
  apply AdjoinRoot.ringHom_ext
  · simp
  · simp

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraKPush
section
section
open Polynomial AdjoinRoot CategoryTheory CategoryTheory.Limits
namespace AstraK2
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]
    {d : R} {e : S} (σ : R →+* S) (h : σ d = e)
set_option maxHeartbeats 1400000 in
def bc : B d →+* B e := raise σ 1 (show σ d = (1:S)^2 * e by simpa using h)
set_option maxHeartbeats 1400000 in
@[simp] lemma bc_x : bc σ h (x d) = x e := by simp [bc]
set_option maxHeartbeats 1400000 in
@[simp] lemma bc_ι : (bc σ h).comp (ι d) = (ι e).comp σ := by simp [bc]
set_option maxHeartbeats 1400000 in
lemma kPush :
    IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom (ι d))
      (CommRingCat.ofHom (ι e)) (CommRingCat.ofHom (bc σ h)) := by
  have good (t : PushoutCocone (CommRingCat.ofHom σ) (CommRingCat.ofHom (ι d))) :
      (pol e).eval₂ t.inl.hom (t.inr.hom (x d)) = 0 := by
    simp only [pol,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,← map_pow,sq]
    rw [← h,sub_eq_zero]
    exact (congrArg (fun g => CommRingCat.Hom.hom g d) t.condition).symm
  let l (t : PushoutCocone (CommRingCat.ofHom σ) (CommRingCat.ofHom (ι d))) :=
    AdjoinRoot.lift (f:=pol e) t.inl.hom (t.inr.hom (x d)) (good t)
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (l t)) ?_ ?_ ?_⟩⟩
  · exact CommRingCat.hom_ext (bc_ι σ h).symm
  · intro t
    exact CommRingCat.hom_ext (lift_comp_of (good t))
  · intro t
    apply CommRingCat.hom_ext
    change (l t).comp (bc σ h) = t.inr.hom
    apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,bc_ι,← RingHom.comp_assoc]
      have p : (l t).comp (ι e) = t.inl.hom := lift_comp_of (good t)
      rw [p]
      exact congrArg CommRingCat.Hom.hom t.condition
    · rw [RingHom.comp_apply,bc_x]
      exact lift_root (good t)
  · intro t m h₁ h₂
    apply CommRingCat.hom_ext
    change m.hom = l t
    apply AdjoinRoot.ringHom_ext
    · exact (congrArg CommRingCat.Hom.hom h₁).trans (lift_comp_of (good t)).symm
    · have p : m.hom (bc σ h (x d)) = t.inr.hom (x d) :=
        congrArg (fun g => CommRingCat.Hom.hom g (x d)) h₂
      rw [bc_x] at p
      exact p.trans (lift_root (good t)).symm

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCovBC
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraK2
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {d : R} {e : S}
    (σ : R →+* S) (h : σ d = e)
set_option maxHeartbeats 1300000 in
theorem kPull : IsPullback (sm (bc σ h)) (sm (ι e)) (sm (ι d)) (sm σ) := by
  apply isPullback_SpecMap_of_isPushout
  exact (kPush σ h).flip
variable (Λ : Type 1) [CommRing Λ]

set_option maxHeartbeats 1300000 in
theorem finiteBC {W X Y Z : Scheme} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsFinite f] [IsFinite b] (s : IsPullback a b f g) :
    Nonempty ((g)^*[(ModuleCat.{1} Λ)].obj ((f)_*[(ModuleCat.{1} Λ)].obj (𝟙_ _)) ≅ (b)_*[(ModuleCat.{1} Λ)].obj (𝟙_ _)) := by
  have := Etale.isIso_baseChangeMap_of_isFinite (ModuleCat.{1} Λ) s
  exact ⟨(asIso (Etale.baseChangeMap (ModuleCat.{1} Λ) s.toCommSq)).app _ ≪≫
    (b)_*[(ModuleCat.{1} Λ)].mapIso (Functor.Monoidal.εIso (a)^*[(ModuleCat.{1} Λ)]).symm⟩
include h in
set_option maxHeartbeats 1300000 in
theorem coverBC {W : Scheme} (j : W ⟶ sp R) (g : sp S ⟶ W) (hg : g ≫ j = sm σ) :
    Nonempty ((g)^*[(ModuleCat.{1} Λ)].obj ((π d j)_*[(ModuleCat.{1} Λ)].obj (𝟙_ _)) ≅ (sm (ι e))_*[(ModuleCat.{1} Λ)].obj (𝟙_ _)) := by
  have sq := kPull σ h
  rw [← hg] at sq
  exact finiteBC Λ (sq.of_right' (IsPullback.of_hasPullback j (sm (ι d))).flip)

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGm
section
section
open Polynomial
namespace AstraOdd
noncomputable section
variable (k : Type) [Field k]
abbrev Gm := Localization.Away (X : k[X])
def unitX : (Gm k)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S:=Gm k) (X : k[X])).unit
def incl := (algebraMap k[X] (Gm k)).comp C
variable {k}
def sec (u : kˣ) : Gm k →+* k :=
  IsLocalization.Away.lift (X : k[X]) (g:=evalRingHom (u:k)) (by simp)
lemma sec_incl (u : kˣ) : (sec u).comp (incl k) = RingHom.id _ := by
  ext c
  simp [sec,incl,IsLocalization.Away.lift_eq]
lemma sec_val (u : kˣ) : sec u (unitX k) = u := by
  change sec u (algebraMap k[X] (Gm k) X) = _
  simp [sec,IsLocalization.Away.lift_eq]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTwist
section
section
namespace AstraK2
noncomputable section
variable {R : Type} [CommRing R] (d e : R) (u : Rˣ) (h : d = (u : R)^2 * e)
include h in
lemma comp_twist (g : e = (↑u⁻¹ : R)^2 * d) :
    (raise (RingHom.id R) (↑u⁻¹ : R) (d:=e) (e:=d) g).comp
      (raise (RingHom.id R) (u : R) (d:=d) (e:=e) h) = RingHom.id _ := by
  rw [lift_mul]
  simpa only [RingHom.id_comp,RingHom.id_apply,Units.mul_inv] using lift_one d
def twist (h : d = (u:R)^2 * e) : B d ≃+* B e := by
  have g : e = (↑u⁻¹ : R)^2 * d := by rw [h,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]
  refine RingEquiv.ofRingHom (raise (RingHom.id R) (u:R) (d:=d) (e:=e) h)
    (raise (RingHom.id R) (↑u⁻¹:R) (d:=e) (e:=d) g) ?_ (comp_twist d e u h g)
  rw [lift_mul]
  simpa only [RingHom.id_comp,RingHom.id_apply,Units.inv_mul] using lift_one e
lemma twist_ι (h : d = (u:R)^2 * e) : (twist d e u h).toRingHom.comp (ι d) = ι e := by
  exact (raise_ι (d:=d) (e:=e) (RingHom.id R) (u:R) h).trans (RingHom.comp_id _)

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmCover
section
section
open Polynomial AstraK2
namespace AstraOdd
noncomputable section
variable {k : Type} [Field k] {R : Type} [CommRing R]
def gl (φ : k →+* R) (x : R) (h : IsUnit x) : Gm k →+* R :=
  IsLocalization.Away.lift (X : k[X]) (g:=eval₂RingHom φ x) (by simpa using h)
lemma gl_c (φ : k →+* R) (x : R) (h : IsUnit x) (z : k) : gl φ x h (incl k z) = φ z := by
  simp [gl,incl,IsLocalization.Away.lift_eq]
lemma gl_x (φ : k →+* R) (x : R) (h : IsUnit x) : gl φ x h (unitX k) = x := by
  change gl φ x h (algebraMap k[X] (Gm k) X) = _
  simp [gl,IsLocalization.Away.lift_eq]
lemma gl_ext (f g : Gm k →+* R) (hc : ∀ z, f (incl k z) = g (incl k z))
    (hx : f (unitX k) = g (unitX k)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  exact Polynomial.ringHom_ext hc hx
variable (k)

def gmCover : B ((unitX k : Gm k)) ≃+* Gm k := by
  let s := gl (incl k) (((unitX k : Gm k))^2) ((unitX k).isUnit.pow 2)
  have e : s ((unitX k : Gm k)) = ((unitX k : Gm k))^2 := gl_x _ _ _
  have p : (pol ((unitX k : Gm k))).eval₂ s ((unitX k : Gm k)) = 0 := by simp [pol,e]
  let f := AdjoinRoot.lift (f:=pol ((unitX k : Gm k))) s ((unitX k : Gm k)) p
  have hf : f.comp (ι ((unitX k : Gm k))) = s := AdjoinRoot.lift_comp_of p
  have q : f (x ((unitX k : Gm k))) = ((unitX k : Gm k)) := AdjoinRoot.lift_root p
  have u : IsUnit (x ((unitX k : Gm k))) := by
    apply isUnit_of_dvd_unit (show x ((unitX k : Gm k)) ∣ x ((unitX k : Gm k)) ^ 2 from dvd_pow_self _ (by decide))
    rw [AstraK2.sq]
    exact (unitX k).isUnit.map _
  let g := gl ((ι ((unitX k : Gm k))).comp (incl k)) (x ((unitX k : Gm k))) u
  have gu : g ((unitX k : Gm k)) = x ((unitX k : Gm k)) := gl_x _ _ _
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply gl_ext
    · intro z
      rw [RingHom.comp_apply,show g (incl k z) = ι ((unitX k : Gm k)) (incl k z) from gl_c _ _ _ _,← RingHom.comp_apply,hf]
      exact gl_c _ _ _ _
    · rw [RingHom.comp_apply,gu,q];rfl
  · apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,hf,RingHom.id_comp]
      apply gl_ext
      · intro z
        rw [RingHom.comp_apply,show s (incl k z) = incl k z from gl_c _ _ _ _]
        exact gl_c _ _ _ _
      · rw [RingHom.comp_apply,e,map_pow,gu,AstraK2.sq]
    · rw [RingHom.comp_apply,q,gu];rfl
lemma gmCover_c (z : k) : gmCover k (ι ((unitX k : Gm k)) (incl k z)) = incl k z := by
  simp [gmCover,gl_c]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOddGm
section
section
open Polynomial AstraK2
namespace AstraOdd
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]

lemma factorOdd (c : k) (hc : c ≠ 0) {n : ℕ} (ho : Odd n) :
    ∃ u : (Gm k)ˣ, incl k c * ((unitX k : Gm k))^n = (u : Gm k)^2 * ((unitX k : Gm k)) := by
  obtain ⟨m,rfl⟩ := ho
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0< (2:ℕ))
  have hn : w ≠ 0 := by rintro rfl; simp at hw; exact hc hw.symm
  have hu := (isUnit_iff_ne_zero.mpr hn).map (incl k)
  refine ⟨hu.unit * (unitX k)^m,?_⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val,IsUnit.unit_spec,mul_pow,← map_pow,hw,← pow_mul,
    mul_comm m 2,pow_succ,mul_assoc]
theorem gmOdd (c : k) (hc : c ≠ 0) {n : ℕ} (ho : Odd n) :
    ∃ E : B (incl k c * ((unitX k : Gm k))^n) ≃+* Gm k, ∀ z : k, E (ι _ (incl k z)) = incl k z := by
  obtain ⟨u,h⟩ := factorOdd c hc ho
  let e := twist _ _ u h
  refine ⟨e.trans (gmCover k),fun z => ?_⟩
  have eq : e (ι _ (incl k z)) = ι ((unitX k : Gm k)) (incl k z) := DFunLike.congr_fun (twist_ι _ _ u h) (incl k z)
  rw [RingEquiv.trans_apply,eq,gmCover_c]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClassPull
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped AlgebraicGeometry.Etale MonoidalCategory CategoryTheory.Functor
open AstraGWX
namespace AstraOrient
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ]
    {X Y X' Y' : Scheme.{0}} {p : X ⟶ Y} {b : Y ⟶ X} [HasCompactification p] [IsFinite b]

set_option maxHeartbeats 800000 in
abbrev Supports (p : X ⟶ Y) (b : Y ⟶ X) [HasCompactification p] [IsFinite b] (n : ℤ) :=
  ∃ z : (sing Λ X).obj ((b)_*[(ModuleCat.{1} Λ)].obj (𝟙_ _)) ⟶ ((sing Λ X).obj (𝟙_ _))⟦n⟧, IsIso (R(p)_![(ModuleCat.{1} Λ)].map z)
set_option maxHeartbeats 800000 in
theorem pull {p' : X' ⟶ Y'} {b' : Y' ⟶ X'} [HasCompactification p'] [IsFinite b'] [QuasiCompact p']
    {x : X' ⟶ X} {y : Y' ⟶ Y} (sq : IsPullback x p' p y) (sb : IsPullback y b' b x)
    {n : ℤ} (h : Supports Λ p b n) : Supports Λ p' b' n := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨e⟩ := AstraK2.finiteBC Λ sb
  let G := (x)^*[(ModuleCat.{1} Λ)]
  let F := D(G)
  let a := ((G.mapDerivedCategorySingleFunctor 0).app _) ≪≫ (sing Λ X').mapIso e
  let d := ((G.mapDerivedCategorySingleFunctor 0).app _) ≪≫
    (sing Λ X').mapIso (Functor.Monoidal.εIso G).symm
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  let i := (asIso (rightDerivedLowerShriekBaseChangeMap Λ sq)) ≪≫
    Functor.isoWhiskerRight (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} Λ) x) (R(p')_![(ModuleCat.{1} Λ)])
  have hz' : IsIso (R(p')_![(ModuleCat.{1} Λ)].map (F.map z)) :=
    (NatIso.isIso_map_iff i z).mp (by exact (inferInstance : IsIso (L((y)^*[(ModuleCat.{1} Λ)]).map (R(p)_![(ModuleCat.{1} Λ)].map z))))
  let r := (F.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso d
  exact ⟨a.inv ≫ F.map z ≫ r.hom,by rw [Functor.map_comp,Functor.map_comp];infer_instance⟩

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientTower
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section

universe gouIAstraOrientTower0u gouIAstraOrientTower0v
noncomputable local instance gouOrientTowerLocal1 (coeff : Type gouIAstraOrientTower0v) [Category.{gouIAstraOrientTower0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientTower0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientTower0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
noncomputable local instance gouOrientTowerLocal2 (coeff : Type gouIAstraOrientTower0v) [Category.{gouIAstraOrientTower0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientTower0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientTower0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance gouOrientTowerLocal3 (coeff : Type gouIAstraOrientTower0v) [Category.{gouIAstraOrientTower0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientTower0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientTower0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).IsTriangulated :=
  astraRStarTriangulated coeff fg
noncomputable local instance gouOrientTowerLocal4 (coeff : Type gouIAstraOrientTower0v) [Category.{gouIAstraOrientTower0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientTower0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientTower0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg
variable (Λ : Type 1) [CommRing Λ] [Finite Λ]
    {X Y Z : Scheme.{0}} {p : X ⟶ Y} {b : Y ⟶ X} [HasCompactification p] [IsFinite b]
    {q : Y ⟶ Z} {c : Z ⟶ Y} [HasCompactification q] [IsFinite c]

set_option maxHeartbeats 1050000 in
theorem compMap {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) [HasCompactification f]
    [HasCompactification g] [HasCompactification (f ≫ g)]
    {K L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ))} (z : K ⟶ L) :
    IsIso (R(f ≫ g)_![(ModuleCat.{1} Λ)].map z) ↔ IsIso (R(g)_![(ModuleCat.{1} Λ)].map (R(f)_![(ModuleCat.{1} Λ)].map z)) := by
  obtain ⟨e⟩ := nonempty_iso_rightDerivedLowerShriek_comp Λ f g
  exact NatIso.isIso_map_iff e z
set_option maxHeartbeats 1050000 in
theorem tower [HasCompactification (p ≫ q)] (e : b ≫ p = 𝟙 Y) {n m : ℤ}
    (h : Supports Λ p b n) (u : Supports Λ q c m) :
    Supports Λ (p ≫ q) (c ≫ b) (n+m) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := u
  let r := p ≫ q
  have hb : b ≫ r = q := by rw [show r = p ≫ q from rfl,← Category.assoc,e,Category.id_comp]
  have : HasCompactification (b ≫ r) := by rw [hb];infer_instance
  have hw' : IsIso (R(r)_![(ModuleCat.{1} Λ)].map (R(b)_![(ModuleCat.{1} Λ)].map w)) := by
    apply (compMap Λ b r w).mp
    have hh : ∀ (f : Y ⟶ Z) [HasCompactification f], f = q → IsIso (R(f)_![(ModuleCat.{1} Λ)].map w) := by
      intro f _ hf
      subst f
      exact hw
    exact hh _ hb
  have hz' : IsIso (R(r)_![(ModuleCat.{1} Λ)].map z) :=
    (compMap Λ p q z).mpr (by infer_instance)
  have hs : IsIso (R(r)_![(ModuleCat.{1} Λ)].map (z⟦m⟧')) :=
    (NatIso.isIso_map_iff ((R(r)_![(ModuleCat.{1} Λ)]).commShiftIso m) z).mpr
      (show IsIso ((shiftFunctor _ m).map (R(r)_![(ModuleCat.{1} Λ)].map z)) from inferInstance)
  obtain ⟨a⟩ := finTotal Λ c b (𝟙_ _)
  let d := (R(b)_![(ModuleCat.{1} Λ)].commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso (propPush Λ b (𝟙_ _))
  let l := (shiftFunctorAdd _ n m).symm.app ((sing Λ X).obj (𝟙_ _))
  exact ⟨(propPush Λ (c ≫ b) (𝟙_ _)).inv ≫ a.hom ≫ R(b)_![(ModuleCat.{1} Λ)].map w ≫ d.hom ≫ z⟦m⟧' ≫ l.hom,
    by simp only [Functor.map_comp]; infer_instance⟩

end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceDeck
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AstraDiff
namespace AstraK2
noncomputable section

variable {R : Type} [CommRing R] (d : R) {Y : Scheme} (j : Y ⟶ sp R)
set_option maxHeartbeats 850000 in
theorem πonto : Function.Surjective (π d j) := by
  intro x
  obtain ⟨u⟩ := AstraK2.inhabited d j (Y.algClosurePoint x)
  let p := IsLocalRing.closedPoint (AlgebraicClosure (Y.residueField x))
  exact ⟨u.val p,(congrArg (fun w : Spec (.of (AlgebraicClosure (Y.residueField x))) ⟶ Y => w p) u.2).trans (Y.algClosurePoint_base x p)⟩
set_option maxHeartbeats 850000 in
theorem πfields : DeckOverFields (π d j) (deck d j) := by
  intro K _ u v he
  rcases transitive d j (u ≫ π d j) ⟨u,rfl⟩ ⟨v,he.symm⟩ with e|e
  · exact Or.inl (congrArg Subtype.val e)
  · exact Or.inr e
set_option maxHeartbeats 850000 in
theorem quotientDeck : QuotDeck (cm (π d j)) (cm (deck d j)) :=
  quotientOfFields _ _ (πonto d j) (deckπ d j) (deckSq d j) (πfields d j)

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPolyCompact
section
section
open AlgebraicGeometry CategoryTheory AstraGWX AstraHermite
namespace AstraK2
noncomputable section

set_option maxHeartbeats 600000 in
theorem compactAff (Ω : Type) [Field Ω] (J : Type) [Finite J] :
    HasCompactification (aC Ω J) := by
  have := ftC Ω J
  exact HasCompactification.of_isQuasiAffine _

set_option maxHeartbeats 600000 in
theorem compactPolynomial {Ω : Type} [Field Ω] {J : Type} {r : ℕ}
    (E : MvPolynomial (Fin r) Ω ≃+* Polynomial (MvPolynomial J Ω)) :
    HasCompactification (sm (E.symm.toRingHom.comp
      (Polynomial.C : MvPolynomial J Ω →+* Polynomial (MvPolynomial J Ω)))) := by
  let f := E.symm.toRingHom.comp (Polynomial.C : MvPolynomial J Ω →+* Polynomial (MvPolynomial J Ω))
  have : LocallyOfFiniteType (sm f) := by
    rw [sm,HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    apply RingHom.FiniteType.comp_surjective _ E.symm.surjective
    exact RingHom.finiteType_algebraMap.2
      (inferInstance : Algebra.FiniteType (MvPolynomial J Ω) (Polynomial (MvPolynomial J Ω)))
  exact HasCompactification.of_isQuasiAffine (sm f)

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open GouGWXOnePointD1FactorAndDescent GouGWXOnePointSheafComplex
open scoped AlgebraicGeometry.Etale MonoidalCategory
namespace AstraTracePower
noncomputable section

variable (Λ : Type 1) [CommRing Λ] {U I : Scheme} (f : U ⟶ I) [IsFinite f] (g : U ⟶ U) [IsFinite g]
    (hg : g ≫ f = f)
    (hs : g ≫ g = 𝟙 _)
    (hne : ∀ x : I, Nonempty (Scheme.Hom.GeometricFiber f (I.algClosurePoint x)))
    (htrans : ∀ (x : I) (u v : Scheme.Hom.GeometricFiber f (I.algClosurePoint x)),
      v = u ∨ v.1 = u.1 ≫ g)

set_option maxHeartbeats 2000000 in
abbrev ε := Functor.LaxMonoidal.ε (f)_*[(ModuleCat.{1} Λ)]
set_option maxHeartbeats 2000000 in
abbrev τ := Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) f g hg
set_option maxHeartbeats 2000000 in
abbrev d := 𝟙 ((f)_*[(ModuleCat.{1} Λ)].obj (𝟙_ _)) - τ Λ f g hg
omit [IsFinite f] [IsFinite g] in
include hs in
set_option maxHeartbeats 2000000 in
lemma tauSq : τ Λ f g hg ≫ τ Λ f g hg = 𝟙 _ := by
  unfold τ
  rw [← Etale.lowerStarConstantSheafEndOfOver_comp]
  exact Etale.lowerStarConstantSheafEndOfOver_of_eq_id f _ hs _
omit [IsFinite f] [IsFinite g] in
include hs in
set_option maxHeartbeats 2000000 in
lemma sq : d Λ f g hg ≫ d Λ f g hg = (2 : ℕ) • d Λ f g hg := by
  unfold d
  rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id,
    tauSq Λ f g hg hs, two_smul, ← sub_neg_eq_add, neg_sub]

include hs hne htrans in
set_option maxHeartbeats 2000000 in
theorem tracePair : ∃ tr : (f)_*[(ModuleCat.{1} Λ)].obj (𝟙_ _) ⟶ 𝟙_ _,
    tr ≫ ε Λ f = 𝟙 _ + τ Λ f g hg ∧ ε Λ f ≫ tr = (2 : ℕ) • 𝟙 _ := by
  let H := isLimit_kernelFork_S2Invariants (Λ := Λ) f g hg hne htrans
  have h : (𝟙 _ + τ Λ f g hg) ≫ d Λ f g hg = 0 := by
    unfold d
    rw [Preadditive.add_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id,
      tauSq Λ f g hg hs, ← neg_sub, neg_add_cancel]
  obtain ⟨tr,ht⟩ := KernelFork.IsLimit.lift' H _ h
  change tr ≫ ε Λ f = 𝟙 _ + τ Λ f g hg at ht
  have hm : Mono (ε Λ f) := mono_of_isLimit_fork H
  refine ⟨tr,ht,?_⟩
  have hz := ε_comp_sub_involution_eq_zero (Λ := Λ) f g hg
  change ε Λ f ≫ d Λ f g hg = 0 at hz
  unfold d at hz
  rw [Preadditive.comp_sub,Category.comp_id,sub_eq_zero] at hz
  rw [← cancel_mono (ε Λ f),Category.assoc,ht, Preadditive.comp_add,Category.comp_id,
    ←hz, two_smul, Preadditive.add_comp,Category.id_comp]


end
end AstraTracePower

end
end
