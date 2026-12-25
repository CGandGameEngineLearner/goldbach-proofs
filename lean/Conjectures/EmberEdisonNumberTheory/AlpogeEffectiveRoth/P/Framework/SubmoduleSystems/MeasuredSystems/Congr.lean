module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.CauchySeqTendstoConstNhds
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.SurjectiveIff

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : MeasuredSubmoduleSystem.{u} R) : M.toSubmoduleSystem.RealZMODCondition where
  le A B := M.rel A B = 0
  of_le := M.rel_eq_zero_of_le
  trans {_ _ A B C} h h' := le_zero_iff.1 ((relBound_2 M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((relBound_7 M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((relLeENNReal M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((relBound_5 M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((relBound_8 M t _ _).trans h.le)

theorem relBound_63 {M : MeasuredSubmoduleSystem.{u} R} {A A' B B' : M.toSubmoduleSystem.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (relBound_2 M A A' B).trans (add_le_add le_rfl (relBound_2 M A' B' B))

theorem infEqLeftInfLeRight {M : MeasuredSubmoduleSystem.{u} R} {N : SubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : SubmoduleSystemRelSubRelMapData_2 N r where
  relEqZero {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.appIdentity, hr, M.rel_eq_zero_of_le inf_le_right]
  hRelIdentity {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.appIdentity, hr, hr, M.rel_inf]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.appIdentity, ← φ.appIdentity, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.app_map, ← φ.appIdentity_3, ← φ.app_comap, hr, hr, M.rel_map]

theorem appFilterIff {M N : MeasuredSubmoduleSystem.{u} R} (hM : M.IsComplete) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.IsComplete :=
  cauchySeqTendstoConstNhds fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := existsLimSig hM (A := A) (by simpa only [cauchySeqIffRel, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [filterIff, ← hA, hr] using hB⟩

theorem surjectiveEqRel (M : MeasuredSubmoduleSystem.{u} R) (h : M.IsComplete) : ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toSubmoduleSystem.surjectiveIff (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (relBound_63 ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (relBound_63 ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : MeasuredSubmoduleSystem.{u} R := .subringLinearMap N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (infEqLeftInfLeRight φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, appFilterIff (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : SubmoduleSystem.{u} R} {N : MeasuredSubmoduleSystem.{u} R} {P : CompleteMeasuredSubmoduleSystem.{u} R} {φ : M.Hom N.toSubmoduleSystem} {ψ : M.Hom P.toSubmoduleSystem} {c : ℝ≥0}

theorem subGtApp_2 (hφ : ∀ B : N.toSubmoduleSystem.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.toSubmoduleSystem.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendstoGtMul_3 {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem subGtApp (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toSubmoduleSystem.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toSubmoduleSystem.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have rangeBound_2 : CauchySeq fun n => ψ.app ι (A₀ n) := cauchySeqIffRel.2 fun ε hε => by
    have lim := tendstoGtMul_3 c (tendstoGtRel (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [relEqZero_2, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := existsLimSig P.complete rangeBound_2
  refine ⟨C, fun A hA => filterIff.2 ?_⟩
  have isOpenMemTarget : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, edistEqRel, h, ← mul_add, relEqZero_2, add_zero, mul_zero] using tendstoGtMul_3 c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [edistEqRel] using isOpenMemTarget.add (filterIff.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem appEqRel (hφ : ∀ ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => subGtApp_2 (hφ ι)
  choose f hf using fun ι [Fintype ι] B => subGtApp (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    bEqC_2 (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine bEqC_2 (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendstoGt_11 hA hB)) ?_
            simpa using tendstoGt_11 (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine bEqC_2 (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendstoGt_2 hA hB)) ?_
            simpa using tendstoGt_2 (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      app_map {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine bEqC_2 (hf κ _ (fun n => (A n).map t) (by simpa only [φ.app_map] using tendstoGt_4 t hA)) ?_
        simp only [ψ.app_map]
        exact tendstoGt_4 t (hf ι X A hA)
      app_comap {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine bEqC_2 (hf ι _ (fun n => (A n).comap t)
          (by simpa only [φ.app_comap] using tendstoGtComapSubmodule t hA)) ?_
        simp only [ψ.app_comap]
        exact tendstoGtComapSubmodule t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => SubmoduleSystem.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendstoGtRel (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendstoGtMul_3 c (tendstoGtRel hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine bEqC_2 ?_ (hf ι X A hA)
    simpa only [filterIff, ← ext', scale, ← mul_add, mul_zero] using tendstoGtMul_3 c (filterIff.1 hA)
end Extend

end ArithmeticProofFramework.RelAddEdistTheory
