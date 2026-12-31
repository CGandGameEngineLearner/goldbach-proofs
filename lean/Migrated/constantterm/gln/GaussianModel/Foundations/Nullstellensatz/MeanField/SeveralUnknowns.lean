-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Nullstellensatz.Spins.Basic
import GaussianModel.Foundations.Statement.Nullstellensatz.ClosedSystems

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Mean
open Galois Set Filter Topology Equiv Lin.Sub

variable {K L : Lin} [Tensor K] [Tensor L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S T B : Set Site} {X X' : L.Sub ι}

def Reach (B : Set Site) (X X' : L.Sub ι) : Prop := ∀ Z, On Bᶜ Z → X ≤ Z → X' ≤ Z

theorem on_of_le_perm (c : T.Countable) (h : ∀ g : Perm Site, (∀ s ∈ T, g s = s) → X ≤ perm g X) : On T X :=
  (on_iff c).2 fun g f => (h g f).antisymm' (by simpa using (perm g).mono (h g⁻¹ fun s m => g.symm_apply_eq.2 (f s m).symm))

theorem on_compl_perm {g : Perm Site} (o : On Bᶜ X) (f : ∀ s ∈ B, g s = s) : On Bᶜ (perm g X) := by
  have := On.image o g; rwa [g.image_compl, Site.image_of_fix f] at this

theorem exists_hull [Complete K] (j : SitedFieldEmbedding K L) (c : T.Countable) (o : On T X) (l : B ⊆ T) :
    ∃ H, On (T \ B) H ∧ X ≤ j H ∧ ∀ Z, On Bᶜ Z → X ≤ j Z → H ≤ Z := by
  obtain ⟨H, p, h⟩ : ∃ H, IsLeast {Z | On Bᶜ Z ∧ X ≤ j Z} H := ⟨Flag.glb fun Z : {Z // On Bᶜ Z ∧ X ≤ j Z} => Z.1,
    ((On.closed _ _).inter (isClosed_le continuous_const j.continuous)).mem_of_tendsto (Flag.tendsto_finset_inf_glb _) (.of_forall fun _ =>
      ⟨Class.finsetInf (On Bᶜ) fun Z _ => Z.2.1, by simp +contextual⟩), fun Z m => Flag.glb_le Subtype.val ⟨Z, m⟩⟩
  exact ⟨H, On.inter (on_of_le_perm c fun g f => h ⟨on_compl_perm p.1 fun s m => f s (l m), by simpa [On.fixed o f] using (perm g).mono p.2⟩) p.1,
    p.2, fun Z a b => h ⟨a, b⟩⟩

theorem Reach.product [Complete L] (h : Reach B X X') {t : L.Sub ι → L.Sub κ → L.Sub μ} (p : IsProduct Indep t) {A}
    (c : Continuous (t · A)) (e : ∀ g X, perm g (t X A) = t (perm g X) (perm g A)) (o : On T X) (a : On Tᶜ A) (l : B ⊆ T) : Reach B (t X A) (t X' A) := by
  intro Z z le
  obtain ⟨U, lU, cU, a⟩ := On.exists_countable a; obtain ⟨V, lV, cV, z⟩ := On.exists_countable z
  obtain ⟨M, m, k⟩ : ∃ M, IsGreatest {Y | On Uᶜ Y ∧ t Y A ≤ Z} M := ⟨Flag.lub fun Y : {Y // On Uᶜ Y ∧ t Y A ≤ Z} => Y.1,
    ((On.closed _ _).inter (isClosed_le c continuous_const)).mem_of_tendsto (Flag.tendsto_lub _) (.of_forall fun _ =>
      ⟨Class.finsetSup (On Uᶜ) fun Y _ => Y.2.1, (p.finsetSup fun Y _ => (On.indep_compl a Y.2.1).symm).trans_le (Finset.sup_le fun Y _ => Y.2.2)⟩),
    fun Y m => Flag.le_lub Subtype.val ⟨Y, m⟩⟩
  refine (p.mono (h M (On.mono (on_of_le_perm (cU.union cV) fun g f => ?_) (union_subset (lU.trans (compl_subset_compl.2 l)) lV))
    (k ⟨On.mono o (subset_compl_comm.1 lU), le⟩)) le_rfl).trans m.2
  replace f s m : g⁻¹ s = s := g.symm_apply_eq.2 (f s m).symm
  have := (perm g⁻¹).mono m.2
  rw [e, On.fixed (On.inl a) f, On.fixed (On.inr z) f] at this
  simpa using (perm g).mono (k ⟨on_compl_perm m.1 fun s m => f s (.inl m), this⟩)

variable {J : Type} {α : J → Type} [∀ a, Finite (α a)] (P : Spins) {X X' X'' : ∀ a, L.Sub (α a)}

end GaussianFoundations.Nullstellensatz.Mean
