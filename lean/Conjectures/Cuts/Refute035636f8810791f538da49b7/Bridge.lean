import Conjectures.Cuts.Refute035636f8810791f538da49b7.End
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.RowControl

/-!
The normalization is from JG08 by fyyyaug and JD04 by wcwishson.
We use the indexing argument of WeightedRowLoss by carl-joseph-lee
to get a family of genuinely distinct short representatives.
-/

open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.OG2
open TapeRigidity.JD04

private lemma pack {G : Type} [AddCommGroup G] {a : ℕ → G} {M : Family} {c : Block → Block}
    {L : Block} (count : M.card = 175) (dom : M.image c ⊆ pts.powerset)
    (short : ∀ U ∈ M.image c, U.card ≤ 85) (recov : Indexed M c)
    (laws : neutral (M.image c) a) (z : (blank a).card ≤ 48)
    (lost : L ⊆ rows) (ll : L.card = 11) (dis : Disjoint L par)
    (ls : 2 * (L.image owner).card + (L ∩ pairs).card = 28)
    (retained : ∀ i ∈ rows, i ∉ L → row i ∈ M.image c) : False := by
  have kept : ∀ p ∈ par, p ∉ L := fun _ hp hl => disjoint_left.mp dis hl hp
  have budget : L.card ≤ 27 := by omega
  have inj := no_collision count dom recov budget retained
  have nh := (card_image_of_injOn inj).trans count
  have strict : Sparse pts (M.image c) := by
    intro S hs w v pw sw pv sv eq
    obtain ⟨E,e,rfl⟩ := mem_image.mp hs
    apply recov E e w v pw sw pv sv
    intro U hu
    obtain ⟨ne,h⟩ := mem_erase.mp hu
    exact eq _ (mem_erase.mpr ⟨fun f => ne (inj h e f),mem_image_of_mem c h⟩)
  have len : 3 ≤ pts.card := by rw [pcard];decide
  have g : Live (M.image c) L :=
    ⟨⟨dom,short,fun p hp => retained p (par_rows hp) (kept p hp),
      fourFree (card_pos.mp (by omega)) dom (by rw [nh,pcard]) (strict.strict len)⟩,
      nh,strict,lost,budget,kept,retained⟩
  exact impossible g laws z ll ls

private lemma stripe {f : ℕ → ℕ} {U : Block} (h : JEight.silent f U) :
    (∑ x ∈ U, label f x) = 0 := by
  funext k
  rw [Finset.sum_apply]
  exact h k

private lemma properties {f : ℕ → ℕ} {M : Family} {c : Block → Block}
    (n : ∀ s ∈ M, c s ⊆ JRSeven.D ∧ (c s).card ≤ 85)
    (z : ∀ s ∈ M, JEight.silent f (c s)) :
    M.image c ⊆ pts.powerset ∧ (∀ U ∈ M.image c, U.card ≤ 85) ∧
    neutral (M.image c) (label f) := by
  refine ⟨?_,?_,?_⟩
  · intro U hu
    obtain ⟨s,h,rfl⟩ := mem_image.mp hu
    exact mem_powerset.mpr (n s h).1
  · intro U hu
    obtain ⟨s,h,rfl⟩ := mem_image.mp hu
    exact (n s h).2
  · intro U hu
    obtain ⟨s,h,rfl⟩ := mem_image.mp hu
    exact stripe (z s h)

theorem reject (f : ℕ → ℕ) (hQ : pts.image f = rowset)
    (hf : Set.InjOn f (↑pts : Set ℕ)) (M : Family) (hs : M ⊆ (range 169).powerset)
    (count : M.card = 175) (L : Block) (lost : L ⊆ rows)
    (ll : L.card = 11) (dis : Disjoint L par)
    (ls : 2 * (L.image owner).card + (L ∩ pairs).card = 28)
    (ok : ∀ i ∈ rows, i ∉ L → ∃ V ∈ M, JEight.matchesAt f i V)
    (hr : JEight.actual rowset M) : False := by
  obtain ⟨dom,short,laws⟩ := properties (JEight.canonicalNorm f M)
    (JEight.canonicalSilent hQ hf hs)
  apply pack count dom short (indexed hQ hf hr) laws (smallBlank hQ hf) lost ll dis ls
  intro i hi hn
  obtain ⟨s,sm,m⟩ := ok i hi hn
  exact mem_image.mpr ⟨s,sm,(JEight.canonicalRep hQ hf i hi s m).trans (convertRow i hi).symm⟩

end TapeRigidity.OG2
