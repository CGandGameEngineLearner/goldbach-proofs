
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Faces
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Mono
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Simple


namespace LanglandsGroups.HigherRankBT.Building
open Weyl
noncomputable section

variable {n : ℕ} {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  {π : R} (hp : Irreducible π) {i j : Fin n}

/-- The simple root i → j omits the vertex obtained after n−1−i steps of the
standard decreasing lattice chain. The affine root omits the base vertex. -/
def omitted (i : Fin n) : Fin n := ⟨n-1-i.val, by omega⟩

private theorem simple_cut (s : Simple i j) (k : Fin n) :
    (∀ a : Fin n, cut k.val a - cut k.val (back (refl i j) a) ≤ -weight (refl i j) a) ↔
      k ≠ omitted i := by
  simp only [back_refl,weight_refl]
  have ne := s.ne
  unfold Simple at s
  constructor
  · intro h he
    have hi := h i
    have hj := h j
    rw [Equiv.swap_apply_left] at hi
    rw [Equiv.swap_apply_right] at hj
    unfold cut at hi hj
    have hz : k.val = n-1-i.val := congrArg Fin.val he
    split_ifs at hi hj <;> omega
  · intro he a
    have hz : k.val ≠ n-1-i.val := fun e => he (Fin.ext e)
    rcases eq_or_ne a i with rfl | hi
    · rw [Equiv.swap_apply_left]
      unfold cut
      split_ifs <;> omega
    rcases eq_or_ne a j with rfl | hj
    · rw [Equiv.swap_apply_right]
      unfold cut
      split_ifs <;> omega
    simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi,hj]

/-- Each simple reflection fixes precisely the subfaces of its own panel. -/
theorem simple_face (s : Simple i j) (J : Set (Fin n)) :
    mono F hp (refl i j) ∈ faceFix hp F J ↔ omitted i ∉ J := by
  let m := mono F hp (refl i j)
  have e : m⁻¹ = m := by unfold m; rw [← map_inv,s.inv]
  have criterion (k a : Fin n) :
      Level π (cut k.val a - cut k.val (back (refl i j) a)) (m.val a (back (refl i j) a)) ↔
        cut k.val a - cut k.val (back (refl i j) a) ≤ -weight (refl i j) a := by
    unfold m
    rw [mono_apply,ite_eq_left rfl]
    simpa using level_unit (F := F) hp (cut k.val a - cut k.val (back (refl i j) a))
      (-weight (refl i j) a) 1
  rw [faceFix_criterion]
  constructor
  · intro h hk
    exact (simple_cut s (omitted i)).mp (fun a => (criterion _ _).mp
      (h _ hk m (Set.mem_insert _ _) _ _)) rfl
  · intro h k hk b hb a c
    have H : b = m := by
      rcases hb with h'|h'
      · exact h'
      · exact (Set.mem_singleton_iff.mp h').trans e
    subst b
    by_cases hc : back (refl i j) a = c
    · subst c
      exact (criterion _ _).mpr ((simple_cut s k).mpr (fun ek => h (ek ▸ hk)) a)
    unfold m
    rw [mono_apply, ite_eq_right hc]
    exact Level.zero _ _

/-- Pulling the face stabilizer back to GLₙ(O) always adds the base vertex. -/
theorem parahoric_image [NeZero n] (J : Set (Fin n)) :
    (parahoric F hp J).map (embed F) = faceFix hp F (insert 0 J) := by
  have e : parahoric F hp J = parahoric F hp (insert 0 J) := by
    ext a
    rw [mem_parahoric, mem_parahoric]
    constructor
    · intro h k hk
      rcases hk with rfl | hk
      · change chain hp _ 0 = chain hp _ 0
        rw [chain_start,chain_start]
        simpa using lattice_change (1 : G n F) a
      · exact h k hk
    · exact fun h k hk => h k (Set.mem_insert_of_mem _ hk)
  rw [e,faceFix_eq_map hp _ (Set.mem_insert _ _)]

theorem simple_parahoric [NeZero n] (s : Simple i j) (J : Set (Fin n)) :
    mono F hp (refl i j) ∈ (parahoric F hp J).map (embed F) ↔
      omitted i ≠ 0 ∧ omitted i ∉ J := by
  rw [parahoric_image, simple_face hp s]
  simp

end
end LanglandsGroups.HigherRankBT.Building
