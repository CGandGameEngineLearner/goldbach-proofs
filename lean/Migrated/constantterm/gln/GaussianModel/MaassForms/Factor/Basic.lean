-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Curve.Values
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.RichFields.Complement
import GaussianModel.MaassForms.RichFields.PointCalculus

noncomputable section
namespace Maass.Factor
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

section Lattice
variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {a b c : α}

theorem excess_sup_left₃ (a b c : α) : exc (a ⊔ b) c = exc a (b ⊔ c) + exc b c := by simp [exc, sup_assoc]

theorem excess_inf_right_of_le (b : α) (l : a ≤ c) : exc a (b ⊓ c) = exc a b := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm b, ← inf_assoc, inf_of_le_left l]

theorem excess_finset_inf_le [OrderTop α] {I : Type*} (a : α) (s : Finset I) (b : I → α) : exc a (s.inf b) ≤ ∑ i ∈ s, exc a (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons i s _ ih => rw [Finset.inf_cons, Finset.sum_cons]; exact (excess_inf_le₂ ..).trans (by gcongr)

end Lattice

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {N M A B : Ω.Sub Unit}

theorem excess_inf_sup_eq_mul₃ (i : Indep N M ∧ Indep N B ∧ Indep A M ∧ Indep A B) : exc (N ⊓ M) (A ⊔ B) = exc N A * exc M B := by
  obtain ⟨_, _, _, _⟩ := i
  have h := exc_pow_sup_inf_pow (X := N) (X' := A) (Q := M ⊔ B) (Q' := B) (by sites) (by sites) (by sites) (by sites) le_sup_right
  simp only [pow_unit] at h
  rw [← excess_inf_right_of_le (c := M ⊔ B) _ (inf_le_right.trans le_sup_left), sup_comm A, sup_inf_assoc_of_le _ le_sup_right]
  rw [Indep.inf_sup (R := N) ‹_› ‹_›, sup_comm (N ⊓ M), ← sup_assoc, sup_of_le_left (inf_le_right : N ⊓ B ≤ B), sup_comm B (N ⊓ M), excess_sup_left₃] at h
  simpa [exc] using h

variable [Points G P] {C : Curve Ω G P} {T T' : Frame Ω G P} {u : Ultrafilter Site}

open Sites in
theorem avoids_K (E) (h : ¬Hits u T.sites) : Avoids u (T.K E) := ⟨_, h, T.on_K E⟩
grind_pattern avoids_K => Sites.Avoids u (T.K E)

open Sites in
theorem avoids_D [Complete Ω] (ψ) (h : ¬Hits u T.sites) (h' : ¬Hits u T'.sites) : Avoids u (T.D T' ψ) :=
  ⟨_, fun m => (hits_union.1 m).elim h h', T.on_D T' ψ⟩
grind_pattern avoids_D => Sites.Avoids u (T.D T' ψ)

open Sites in
theorem avoids_Γ [Complete Ω] (v : C.Var) (h : ¬Hits u T.sites) : Avoids u A → Avoids u (v.Γ T A) :=
  fun ⟨_, h', o⟩ => ⟨_, fun m => (hits_union.1 m).elim h h', v.on_Γ T o⟩
grind_pattern avoids_Γ => Sites.Avoids u (v.Γ T A)

scoped macro "apart" : tactic =>
  `(tactic| (repeat' with_reducible apply And.intro) <;> sites using [usr avoids_K, usr avoids_D, usr avoids_Γ, = Frame.sub_sites])

def late (F : C.Ground) : Filter (Frame Ω G P) := comap Frame.width atTop ⊓ comap Frame.sites cocountable.smallSets ⊓ 𝓟 F.frames

variable {F F' : C.Ground}

theorem eventually_wideFrames_iff {p : Frame Ω G P → Prop} :
    (∀ᶠ T in late F, p T) ↔ ∃ (w : ℝ) (R : Set Site), R.Countable ∧ ∀ T ∈ F.frames, w ≤ T.width → Disjoint T.sites R → p T := by
  rw [late, (((atTop_basis.comap _).inf (cocountable.basis_sets.smallSets.comap _)).inf_principal _).eventually_iff]
  refine ⟨fun ⟨⟨w, R⟩, c, h⟩ => ⟨w, Rᶜ, mem_cocountable.1 c.2, fun T m l d => h ⟨⟨l, Set.disjoint_compl_right_iff_subset.1 d⟩, m⟩⟩,
    fun ⟨w, R, c, h⟩ => ⟨⟨w, Rᶜ⟩, by simpa [mem_cocountable], fun T m => h T m.2 m.1.1 (Set.subset_compl_iff_disjoint_right.1 m.1.2)⟩⟩

instance : (late F).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h =>
  let ⟨w, _, c, h⟩ := eventually_wideFrames_iff.1 h
  let ⟨T, m, e, d⟩ := F.exists_frame w c
  ⟨T, h T m e.ge d⟩

end Maass.Factor
