-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Variety.Hull.Product
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace Maass.Pairs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {N A K : Ω.Sub ι} {N' A' : Ω.Sub κ} {Q : Ω.Sub Unit} {Λ : ℝ}

theorem hull_le_of_op (l : 0 ≤ Λ) (g : Ω.Sub ι → Ω.Sub κ) (c : ∀ K, k K → k (g K)) (e : ∀ X Y, exc (g X) (g Y) ≤ exc X Y) (n : N' ≤ g N) (a : g A ≤ A') :
    rawHull k Λ N' A' ≤ rawHull k Λ N A :=
  (unnormalisedHull_mono l le_rfl n a).trans <| le_rawHull fun K h => (rawHull_le l (c K h)).trans (by grw [e, e])

theorem hull_map (l : 0 ≤ Λ) (f : Mat ι κ) : rawHull k Λ (N.map f) A' = rawHull k Λ N (A'.comap f) :=
  (hull_le_of_op l (·.map f) (fun _ => k.map) (excess_map_le₃ f) le_rfl (map_le_iff.2 le_rfl)).antisymm
    (hull_le_of_op l (·.comap f) (fun _ => k.comap) (excess_comap_le₄ f) (map_le_iff.1 le_rfl) le_rfl)

theorem hull_pack {Ψ : Ω.Sub (ι ⊕ κ)} (l : 0 ≤ Λ) (p : Packs Ψ Q) (c : k Ψ) : rawHull k Λ (pack Ψ N) (pack Ψ A) = rawHull k Λ (N ⊓ Q.pow ι) A := by
  refine (hull_le_of_op l (pack Ψ) (fun _ => k.pack c) (fun X Y => ?_) (p.pack_inf_base N).ge le_rfl).antisymm
    (hull_le_of_op l (unpack Ψ) (fun _ => k.unpack c) (fun _ _ => (p.exc_unpack_unpack ..).le) (p.unpack_pack N).ge ((p.unpack_pack A).trans_le inf_le_left))
  rw [← p.exc_unpack_unpack, p.unpack_pack, p.unpack_pack]
  have := Hulls.excess_submodular₄ X Y (Q.pow ι) (Q.pow ι)
  rw [excess_self₃] at this; linarith [exc_nonneg (X ⊔ Q.pow ι) (Y ⊔ Q.pow ι)]

theorem of_prod {P : Class Ω} (h : P (N.prod N')) : P N ∧ P N' :=
  ⟨by convert P.comap (f := .inl) h; ext; simp, by convert P.comap (f := .inr) h; ext; simp⟩

theorem hull_inf_pow_le {S : Set Site} (l : 0 ≤ Λ) (c : S.Countable) (n : On Sᶜ N) (a : On Sᶜ A) (q : k Q) (o : On S Q) :
    rawHull k Λ (N ⊓ Q.pow ι) A ≤ rawHull k Λ N A * rk Q := by
  have : Nonempty {K : Ω.Sub ι // k K} := ⟨⊤, k.top⟩
  nth_rw 2 [rawHull]; rw [Real.iInf_mul_of_nonneg (rk_nonneg Q)]
  refine le_ciInf fun ⟨K, h⟩ => ?_
  obtain ⟨g, f, off⟩ := exists_perm_off_family c (X := ![N, A]) (Fin.forall_fin_two.2 ⟨n, a⟩) fun _ : Unit => K
  have i := off (); have fn : perm g N = N := f 0; have fa : perm g A = A := f 1
  grw [unnormalisedHull_mono l le_rfl le_rfl (inf_le_left (b := Q.pow ι)), rawHull_le l (k.inf (k.perm_mem g h) (k.pow q))]
  rw [excess_inf_pow₃ (by sites) (by sites), excess_inf_pow₃ (by sites) (by sites), ← (perm g).excess_hom_eq N K, ← (perm g).excess_hom_eq K A, fn, fa]; linarith

theorem hull_inf_pow [Complete Ω] (r : k.Rich) (l : 0 ≤ Λ) (n : Indep N Q) (a : Indep A Q) (q : k Q) :
    rawHull k Λ (N ⊓ Q.pow ι) A = rawHull k Λ N A * rk Q := by
  obtain ⟨T, S, t, c, d, x, o⟩ := Indep.exists_countable (X := N.prod A) (Y := Q) (by sites)
  obtain ⟨x, y⟩ := of_prod x
  obtain ⟨P, p, off, h⟩ := r.exists_isCompl_off (le_baseConstantPart q) t (by sites)
  obtain ⟨U, ul, uc, u⟩ := On.exists_countable off
  have h₁ := hull_inf_pow_le (N := N) (A := A) l c (by sites) (by sites) q o
  have h₂ := hull_inf_pow_le (N := N) (A := A) l uc (by sites) (by sites) p u
  have h₃ := unnormalisedHull_sup_le (k := k) l (N ⊓ Q.pow ι) (N ⊓ P.pow ι) A
  rw [← inf_pow_sup n (by sites), h.sup_eq_top, show (⊤ : Ω.Sub Unit).pow ι = ⊤ by simp, inf_top_eq] at h₃
  have : rk P = 1 - rk Q := by have := rk_sup_add_inf Q P; simp [h.sup_eq_top, h.inf_eq_bot] at this; linarith
  rw [this] at h₂; linarith

variable (k) in
structure Test where
  M : Ω.Sub Unit
  B : Ω.Sub Unit
  price : ℝ
  const : k M
  pos : 0 < exc M B
  nonneg : 0 ≤ price

variable (k) in
def fresh : Filter (Test k) where
  sets := {s | ∃ R : Set Site, R.Countable ∧ ∀ t : Test k, On Rᶜ t.M → On Rᶜ t.B → t ∈ s}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset h l := h.imp fun _ h => ⟨h.1, fun t m b => l (h.2 t m b)⟩
  inter_sets := fun ⟨R, c, h⟩ ⟨R', c', h'⟩ => ⟨R ∪ R', c.union c', fun t m b => ⟨h t (by sites) (by sites), h' t (by sites) (by sites)⟩⟩

theorem fresh_off (X : Ω.Sub ι) : ∀ᶠ t in fresh k, Indep X t.M ∧ Indep X t.B :=
  let ⟨R, _, c, o⟩ := On.exists_countable (on_univ X); ⟨R, c, fun _ m b => ⟨On.indep_compl o m, On.indep_compl o b⟩⟩

def Test.pair (t : Test k) (N A : Ω.Sub ι) : ℝ := rawHull k t.price (N ⊓ t.M.pow ι) (A ⊔ t.B.pow ι) / exc t.M t.B

variable [Complete Ω] (r : k.Rich)
include r

omit r in
theorem test_pack {Ψ : Ω.Sub (ι ⊕ κ)} (p : Packs Ψ Q) (c : k Ψ) (a : Indep A Q) (N) :
    ∀ᶠ t in fresh k, t.pair (pack Ψ N) (pack Ψ A) = t.pair (N ⊓ Q.pow ι) A := by
  filter_upwards [fresh_off Ψ, fresh_off Q] with t i ⟨m, b⟩
  rw [Test.pair, ← p.pack_inf_pow i.1, ← p.pack_pow i.2, ← p.pack_sup a (by sites), hull_pack t.nonneg p c, inf_right_comm]; rfl

end Maass.Pairs
