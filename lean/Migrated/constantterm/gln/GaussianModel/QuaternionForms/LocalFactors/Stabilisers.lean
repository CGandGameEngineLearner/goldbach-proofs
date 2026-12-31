-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.LocalFactors.MetrisableSubextensions
import GaussianModel.QuaternionForms.Cone.LocalGroups

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter Topology
open GaussianFoundations (Flow)
variable {K L G : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {α : Translations K Flow.line}
  {Z : Flow} {β : Translations L (Flow.line × G)} {i : K →ₒ L} {o : α.Place} {C : o.Completion} {T : Largest C}
set_option linter.unusedSectionVars false

variable (β i T) in
structure Embedding where
  e : L →ₒ T.M.L
  base (a) : e (i a) = T.M.φ (C.ι a)
  ι : T.M.G →* Flow.line × G
  fst (σ) : (ι σ).1 = T.M.π σ
  equivariant (σ a) : T.M.T σ (e a) = e (β (ι σ) a)

variable [α.Integral]

variable (T) in
def Largest.localisation (X : α.Extension Z) : Localisation X T.M := (T.holds (eventually_localisation C X)).some

open Cone MeasureTheory in
theorem crossing_eq {X : α.Extension Z} {κ} (A : Arithmetic X.β κ) {o : Spot → α.Place} (h : ∀ v, (o v).IsOver v) {C : ∀ v, (o v).Completion}
    (T : ∀ v, Largest (C v)) : κ = .sum fun v : Spot =>
      conjMean (ENNReal.ofReal v.vol • (((T v).disc.crossing.map ((T v).localisation X).r).restrict {1}ᶜ).map Subtype.val) := by
  simp only [← Localisation.crossing]
  exact (A.splits (fun v => ((T v).localisation X).above.isOver.2 (h v)) fun v => ((T v).localisation X).B).sum

variable (T) in
theorem Extends.nonempty_embedding (x : β.Extends α i (.fst _ G)) : Nonempty (Embedding β i T) := by
  have := x.compactSpace
  obtain ⟨τ, t⟩ := T.M.covers.galois.isGalois.exists_lift (AlgClosure.emb C.F)
  obtain ⟨f, k⟩ := x.galois.isGalois.exists_lift ((τ.comp T.M.φ.toOpHom).comp C.ι)
  replace k (a) : f (i a) = τ (T.M.φ (C.ι a)) := congr($k a)
  obtain ⟨e, h⟩ := OpHom.exists_factor f τ fun a => by
    obtain ⟨Z, q, l, sub⟩ := x.exists_level (countable_singleton a)
    obtain ⟨a, rfl⟩ := sub rfl
    obtain ⟨g, -, e⟩ := l.X.out.conjugate (τ.comp (T.localisation l.X).e) (f.comp l.j) (by simp [l.base, Localisation.base, k])
    exact ⟨_, (e a).symm⟩
  have base (a) : e (i a) = T.M.φ (C.ι a) := τ.injective (by rw [h, k])
  have lift (σ) : ∃ g : Flow.line × G, g.1 = T.M.π σ ∧ ∀ a, T.M.T σ (e a) = e (β g a) := by
    obtain ⟨g, z, f⟩ := x.conjugate (e.comp (β (T.M.π σ, 1))) ((T.M.T σ).comp e) (by simp [x.apply_map, base, T.M.covers.apply_map, C.equivariant])
    exact ⟨g * ((T.M.π σ).1, 1), by simpa using z, by simpa [β.mul_apply] using f⟩
  choose ι fst eq using lift
  exact ⟨e, base, .mk' ι fun σ τ => β.eq_of_apply fun a => e.injective (by simp only [β.mul_apply, ← eq, T.M.T.mul_apply]), fst, eq⟩

namespace Embedding
variable (f : Embedding β i T) (x : β.Extends α i (.fst _ G))

theorem level {q : _ →ₜ* Z} (l : Level α β i q) (m : Localisation l.X T.M) : ∃ g, (∀ a, f.e (l.j a) = m.e (l.X.β g a)) ∧ ∀ σ, q (f.ι σ) = g * m.r σ * g⁻¹ := by
  obtain ⟨g, -, e⟩ := l.X.out.conjugate m.e (f.e.comp l.j) (by simp [l.base, m.base, f.base])
  replace e (a) : f.e (l.j a) = _ := e a
  exact ⟨g, e, fun σ => eq_mul_inv_of_mul_eq (l.X.β.eq_of_apply fun a => m.e.injective (by
    rw [mul_apply, mul_apply, ← e, ← l.equivariant, ← f.equivariant, e, m.equivariant]))⟩

include x

theorem continuous : Continuous f.ι := by
  have c : Continuous fun σ => (f.ι σ).1 := by simp only [f.fst]; fun_prop
  refine c.prodMk (((continuous_pi fun a => (β.continuous a).comp (.prodMk_right 1)).isClosedEmbedding
    fun g h e => congrArg Prod.snd (β.eq_of_apply (σ := (1, g)) (τ := (1, h)) (congrFun e))).continuous_iff.2 (continuous_pi fun a => ?_))
  obtain ⟨Z, q, l, sub⟩ := x.exists_level (countable_singleton a)
  obtain ⟨a, rfl⟩ := sub rfl
  obtain ⟨g, -, e⟩ := f.level l (T.localisation l.X)
  have : Continuous fun σ => (q ((f.ι σ).1, 1))⁻¹ * q (f.ι σ) := by simp only [e]; fun_prop
  refine (l.j.continuous.comp ((l.X.β.continuous a).comp this)).congr fun σ => ?_
  simp only [comp_apply, ← map_inv, ← map_mul, ← l.equivariant]
  congr 2; ext <;> simp

def place := red.special.comp f.e fun _ m =>
  let ⟨a, m, e⟩ := x.mem_consts.1 m; e ▸ f.base a ▸ CSubring.const_mem _ (T.M.covers.map_const (C.mem_consts.2 ⟨a, m, rfl⟩))

omit x in
theorem eq_one [AlgClosed L] {σ} (h : f.ι σ = 1) {X : α.Extension Z} (m : Localisation X T.M) : m.r σ = 1 := by
  have := X.out.compactSpace
  obtain ⟨j, rfl⟩ := X.out.galois.isGalois.exists_lift i
  obtain ⟨g, -, e⟩ := X.out.conjugate (f.e.comp j) m.e fun a => (m.base a).trans (f.base a).symm
  exact Subtype.ext (X.β.faithful _ fun a => m.e.injective (by rw [← m.equivariant, e]; simp [f.equivariant, h]))

end Embedding
end QuaternionForms.Translations
