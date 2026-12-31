-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Curve.Divisor
import GaussianModel.Foundations.Sites.Main
import GaussianModel.MaassForms.RichFields.Basic

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Filter Topology Function

variable {k k' : Lin} [Tensor k] [Tensor k'] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P]

variable (k G P) in
@[ext] structure Frame where
  K : Divisor G P → k.Sub Unit
  width : ℝ
  unit : ℝ
  sites : Set Site
  unit_pos : 0 < unit
  countable : sites.Countable
  on_K (E) : On sites (K E)
  rk_K (E) : rk (K E) = unit * max (width - E.mass) 0
  K_sup (E E') : K (E ⊔ E') = K E ⊓ K E'

namespace Frame

variable (T T' : Frame k G P)

@[simps] def sub (A : Divisor G P) : Frame k G P :=
  ⟨fun E => T.K (A + E), T.width - A.mass, T.unit, T.sites, T.unit_pos, T.countable, fun _ => T.on_K _,
    fun E => by rw [T.rk_K, Divisor.mass_add, sub_sub], fun E E' => by rw [Divisor.add_sup, T.K_sup]⟩

@[simps] def translate (g : G) : Frame k G P :=
  ⟨fun E => T.K (g • E), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun _ => T.on_K _,
    fun E => by rw [T.rk_K, Divisor.mass_translate], fun E E' => T.K_sup (g • E) (g • E')⟩

@[simps] def move (g : Equiv.Perm Site) : Frame k G P :=
  ⟨fun E => perm g (T.K E), T.width, T.unit, g '' T.sites, T.unit_pos, T.countable.image g, fun E => On.image (T.on_K E) g,
    fun E => by rw [← T.rk_K]; simp, fun E E' => by rw [T.K_sup]; simp⟩

@[simps] def map (j : SitedFieldEmbedding k k') : Frame k' G P :=
  ⟨fun E => j (T.K E), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun E => j.on (T.on_K E),
    fun E => by rw [← T.rk_K]; simp, fun E E' => by rw [T.K_sup]; simp⟩

def box (A B : Divisor G P) : k.Sub Unit := T.K A ⊓ T'.K 0 ⊔ T.K 0 ⊓ T'.K B

@[irreducible] def D (ψ : Profile G) : k.Sub Unit :=
  Classical.epsilon fun D => ∀ X, X ≤ D ↔ ∀ A B, IsBox ψ A B → X ≤ T.box T' A B

structure Rules (c : ℝ) (V : Set G) (T T' : Frame k G P) (ψ : Profile G) (D : k.Sub Unit) : Prop where
  le_box {A B} : IsBox ψ A B → T.K 0 ⊓ T'.K 0 ⊓ D ≤ T.box T' A B
  exc_le : exc (T.K 0 ⊓ T'.K 0) D ≤ T.unit * T'.unit * (ψ.mass * (T.width + T'.width) + c * ∫ g, ψ g ^ 2)
  excess_box_le {E A : Divisor G P} : tsupport ψ ⊆ V → E.mass < T.width → E.mass < T'.width → A ≤ E →
    (∀ u x, 0 < ψ u → 0 < A x → ψ u + A x ≤ min (E (u • x)) (E x)) →
      exc (T.box T' E E) D ≤ T.unit * T'.unit * (ψ.mass * (T.width + T'.width - A.mass) + c * ∫ g, ψ g ^ 2)

def Compatible (c : ℝ) (V : Set G) (T T' : Frame k G P) : Prop :=
  ∀ ψ, ∃ D, ∀ E E' : Divisor G P, E.mass < T.width → E'.mass < T'.width → Rules c V (T.sub E) (T'.sub E') ψ D

end Frame

variable (k G P) in
structure Curve where
  frames : Set (Frame k G P)
  bound : ℝ
  nhd : Set G
  bound_nonneg : 0 ≤ bound
  nhd_mem : nhd ∈ 𝓝 1
  unbounded (w : ℝ) : ∃ T ∈ frames, w ≤ T.width
  sub_mem {T} : T ∈ frames → ∀ E, T.sub E ∈ frames
  translate_mem {T} : T ∈ frames → ∀ g, T.translate g ∈ frames
  move_mem {T} : T ∈ frames → ∀ g, T.move g ∈ frames
  compatible {T T'} : T ∈ frames → T' ∈ frames → Disjoint T.sites T'.sites → T.Compatible bound nhd T'

theorem Frames.compatible_emb {c V} {T T' : Frame k G P} {U U' : Frame k' G P} (h : T.Compatible c V T') (j : Emb k k')
    (e : ∀ E, U.K E = j (T.K E)) (e' : ∀ E, U'.K E = j (T'.K E))
    (n : U.width = T.width ∧ U'.width = T'.width ∧ U.unit = T.unit ∧ U'.unit = T'.unit := by simp) : U.Compatible c V U' := fun ψ => by
  obtain ⟨D, h⟩ := h ψ
  refine ⟨j D, fun E E' l l' => ?_⟩
  obtain ⟨a, b, c⟩ := h E E' (n.1 ▸ l) (n.2.1 ▸ l')
  constructor <;> simp only [Frame.box, Frame.sub_K, Frame.sub_width, Frame.sub_unit, e, e', n, ← j.map_inf, ← j.map_sup, j.le_iff, j.excess_hom_eq]
  exacts [a, b, c]

end Maass
