import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Deep
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Glue

namespace Packet.ShiftSpace
open GlobalEis GlobalSeries AdelicHN
open scoped Classical
noncomputable section
variable {D G : Type} [AddCommGroup D] [Module ℂ D] (A : ShiftSpace D)

def outgoing := ⨆ i : ℤ, ⨆ _ : i ≤ 0, A.layer i

lemma core_test (hw : A.W.FG) (E : D →ₗ[ℂ] (G → ℂ))
    (null : ∀ x, E x = 0 → x ∈ A.good)
    (B : Submodule ℂ D) (X : Finset G)
    (inj : ∀ x ∈ B, (∀ g ∈ X, E x g = 0) → E x = 0)
    (decomp : ∀ x : D, ∃ y, A.good.mkQ y ∈ A.outgoing ∧ x-y ∈ B) :
    A.FiniteCore := by
  let ev : B →ₗ[ℂ] (↥X → ℂ) := {
    toFun := fun x g => E x.val g.val
    map_add' := by intro x y; funext g; simp
    map_smul' := by intro c x; funext g; simp }
  obtain ⟨u,hu⟩ := ev.rangeRestrict.exists_rightInverse_of_surjective ev.range_rangeRestrict
  let C := (A.good.mkQ.comp B.subtype).comp u
  refine ⟨hw,C.range,Submodule.fg_range C,?_⟩
  intro x _
  obtain ⟨a,rfl⟩ := A.good.mkQ_surjective x
  obtain ⟨y,hy,ha⟩ := decomp a
  let b : B := ⟨a-y,ha⟩
  let i := ev.rangeRestrict b
  have he : ev (u i) = ev b := congrArg Subtype.val (LinearMap.congr_fun hu i)
  have hn : (u i).val - b.val ∈ A.good := by
    apply null
    apply inj _ (B.sub_mem (u i).property b.property)
    intro g hg
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun he ⟨g,hg⟩
  have eq : C i = A.good.mkQ (a-y) := by
    have := (Submodule.Quotient.mk_eq_zero A.good).mpr hn
    change A.good.mkQ ((u i).val - b.val) = 0 at this
    rw [map_sub,sub_eq_zero] at this
    exact this
  exact Submodule.mem_sup.mpr ⟨_,⟨i,eq⟩,_,hy,by rw [map_sub,sub_add_cancel]⟩

variable {R : Type} [CommRing R] {m : ℕ}

def autoLaws (Γ K : Subgroup (Big m R)) (f : Big m R → ℂ) :=
  (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧ (∀ k ∈ K, ∀ x, f (x*k) = f x) ∧
  (∀ z : Rˣ, ∀ x, f x = 0 → f (central (m+m) z * x) = 0) ∧
  ∀ r, 1 ≤ r → r < m+m → r ≠ m → cuspidal Γ K (radical R (m+m) r) f

def viaMean {G : Type} [Group G] (Γ K N : Subgroup G) (f : G → ℂ) (x : G) :=
  mean fun j : N ⧸ averageGroup Γ K N x => f (j.out.val * x)

lemma collapsed {G : Type} [Group G] {Γ K N : Subgroup G} {f : G → ℂ}
    (left : ∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) (right : ∀ k ∈ K, ∀ x, f (x*k) = f x)
    {g : G} (hc : contracted Γ K N g) (hz : viaMean Γ K N f g = 0) : f g = 0 := by
  apply cusp_zero Γ K N hc left right
  intro H S hs
  unfold viaMean averageGroup at hz
  rw [mean_eq _ S hs] at hz
  have pos : (S.card : ℂ) ≠ 0 := by
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨QuotientGroup.mk (1 : N),hs _⟩
    exact_mod_cast hp.ne'
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero pos)

/-- Reduction by the other parabolics and one negative half-line of middle
constant terms is enough for the finite-dimensional quotient. -/
theorem core_by_truncation {Γ K : Subgroup (Big m R)} {h : Big m R → ℤ}
    (deep : deepCover Γ K h) (hw : A.W.FG) (E : D →ₗ[ℂ] (Big m R → ℂ))
    (null : ∀ x, E x = 0 → x ∈ A.good)
    (laws : ∀ x, autoLaws Γ K (E x)) (b : ℤ)
    (trunc : ∀ x, ∃ y, A.good.mkQ y ∈ A.outgoing ∧
      ∀ g, h g < b → viaMean Γ K (radical R (m+m) m) (E (x-y)) g = 0) :
    A.FiniteCore := by
  let P := fun g => h g < b ∧ contracted Γ K (radical R (m+m) m) g
  let B : Submodule ℂ D := {
    carrier := {x | ∀ g, P g → E x g = 0}
    zero_mem' := by intro g _; simp, add_mem' := by
      intro x y hx hy g hg
      rw [map_add,Pi.add_apply,hx g hg,hy g hg,add_zero]
    smul_mem' := by
      intro c x hx g hg
      rw [map_smul,Pi.smul_apply,hx g hg,smul_zero] }
  obtain ⟨T,cov⟩ := deep b
  apply A.core_test hw E null B T
  · intro x hx hx'
    obtain ⟨hl,hr,hz,hc⟩ := laws x
    funext g
    rcases cov g with ⟨γ,hγ,z,y,hy,k,hk,rfl⟩ | ⟨γ,hγ,r,hr₁,hr₂,ht,hb⟩
    · rw [hr _ hk,mul_assoc,hl _ hγ]
      exact hz _ _ (hx' _ hy)
    · change E x g = 0
      rw [← hl γ hγ g]
      by_cases he : r = m
      · subst r
        exact hx _ ⟨hb rfl,ht⟩
      · exact cusp_zero Γ K _ ht hl hr (hc r hr₁ hr₂ he _)
  · intro x
    obtain ⟨y,hy,ht⟩ := trunc x
    obtain ⟨hl,hr,_⟩ := laws (x-y)
    exact ⟨y,hy,fun g hg => collapsed hl hr hg.2 (ht _ hg.1)⟩

end
end Packet.ShiftSpace
