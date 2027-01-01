import Mathlib
namespace US
variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ G V)

def Stable (W : Submodule ℂ V) := ∀ g : G, ∀ x ∈ W, ρ g x ∈ W
def Orbit (x : V) := Submodule.span ℂ (Set.range (fun g => ρ g x))
def Avg (K : Subgroup G) (A : Module.End ℂ V) := ∀ x : V, ∃ F : Finset V,
  (F : Set V) = Set.range (fun k : K => ρ k.val x) ∧ A x = (F.card : ℂ)⁻¹ • ∑ y ∈ F, y

theorem avg_mem {K : Subgroup G} {A : Module.End ℂ V} (ha : Avg ρ K A)
    {W : Submodule ℂ V} (hw : Stable ρ W) {x : V} (hx : x ∈ W) : A x ∈ W := by
  obtain ⟨F,hf,e⟩ := ha x
  rw [e]
  apply W.smul_mem
  apply W.sum_mem
  intro y hy
  obtain ⟨g,rfl⟩ := (show y ∈ Set.range (fun k : K => ρ k.val x) by rw [← hf]; exact hy)
  exact hw _ x hx

theorem orbitStable (x : V) : Stable ρ (Orbit ρ x) := by
  intro g y hy
  unfold Orbit at *
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨h,rfl⟩ := hz
    exact Submodule.subset_span ⟨g*h,by simp only [map_mul,Module.End.mul_apply]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb

theorem meet {J : Subgroup G} {M : Submodule ℂ V} {P : Module.End ℂ V}
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, x ∈ M ↔ ∀ g ∈ J, ρ g x = x)
    (hp : Avg ρ J P) (hfix : ∀ x g, g ∈ J → ρ g (P x) = P x)
    (hip : ∀ x y, (∀ g ∈ J, ρ g y = y) → inner ℂ (P x) y = inner ℂ x y)
    {x : V} (hx : x ∈ M) (W : Submodule ℂ V) (hle : W ≤ Orbit ρ x)
    (hw : Stable ρ W) (hne : W ≠ ⊥) : W ⊓ M ≠ ⊥ := by
  intro hh
  obtain ⟨w,hww,hnw⟩ := W.ne_bot_iff.mp hne
  have hzero (g : G) : inner ℂ w (ρ g x) = 0 := by
    let y := ρ g⁻¹ w
    have hz : P y = 0 := by
      change P y ∈ (⊥ : Submodule ℂ V)
      rw [← hh]
      exact ⟨avg_mem ρ hp hw (hw _ _ hww),(hm _).mpr (hfix _)⟩
    let f : V →ₗᵢ[ℂ] V := ⟨ρ g,hn g⟩
    have h : inner ℂ (ρ g y) (ρ g x) = inner ℂ y x := f.inner_map_map y x
    have e : ρ g y = w := Representation.self_inv_apply ρ g w
    rw [e,← hip y x ((hm _).mp hx),hz,inner_zero_left] at h
    exact h
  have ho : ∀ z ∈ Orbit ρ x, inner ℂ w z = 0 := by
    intro z hz
    unfold Orbit at hz
    induction hz using Submodule.span_induction with
    | mem a ha => obtain ⟨g,rfl⟩ := ha; exact hzero g
    | zero => exact inner_zero_right _
    | add a b _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul a b _ hb => rw [inner_smul_right,hb,mul_zero]
  exact hnw (inner_self_eq_zero.mp (ho w (hle hww)))

theorem simple {J : Subgroup G} {M : Submodule ℂ V} [FiniteDimensional ℂ M]
    {P : Module.End ℂ V}
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, x ∈ M ↔ ∀ g ∈ J, ρ g x = x)
    (hp : Avg ρ J P) (hfix : ∀ x g, g ∈ J → ρ g (P x) = P x)
    (hip : ∀ x y, (∀ g ∈ J, ρ g y = y) → inner ℂ (P x) y = inner ℂ x y)
    (D : Submodule ℂ V) (hd : Stable ρ D) (hne : D ⊓ M ≠ ⊥) :
    ∃ U : Submodule ℂ V, U ≤ D ∧ Stable ρ U ∧ U ⊓ M ≠ ⊥ ∧
      ∀ W : Submodule ℂ V, W ≤ U → Stable ρ W → W ≠ ⊥ → W = U := by
  classical
  let p := fun n : ℕ => ∃ Y : Submodule ℂ V, Y ≤ D ∧ Stable ρ Y ∧ Y ⊓ M ≠ ⊥ ∧
    Module.finrank ℂ (Y ⊓ M : Submodule ℂ V) = n
  have h : ∃ n, p n := ⟨_,D,le_rfl,hd,hne,rfl⟩
  obtain ⟨Y,hy,hs,hmn,hr⟩ := Nat.find_spec h
  obtain ⟨x,hx,hx0⟩ := (Y ⊓ M : Submodule ℂ V).ne_bot_iff.mp hmn
  have hle : Orbit ρ x ≤ Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hs _ _ hx.1
  have hxo : x ∈ Orbit ρ x := Submodule.subset_span ⟨1,by simp⟩
  refine ⟨Orbit ρ x,hle.trans hy,orbitStable ρ x,
    (Orbit ρ x ⊓ M : Submodule ℂ V).ne_bot_iff.mpr ⟨x,⟨hxo,hx.2⟩,hx0⟩,?_⟩
  intro W hw hws hwn
  have ha := meet ρ hn hm hp hfix hip hx.2 W hw hws hwn
  haveI : FiniteDimensional ℂ (Y ⊓ M : Submodule ℂ V) :=
    Submodule.finiteDimensional_of_le (show (Y ⊓ M : Submodule ℂ V) ≤ M from inf_le_right)
  have e : W ⊓ M = Y ⊓ M := by
    apply Submodule.eq_of_le_of_finrank_le (inf_le_inf (hw.trans hle) le_rfl)
    rw [hr]
    exact Nat.find_min' h ⟨W,hw.trans (hle.trans hy),hws,ha,rfl⟩
  have xw : x ∈ W := (show x ∈ W ⊓ M by rw [e]; exact hx).1
  refine le_antisymm hw (Submodule.span_le.mpr ?_)
  rintro _ ⟨g,rfl⟩
  exact hws g _ xw

end US
