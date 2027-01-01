import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Slices

namespace Packet
open Function Filter GlobalEis
open scoped Classical
noncomputable section

variable {D G I : Type} [AddCommGroup D] [Module ℂ D]
  {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}

lemma eval_set (V : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ V] :
    ∃ X : Finset G, ∀ f ∈ V, (∀ g ∈ X, f g = 0) → f = 0 := by
  let W : Finset G → Submodule ℂ V := fun T => {
    carrier := {x | ∀ g ∈ T, x.val g = 0}
    zero_mem' := fun _ _ => rfl, add_mem' := by
      intro x y hx hy g hg
      change x.val g + y.val g = 0
      rw [hx g hg,hy g hg,add_zero]
    smul_mem' := by
      intro c x hx g hg
      change c * x.val g = 0
      rw [hx g hg,mul_zero] }
  have ex : ∃ n : ℕ, ∃ T, Module.finrank ℂ (W T) = n := ⟨_,∅,rfl⟩
  obtain ⟨T,hT⟩ := Nat.find_spec ex
  refine ⟨T,fun f hf hz => ?_⟩
  funext g
  have he : W (insert g T) = W T := Submodule.eq_of_le_of_finrank_le
    (fun _ hx a ha => hx a (Finset.mem_insert_of_mem ha))
    (hT.le.trans (Nat.find_min' ex ⟨insert g T,rfl⟩))
  have hh : (⟨f,hf⟩ : V) ∈ W (insert g T) := he.symm ▸ (show (⟨f,hf⟩ : V) ∈ W T from hz)
  exact hh g (Finset.mem_insert_self _ _)

lemma uniform_zero {D' : Type} [AddCommGroup D'] [Module ℂ D']
    [FiniteDimensional ℂ D] (B : ℤ → D →ₗ[ℂ] D')
    (hb : ∀ x, ∀ᶠ n in atBot, B n x = 0) : ∀ᶠ n in atBot, ∀ x, B n x = 0 := by
  obtain ⟨S,hS⟩ := (Module.Finite.fg_top (R := ℂ) (M := D))
  filter_upwards [S.eventually_all.mpr (fun i _ => hb i)] with n hn
  intro x
  exact (show ⊤ ≤ LinearMap.ker (B n) from hS ▸ (Submodule.span_le.mpr
    (fun i hi => show B n i = 0 from hn _ hi))) (Submodule.mem_top (x := x))

namespace Slices
variable (A : Slices D G h w U)
  {J : G → Type} {lift : I → G → G} {tw : Family G} {move : ∀ g, J g → G}

def piece (e : Bool) (n : ℤ) : U e →ₗ[ℂ] D where
  toFun f := A.packet f.val n
  map_add' := by
    intro f g
    apply A.faithful
    funext x
    rw [map_add,Pi.add_apply,A.cut e _ (f+g).property,A.cut e _ f.property,A.cut e _ g.property]
    split <;> simp
  map_smul' := by
    intro c f
    apply A.faithful
    funext x
    rw [map_smul,Pi.smul_apply,A.cut e _ (c • f).property,A.cut e _ f.property]
    split <;> simp

theorem finite_window (fin : ∀ e, FiniteDimensional ℂ (U e)) : A.sys.W.FG := by
  let L := Finset.univ (α := Bool) ×ˢ Finset.Ico (0 : ℤ) (A.d : ℤ)
  have h : A.sys.W = ⨆ i ∈ L, (A.piece i.1 i.2).range := by
    rw [A.base]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨e,f,hf,n,hn,hn',rfl⟩
      have inc : (A.piece e n).range ≤ ⨆ i ∈ L, (A.piece i.1 i.2).range :=
        le_iSup_of_le (e,n) (le_iSup_of_le (show (e,n) ∈ L by simp [L,hn,hn']) le_rfl)
      exact inc ⟨⟨f,hf⟩,rfl⟩
    · refine iSup_le fun i => iSup_le fun hi => ?_
      obtain ⟨_,hn⟩ := Finset.mem_product.mp hi
      rintro _ ⟨x,rfl⟩
      apply Submodule.subset_span
      exact ⟨i.1,x.val,x.property,i.2,(Finset.mem_Ico.mp hn).1,(Finset.mem_Ico.mp hn).2,rfl⟩
  rw [h]
  exact Submodule.fg_biSup _ _ fun i _ => by
    have := fin i.1
    exact Submodule.fg_range _

def reflectedPiece (e : Bool) (n : ℤ) : U e →ₗ[ℂ] (G → ℂ) where
  toFun f g := A.M (A.piece e (n-h g) f) g
  map_add' := by intro f g; funext x; simp
  map_smul' := by intro c f; funext x; simp

lemma vanish_at (hm : A.Matches lift tw move)
    (hw : ∀ g, w g ≠ 0) (low : ∀ e f, f ∈ U e → lower h lift tw f)
    (e : Bool) (f : U e) (g : G) : ∀ᶠ n in atBot, A.reflectedPiece e n f g = 0 := by
  let := hm.2.1 g
  have ev (j : J g) : ∀ᶠ n : ℤ in atBot, A.E (A.packet f.val (n-h g)) (move g j) = 0 := by
    obtain ⟨b,hb⟩ := low e _ f.property (move g j)
    filter_upwards [eventually_le_atBot (b+h g-1)] with n hn
    rw [hm.1 e _ f.property,hb _ (by omega)]
  filter_upwards [eventually_all.mpr ev,eventually_le_atBot (2*h g-1)] with n hn hl
  have he := hm.2.2 (A.packet f.val (n-h g)) g
  have hv := A.cut e _ f.property (n-h g) g
  rw [ite_eq_right (by omega : h g ≠ n - h g)] at hv
  simp only [hn,mean,tsum_zero,mul_zero,hv,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (hw g)

lemma vanish (hm : A.Matches lift tw move)
    (hw : ∀ g, w g ≠ 0) (low : ∀ e f, f ∈ U e → lower h lift tw f)
    (fin : ∀ e, FiniteDimensional ℂ (U e)) :
    ∃ b : ℤ, b ≤ 0 ∧ ∀ e f, f ∈ U e → ∀ n g, n+h g ≤ b → A.M (A.packet f n) g = 0 := by
  have ev (e : Bool) : ∀ᶠ n in atBot, ∀ f, A.reflectedPiece e n f = 0 := by
    have := fin e
    have := fin (!e)
    apply uniform_zero
    intro f
    obtain ⟨T,hT⟩ := eval_set (U (!e))
    filter_upwards [T.eventually_all.mpr (fun g _ => A.vanish_at hm hw low e f g)] with n hn
    exact hT _ (A.reflected e _ f.property n) hn
  obtain ⟨b,hb⟩ := eventually_atBot.mp (eventually_all.mpr ev)
  refine ⟨min 0 b,min_le_left _ _,fun e f hf n g hn => ?_⟩
  have he := congrFun (hb (n+h g) (by omega) e ⟨f,hf⟩) g
  change A.M (A.packet f (n+h g-h g)) g = 0 at he
  rwa [add_sub_cancel_right] at he

end Slices
end
end Packet
