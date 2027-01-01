import StableWD
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  {D : WeilFrame W} {B : DualFrame W V}
  (P : LocalWD D B) (n : ℕ)

structure BlockLift (L : Submodule ℂ V) where
  act : W × SL → End ℂ V
  stable : ∀ g x, x ∈ L → act g x ∈ L
  identity : ∀ x ∈ L, act 1 x = x
  product : ∀ g h x, x ∈ L → act (g*h) x = act g (act h x)
  diagonal_eq : ∀ w x, x ∈ L → act (w,diagonal (D.half w)) x = (P.r w).val.val x
  upper_eq : ∀ t x, x ∈ L → act (1,upper t) x = truncated n P.N t x

def GoodLift (L : Submodule ℂ V) : Prop :=
  ∃ f : BlockLift P n L, ∀ x ∈ L, x ≠ 0 → ∀ z : ℂ, f.act (D.frob,1) x = z • x → ‖z‖ = 1

theorem zero_lift : GoodLift P n ⊥ := by
  refine ⟨⟨fun _ => 0,?_,?_,?_,?_,?_⟩,?_⟩ <;> simp

theorem join_lift {N M R : Submodule ℂ V} (e : IsCompl N R)
    (hm : M ≤ R) (hN : GoodLift P n N) (hM : GoodLift P n M) :
    GoodLift P n (N ⊔ M) := by
  obtain ⟨f,hf⟩ := hN
  obtain ⟨g,hg⟩ := hM
  let F (a : W × SL) := f.act a * N.projection R e + g.act a * R.projection N e.symm
  have eval (a : W × SL) (x : V) (hx : x ∈ N) (y : V) (hy : y ∈ M) :
      F a (x+y) = f.act a x + g.act a y := by
    simp only [F,LinearMap.add_apply,mul_apply_eq_comp,map_add,
      Submodule.projection_apply_of_mem_left e hx,Submodule.projection_apply_of_mem_right e (hm hy),
      Submodule.projection_apply_of_mem_left e.symm (hm hy),Submodule.projection_apply_of_mem_right e.symm hx,
      add_zero,zero_add,map_zero]
  refine ⟨⟨F,?_,?_,?_,?_,?_⟩,?_⟩
  · intro a v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    rw [eval a x hx y hy]
    exact Submodule.mem_sup.mpr ⟨_,f.stable a x hx,_,g.stable a y hy,rfl⟩
  · intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    rw [eval 1 x hx y hy,f.identity x hx,g.identity y hy]
  · intro a b v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    rw [eval _ x hx y hy,eval b x hx y hy,eval a _ (f.stable b x hx) _ (g.stable b y hy),
      f.product a b x hx,g.product a b y hy]
  · intro w v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    rw [eval _ x hx y hy,f.diagonal_eq w x hx,g.diagonal_eq w y hy,map_add]
  · intro t v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    rw [eval _ x hx y hy,f.upper_eq t x hx,g.upper_eq t y hy,map_add]
  intro v hv hn z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  change F (D.frob,1) (x+y) = _ at hz
  rw [eval _ x hx y hy] at hz
  by_cases he : x = 0
  · subst x
    simp only [map_zero,zero_add] at hn hz
    exact hg _ hy hn z hz
  apply hf x hx he z
  have hh := congrArg (N.projection R e) hz
  rw [map_add,map_smul,map_add,Submodule.projection_apply_of_mem_left e (f.stable _ _ hx),
    Submodule.projection_apply_of_mem_right e (hm (g.stable _ _ hy)),
    Submodule.projection_apply_of_mem_left e hx,Submodule.projection_apply_of_mem_right e (hm hy),
    add_zero,add_zero] at hh
  exact hh
