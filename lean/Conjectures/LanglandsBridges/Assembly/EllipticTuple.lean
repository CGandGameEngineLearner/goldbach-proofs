import Conjectures.LanglandsBridges.Assembly.StandardPosition
import Conjectures.LanglandsBridges.EllipticParameterLeviCollapse
namespace V1Assembly
open LiuJordan Conjectures.LanglandsBridges
set_option maxHeartbeats 3000000

theorem finiteCommuting {B L : Type} [Group B] [Group L] (Y : Realization B) (ρ : L →* B) :
    ∃ s : Finset L, ∀ x : B, (∀ w ∈ s, x * ρ w = ρ w * x) →
      ∀ w, x * ρ w = ρ w * x := by
  classical
  let r := fun w => (Y.ι (ρ w)).val
  have fg : (Submodule.span ℂ (Set.range r)).FG := IsNoetherian.noetherian _
  obtain ⟨t,ht,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  choose u hu using fun i : t => (show ∃ z, r z = i.val from ht i.property)
  refine ⟨Finset.univ.image u,?_⟩
  intro x h w
  have mem : r w ∈ Submodule.span ℂ (↑t : Set _) := by
    rw [← e]
    exact Submodule.subset_span ⟨w,rfl⟩
  apply Y.faithful
  rw [map_mul,map_mul]
  apply Units.ext
  change (Y.ι x).val * r w = r w * (Y.ι x).val
  generalize r w = m at mem ⊢
  induction mem using Submodule.span_induction with
  | mem m hm =>
    let i : t := ⟨m,hm⟩
    have hh := congrArg Y.ι (h (u i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    rw [map_mul,map_mul] at hh
    have ee : (Y.ι x).val * r (u i) = r (u i) * (Y.ι x).val := congrArg Units.val hh
    rw [hu] at ee
    exact ee
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add,add_mul,ha,hb]
  | smul a _ _ hm => rw [mul_smul_comm,smul_mul_assoc,hm]

variable {H Δ L : Type} [Group H] [Group Δ] [Group L] {α : Δ →* MulAut H}
abbrev neutral (α : Δ →* MulAut H) : Subgroup (SemidirectProduct H Δ α) :=
  SemidirectProduct.rightHom.ker

def Elliptic (ρ : L →* SemidirectProduct H Δ α) : Prop :=
  ∃ s : Finset (SemidirectProduct H Δ α), ∀ x ∈ neutral α ⊓ Subgroup.centralizer (Set.range ρ),
    ∃ y ∈ s, y⁻¹ * x ∈ neutral α ⊓ Subgroup.center _

theorem ellipticTuple (Y : Realization (SemidirectProduct H Δ α))
    (ρ : L →* SemidirectProduct H Δ α)
    (onto : ∀ δ, ∃ w, (ρ w).right = δ) (he : Elliptic ρ) :
    ∃ s : Finset L, ∀ a : ℂˣ →* H,
      (∀ w ∈ s, ρ w ∈ coCentral (SemidirectProduct.inl.comp a)) →
      coCentral (SemidirectProduct.inl.comp a) = (⊤ : Subgroup (SemidirectProduct H Δ α)) := by
  classical
  obtain ⟨s,hs⟩ := finiteCommuting Y ρ
  refine ⟨s,?_⟩
  intro a ha
  let b : ℂˣ →* SemidirectProduct H Δ α := SemidirectProduct.inl.comp a
  let i : (Fin 1 → ℂˣ) →* SemidirectProduct H Δ α :=
    b.comp (Pi.evalMonoidHom (fun _ : Fin 1 => ℂˣ) 0)
  let Z := neutral α ⊓ Subgroup.center (SemidirectProduct H Δ α)
  have hz : Z ≤ Subgroup.centralizer (neutral α : Set _) :=
    fun _ h => Subgroup.mem_centralizer_iff.mpr fun y _ => Subgroup.mem_center_iff.mp h.2 y
  have hc : Z ≤ neutral α ⊓ Subgroup.centralizer (Set.range ρ) :=
    fun _ h => ⟨h.1,Subgroup.mem_centralizer_iff.mpr fun y _ => Subgroup.mem_center_iff.mp h.2 y⟩
  have hi : i.range ≤ neutral α ⊓ Subgroup.centralizer (Set.range ρ) := by
    rintro _ ⟨v,rfl⟩
    refine ⟨show (i v).right = 1 from rfl,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨w,rfl⟩
    exact (hs (i v) (fun l hl => (coCentral_iff _ _).mp (ha l hl) (v 0)) w).symm
  have ext (x : SemidirectProduct H Δ α) : ∃ g ∈ neutral α, ∃ w, x = g * ρ w := by
    obtain ⟨w,hw⟩ := onto x.right
    refine ⟨x*(ρ w)⁻¹,?_,w,by group⟩
    change (x*(ρ w)⁻¹).right = 1
    simp [hw]
  have h := (EllipticParameterLeviCollapse ℂ _ L ρ (neutral α) Z 1 i hz hc he hi ext).2.1
  apply top_unique
  intro x _
  apply (coCentral_iff _ _).mpr
  intro t
  have hx : x ∈ Subgroup.centralizer (i.range : Set _) := h.symm ▸ Subgroup.mem_top x
  exact Subgroup.mem_centralizer_iff.mp hx _ ⟨fun _ => t,rfl⟩
#print axioms ellipticTuple
end V1Assembly
