import Conjectures.LanglandsBridges.Assembly.IwasawaData
namespace V1Assembly
set_option maxHeartbeats 4700000
variable {G Λ Z S : Type} [Group G] [CommGroup Λ] [Group Z]
variable {T : Type} [Group T]
def LocalData (U K₀ : Subgroup T) (P : S → MonoidAlgebra ℂ Λ)
    (n : S → ℕ) (g : ∀ j, Fin (n j) → T) (z : Z →* T) : Prop := by
  classical
  exact ∃ (M : Type) (_ : Group M) (K : Subgroup M) (ι : M →* T)
      (q : T → M) (R : Subgroup M) (b : M → R) (s₀ : Z →* R)
      (l : R →* Λ) (d : R →* ℝ)
      (D : Type) (cell : D → Finset (M ⧸ K))
      (ht : D → ℕ) (lead : D → Λ),
    let s := R.subtype.comp s₀
    let wt := fun x : M ⧸ K => l (b x.out)
    (∀ x, (b x).val⁻¹*x ∈ K) ∧
    (∀ x : R, x.val ∈ K → l x = 1 ∧ d x = 1) ∧
    (∀ x, 0 < d x) ∧
    let loc := DoubleCoset.mk U K₀
    (∀ k ∈ K, ι k ∈ K₀) ∧
    (∀ m, ι m ∈ Subgroup.normalizer (U : Set T)) ∧
    (∀ x y, loc (ι x) = loc (ι y) → (↑x : M ⧸ K) = ↑y) ∧
    (∀ x, loc x = loc (ι (q x))) ∧
    (∀ t k, k * s t = s t * k) ∧
    (∀ t, z t = ι (s t)) ∧
    (∀ x, ∃! d, x ∈ cell d) ∧
    (∀ d x y, x ∈ cell d → (y ∈ cell d ↔ ∃ k ∈ K, k • x = y)) ∧
    (∀ i, ∃ x ∈ cell i, wt x = lead i) ∧
    (∀ i j, ht j ≤ ht i → j ≠ i → ∀ x ∈ cell j, wt x ≠ lead i) ∧
    (∀ j, (∑ k, MonoidAlgebra.single (l (b (q (g j k)))) (d (b (q (g j k))) : ℂ)) = P j)

theorem localIwasawa (U K : Subgroup T) (H J : Subgroup G)
    (loc : T →* G) (ev : G →* T) (split : ∀ x, ev (loc x) = x)
    (comm : ∀ b, ev b = 1 → ∀ x, Commute b (loc x))
    (hKJ : ∀ x ∈ K, loc x ∈ J) (hJK : ∀ x ∈ J, ev x ∈ K) (hle : U.map loc ≤ H)
    (P : S → MonoidAlgebra ℂ Λ) (n : S → ℕ) (p : ∀ j, Fin (n j) → T)
    (z : Z →* T) (data : LocalData U K P n p z) :
    IwasawaData (U.map loc) H J P n (fun j k => loc (p j k)) (loc.comp z) := by

  classical
  obtain ⟨M,gm,D,ι,q,R,b,s₀,l,d,E,cell,ht,lead,dec,unit,pos,hk,hn,sep,ha,cent,
    hz,part,orb,top,low,base⟩ := data
  have hv (v : ev.ker) : v.val ∈ Subgroup.normalizer (U.map loc : Set G) := by
    apply Subgroup.centralizer_le_normalizer
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨x,_,rfl⟩
    exact (comm v.val v.property x).eq.symm
  have he (x : T) : DoubleCoset.mk (U.map loc) J (loc x) =
      DoubleCoset.mk (U.map loc) J (loc (ι (q x))) := by
    obtain ⟨u,hu,k,hk',h⟩ := DoubleCoset.eq.mp (ha x)
    exact DoubleCoset.eq.mpr ⟨loc u,⟨u,hu,rfl⟩,loc k,hKJ k hk',by rw [h,map_mul,map_mul]⟩
  refine ⟨M,gm,D,loc.comp ι,fun j k => q (p j k),R,b,s₀,l,d,↥ev.ker,Subtype.val,
    E,cell,ht,lead,dec,unit,pos,fun k h => hKJ _ (hk k h),
    fun m => Subgroup.le_normalizer_map loc ⟨ι m,hn m,rfl⟩,?_,fun j k => he (p j k),
    hv,?_,cent,?_,part,orb,top,low,base⟩
  · intro x y h
    obtain ⟨_,⟨u,hu,rfl⟩,k,hk',eq⟩ := DoubleCoset.eq.mp h
    refine sep x y (DoubleCoset.eq.mpr ⟨u,hu,ev k,hJK k hk',?_⟩)
    simpa only [MonoidHom.comp_apply,map_mul,split] using congrArg ev eq
  · intro x
    let v : ev.ker := ⟨x * (loc (ev x))⁻¹,by
      change ev (x * (loc (ev x))⁻¹) = 1
      rw [map_mul,map_inv,split,mul_inv_cancel]⟩
    refine ⟨v,q (ev x),(cosetTransport hle (hv v) (he (ev x))).symm.trans ?_⟩
    change DoubleCoset.mk H J (x * (loc (ev x))⁻¹ * loc (ev x)) = _
    rw [mul_assoc,inv_mul_cancel,mul_one]
  · intro t v m
    apply congrArg (DoubleCoset.mk H J)
    change loc (z t) * (v.val * loc (ι m)) = v.val * loc (ι (m * (R.subtype.comp s₀) t))
    rw [← mul_assoc,← (comm v.val v.property (z t)).eq,mul_assoc,hz,cent,
      map_mul,map_mul]
#print axioms localIwasawa
end V1Assembly
