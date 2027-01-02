import Conjectures.LanglandsBridges.Assembly.LiuV4.TargetCoroot
namespace LiuGlobalTransfer.Target
open RPar RPar.Roots TcV
set_option maxHeartbeats 12000000
variable {n r : ℕ} {F B : Type} [Field F] [Field B] [Algebra F B] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} {w u : Fin n → X r} {D : Finset (X r × X r)}
    {h : X r} {σ τ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)}

theorem roots (H : Shape G w D) (α β : Autom r) (s : Equiv.Perm (Fin n))
    (perm : ∀ x ∈ G,∃ y ∈ G,∀ i j,y.val (s i) (s j) = x.val i j)
    (dual : ∀ x y, pair (α x) (β y) = pair x y) (wt : ∀ i,α (w i) = w (s i))
    (d) (hd : d ∈ D) : (α d.1,β d.2) ∈ D := by
  obtain ⟨⟨nz,y,hy⟩,_⟩ := (H.2.2.2.2.2.2 d.1 d.2).mp hd
  obtain ⟨i,j,ne,eq⟩ := pinEntry hy
  have hs : ∀ x ∈ G, ∃ z ∈ G, z.val = SatakeLeading.rot s.symm x.val := by
    intro x hx
    obtain ⟨z,hz,t⟩ := perm x hx
    refine ⟨z,hz,Matrix.ext fun l m => ?_⟩
    simpa only [Equiv.apply_symm_apply,SatakeLeading.rot,Matrix.of_apply] using t (s.symm l) (s.symm m)
  have act : SatakeData.WeylStep.Active G (s i) (s j) := by
    refine ⟨fun he => nz ?_,_,SatakeData.pin_rot_lie s.symm hs hy,?_⟩
    · rw [← eq,s.injective he,sub_self]
    · simpa only [SatakeLeading.rot,Matrix.of_apply,Equiv.symm_apply_apply] using ne
  obtain ⟨c,hc⟩ := SatakeData.WeylStep.active_root (w:=w) (D:=D) H act
  rw [← wt,← wt,← map_sub,eq] at hc
  rw [coroot H α β s dual wt hd hc]
  exact hc

theorem datum (H : Shape G w D) (hu : Span u) (pres : Pres σ τ w u)
    (hp : ∀ g,∀ x ∈ G,∃ y ∈ G,∀ i j,y.val (σ g i) (σ g j) = x.val i j)
    (fix : ∀ g i, degree w h (σ g i) = degree w h i)
    (faith : ∀ g, (∀ i, w (σ g i)=w i) → σ g=1)
    (op : IsOpen (σ.ker : Set (B ≃ₐ[F] B))) :
    ∃ α β : (B ≃ₐ[F] B) →* Autom r,
    (∀ g x y, pair (α g x) (β g y) = pair x y) ∧
    (∀ g, ∀ d∈D, (α g d.1, β g d.2) ∈ D) ∧
    (∀ g, β g h = h) ∧ Set.Finite (Set.range α) ∧ IsOpen (α.ker : Set (B ≃ₐ[F] B)) ∧
    (∀ g i, w (σ g i) = α g (w i) ∧ u (τ g i) = β g (u i)) ∧
    (∀ g, σ g = 1 ↔ α g = 1) := by
  have hw : Span w := H.2.2.2.1
  obtain ⟨α,wt,ap⟩ := TcV.action hw hu pres
  have flip : Pres τ σ u w := by
    intro g i j
    rw [pair_comm,pair_comm (u i)]
    exact pres g j i
  obtain ⟨β,ut,bp⟩ := TcV.action hu hw flip
  have dual (g) (x y : X r) : pair (α g x) (β g y) = pair x y := by
    obtain ⟨a,rfl⟩ := hu.sum y
    rw [pair_comm,pair_comm x,← dual_app,← dual_app]
    unfold each
    simp only [map_sum,map_zsmul,ut,dual_app]
    exact Finset.sum_congr rfl fun i _ => by rw [pair_comm,ap,pair_comm]
  have deg (g) (b) (i) : degree w (β g b) (σ g i) = degree w b i := by
    unfold degree
    rw [←wt,dual]
  have fh (g) : β g h = h := by
    apply hw.sep
    intro j
    obtain ⟨i,rfl⟩ := (σ g).surjective j
    rw [pair_comm,pair_comm h]
    exact (deg g h i).trans (fix g i).symm
  have uniq (g k) (e : σ g = σ k) : α g = α k := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := hw.sum x
    simp only [each,map_sum,map_zsmul,wt,e]
  have ker (g) : σ g = 1 ↔ α g = 1 := by
    constructor
    · intro e
      exact (uniq g 1 (e.trans (map_one σ).symm)).trans (map_one α)
    · intro e
      apply faith
      intro i
      rw [← wt,e]
      rfl
  have o : IsOpen (α.ker : Set (B ≃ₐ[F] B)) := by
    convert op using 1
    exact Set.ext fun g => (ker g).symm
  refine ⟨α,β,dual,fun g => roots H (α g) (β g) (σ g) (hp g) (dual g) (wt g),fh,?_,o,
    fun g i => ⟨(wt g i).symm,(ut g i).symm⟩,ker⟩
  have t : (Set.range σ).Finite := Set.toFinite _
  classical
  let f : Set.range σ → Autom r := fun s => α s.property.choose
  apply (Set.finite_range f).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨⟨σ g,g,rfl⟩,uniq _ _ (Set.mem_range_self (f:=⇑σ) g).choose_spec⟩
#print axioms datum
end LiuGlobalTransfer.Target
