import Conjectures.LanglandsBridges.Assembly.LiuV4.LocalOrbit
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
variable {F E I J K N : Type} [Field F] [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
  [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
  {σ : G F →* Equiv.Perm I} {τ : G F →* Equiv.Perm K}
  {S : Set (MvPolynomial (ICv.Z I) ℤ)} {T : Set (MvPolynomial (ICv.Z K) ℤ)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U K (B F))}
  {b : J → M I (B F)} {c : N → M K (B F)}
  (e : B F →+* E)

def Permutes (σ : G F →* Equiv.Perm I) (τ : G F →* Equiv.Perm K) (t : H ≃* Q) :=
  ∀ (g : G F) (x : H), ∃ y : H, y.val = shift (σ g) 1 x.val ∧
      (t y).val = shift (τ g) 1 (t x).val

theorem Permutes.symm {t : H ≃* Q} (hs : Permutes σ τ t) : Permutes τ σ t.symm := by
  intro g x
  obtain ⟨y,h,h'⟩ := hs g (t.symm x)
  rw [t.apply_symm_apply] at h'
  exact ⟨t y,h',by rw [t.symm_apply_apply,h]⟩

theorem permutes_of_stable (st : stable H σ) (t : H ≃* Q)
    (hm : ∀ g, ∀ x y : H, y.val.val = Matrix.of (fun i j => x.val.val ((σ g)⁻¹ i) ((σ g)⁻¹ j)) →
      (t y).val.val = Matrix.of (fun i j => (t x).val.val ((τ g)⁻¹ i) ((τ g)⁻¹ j))) : Permutes σ τ t := by
  intro g x
  obtain ⟨y,hy,h⟩ := st g⁻¹ _ x.property
  have eq : y.val = Matrix.of (fun i j => x.val.val ((σ g⁻¹)⁻¹ i) ((σ g⁻¹)⁻¹ j)) := by
    ext i j
    simpa using h ((σ g⁻¹)⁻¹ i) ((σ g⁻¹)⁻¹ j)
  have eq' := hm g⁻¹ x ⟨y,hy⟩ eq
  simp only [map_inv,inv_inv] at eq eq'
  refine ⟨⟨y,hy⟩,Units.ext ?_,Units.ext ?_⟩
  · simp only [shift,inv_one,one_mul,mul_one]; exact eq
  · simp only [shift,inv_one,one_mul,mul_one]; exact eq'

def Chart (S : Set (MvPolynomial (ICv.Z I) ℤ)) (d : G F → U I (B F))
    (σ : G F →* Equiv.Perm I) (j : U I E) (A : Subgroup (U I E)) :=
    ∀ x, x ∈ A ↔ ICv.good S x ∧ j.inv * x.val * j.val ∈ Loc d σ e

theorem chartMap (p : ℕ) [Fact p.Prime] [CharP F p] (ho : IsOpen (σ.ker : Set (G F)))
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hQ : ∀ y, y ∈ Q ↔ ICv.good T y)
    (t : H ≃* Q) (f : Pol I K) (hf : ∀ x : H, applyP f x.val = ICv.coord (t x).val)
    (hs : Permutes σ τ t)
    (d : G F → H) (hb : Frame H (fun g => (d g).val) σ b)
    (hc : Frame Q (fun g => (t (d g)).val) τ c)
    {P : Subgroup (U I E)} {R : Subgroup (U K E)}
    (hp : ∀ x, x ∈ P ↔ ICv.good S x) (hr : ∀ y, y ∈ R ↔ ICv.good T y)
    (w : P ≃* R) (hw : ∀ x, ICv.coord (w x).val = applyP f x.val)
    (j : P) (A : Subgroup (U I E)) (D : Subgroup (U K E))
    (ha : Chart e S (fun g => (d g).val) σ j.val A)
    (hd : Chart e T (fun g => (t (d g)).val) τ (w j).val D)
    (x : P) (hx : x.val ∈ A) : (w x).val ∈ D := by
  let z := j⁻¹ * x * j
  have hz : z.val.val ∈ Loc (fun g => (d g).val) σ e := ((ha _).mp hx).2
  have hi : z.val.inv ∈ Loc (fun g => (d g).val) σ e := by
    have h : z⁻¹ = j⁻¹ * x⁻¹ * j := by simp [z,mul_assoc]
    change (z⁻¹).val.val ∈ _
    rw [h]
    exact ((ha _).mp (A.inv_mem hx)).2
  have ht := localOrbit e p ho hH hQ t f hf hs d hb hc z.val (w z).val
    ((hp _).mp z.property) ((hp _).mp (z⁻¹).property) ((hr _).mp (w z).property) (hw z) hz hi
  unfold z at ht
  rw [map_mul,map_mul,map_inv] at ht
  exact (hd _).mpr ⟨(hr _).mp (w x).property,ht⟩
#print axioms chartMap
end LiuGlobalTransfer.Extension
