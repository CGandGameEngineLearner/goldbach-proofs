import Conjectures.LanglandsBridges.Assembly.LocalData
import Conjectures.LanglandsBridges.Assembly.Parabolic
namespace V1Assembly
set_option maxHeartbeats 4700000
variable {G Λ Z S : Type} [Group G] [CommGroup Λ] [Group Z]
variable {T : Type} [Group T]
def ParabolicData (U K₀ : Subgroup T) (P : S → MonoidAlgebra ℂ Λ)
    (n : S → ℕ) (g : ∀ j, Fin (n j) → T) (z : Z →* T) : Prop := by
  classical
  exact ∃ (M : Type) (_ : Group M) (K : Subgroup M) (A : Subgroup T)
      (π : A →* M) (sec : M →* A) (lift : T → A) (R : Subgroup M) (b : M → R) (s₀ : Z →* R)
      (l : R →* Λ) (d : R →* ℝ)
      (D : Type) (cell : D → Finset (M ⧸ K))
      (ht : D → ℕ) (lead : D → Λ),
    let ι := A.subtype.comp sec
    let q := fun x => π (lift x)
    U = π.ker.map A.subtype ∧
    (∀ m, π (sec m) = m) ∧
    (∀ p : A, p.val ∈ K₀ → π p ∈ K) ∧
    (∀ x, (lift x).val⁻¹ * x ∈ K₀) ∧
    (∀ k ∈ K, (sec k).val ∈ K₀) ∧
    let s := R.subtype.comp s₀
    let wt := fun x : M ⧸ K => l (b x.out)
    (∀ x, (b x).val⁻¹*x ∈ K) ∧
    (∀ x : R, x.val ∈ K → l x = 1 ∧ d x = 1) ∧
    (∀ x, 0 < d x) ∧
    (∀ t k, k * s t = s t * k) ∧
    (∀ t, z t = ι (s t)) ∧
    (∀ x, ∃! d, x ∈ cell d) ∧
    (∀ d x y, x ∈ cell d → (y ∈ cell d ↔ ∃ k ∈ K, k • x = y)) ∧
    (∀ i, ∃ x ∈ cell i, wt x = lead i) ∧
    (∀ i j, ht j ≤ ht i → j ≠ i → ∀ x ∈ cell j, wt x ≠ lead i) ∧
    (∀ j, (∑ k, MonoidAlgebra.single (l (b (q (g j k)))) (d (b (q (g j k))) : ℂ)) = P j)

theorem parabolicData (U K₀ : Subgroup T) (P : S → MonoidAlgebra ℂ Λ)
    (n : S → ℕ) (g : ∀ j, Fin (n j) → T) (z : Z →* T)
    (data : ParabolicData U K₀ P n g z) : LocalData U K₀ P n g z := by
  classical
  obtain ⟨M,gm,K,A,π,sec,lift,R,b,s₀,l,d,D,cell,ht,lead,hu,hs,hk,hf,hi,dec,unit,pos,tail⟩ := data
  subst U
  obtain ⟨a,c,e,f⟩ := parabolicLocal A K₀ K π sec lift hs hk hf hi
  exact ⟨M,gm,K,A.subtype.comp sec,(fun x => π (lift x)),R,b,s₀,l,d,D,cell,ht,lead,
    dec,unit,pos,a,c,e,f,tail⟩
#print axioms parabolicData
end V1Assembly
