import Conjectures.LanglandsBridges.Assembly.MonomialWeight
namespace V1Assembly
set_option maxHeartbeats 4700000
variable {G Λ Z S : Type} [Group G] [CommGroup Λ] [Group Z]
def IwasawaData (N H J : Subgroup G) (P : S → MonoidAlgebra ℂ Λ)
    (n : S → ℕ) (g : ∀ j, Fin (n j) → G) (z : Z →* G) : Prop := by
  classical
  exact ∃ (M : Type) (_ : Group M) (K : Subgroup M) (ι : M →* G)
      (a : ∀ j, Fin (n j) → M) (R : Subgroup M) (b : M → R) (s₀ : Z →* R)
      (l : R →* Λ) (d : R →* ℝ)
      (B : Type) (v : B → G) (D : Type) (cell : D → Finset (M ⧸ K))
      (ht : D → ℕ) (lead : D → Λ),
    let s := R.subtype.comp s₀
    let wt := fun x : M ⧸ K => l (b x.out)
    (∀ x, (b x).val⁻¹*x ∈ K) ∧
    (∀ x : R, x.val ∈ K → l x = 1 ∧ d x = 1) ∧
    (∀ x, 0 < d x) ∧
    let cl := DoubleCoset.mk H J
    let loc := DoubleCoset.mk N J
    (∀ k ∈ K, ι k ∈ J) ∧
    (∀ m, ι m ∈ Subgroup.normalizer (N : Set G)) ∧
    (∀ x y, loc (ι x) = loc (ι y) → (↑x : M ⧸ K) = ↑y) ∧
    (∀ j l, loc (g j l) = loc (ι (a j l))) ∧
    (∀ b, v b ∈ Subgroup.normalizer (N : Set G)) ∧
    (∀ x : G, ∃ b m, cl (v b * ι m) = cl x) ∧
    (∀ t k, k * s t = s t * k) ∧
    (∀ t b m, cl (z t * (v b * ι m)) = cl (v b * ι (m * s t))) ∧
    (∀ x, ∃! d, x ∈ cell d) ∧
    (∀ d x y, x ∈ cell d → (y ∈ cell d ↔ ∃ k ∈ K, k • x = y)) ∧
    (∀ i, ∃ x ∈ cell i, wt x = lead i) ∧
    (∀ i j, ht j ≤ ht i → j ≠ i → ∀ x ∈ cell j, wt x ≠ lead i) ∧
    (∀ j, (∑ k, MonoidAlgebra.single (l (b (a j k))) (d (b (a j k)) : ℂ)) = P j)

theorem iwasawaData (N H J : Subgroup G) (P : S → MonoidAlgebra ℂ Λ) (n : S → ℕ)
    (g : ∀ j, Fin (n j) → G) (z : Z →* G)
    (hp : ∀ j, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (n j)), ∀ i, (g j (e i))⁻¹*k*g j i ∈ J)
    (data : IwasawaData N H J P n g z) :
    ∃ L : Z →* MonoidAlgebra ℂ Λ, KernelData N H J P L n g z := by
  classical
  obtain ⟨M,gm,K,ι,a,R,b,s₀,l,d,B,v,D,cell,ht,lead,dec,unit,pos,hk,hn,sep,ha,hv,cover,cent,
    shift,part,orb,top,low,base⟩ := data
  let s := R.subtype.comp s₀
  let ω := monomialWeight l d
  let ψ := fun x : M ⧸ K => ω (b x.out)
  have one (x : R) (h : x.val ∈ K) : ω x = 1 := by
    change MonoidAlgebra.single (l x) (d x : ℂ) = 1
    rw [(unit x h).1,(unit x h).2,Complex.ofReal_one]
    rfl
  obtain ⟨mk,cov,mult⟩ := iwasawaWeight K R b ω dec one
  refine ⟨ω.comp s₀,M,gm,K,ι,a,s,B,v,D,cell,ht,lead,ψ,hk,hn,sep,ha,hv,cover,cent,shift,
    part,orb,?_,?_,?_,?_⟩
  · intro i
    exact leadPositive (cell i) (fun x => l (b x.out)) (fun x => d (b x.out))
      (fun x => pos _) (lead i) (top i)
  · intro i j hij ne
    exact leadAbsent (cell j) (fun x => l (b x.out)) (fun x => d (b x.out)) (lead i) (low i j hij ne)
  · intro j m
    have eq : (∑ k, ψ ↑(a j k)) = P j := by
      simp only [ψ,mk]
      exact base j
    rw [← eq]
    exact mult _ (a j) (leviPermutation ι hk hn sep (g j) (a j) (ha j) (hp j)) m
  · intro t m
    rw [cent t m,mul_comm (ψ _)]
    exact cov (s₀ t) m
#print axioms iwasawaData
end V1Assembly
