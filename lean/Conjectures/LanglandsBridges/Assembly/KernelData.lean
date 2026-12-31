import Conjectures.LanglandsBridges.Assembly.LeviLift
namespace V1Assembly
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
def KernelLaw : Prop :=
  (by
  classical
  exact
    ∀ (M X D Λ I B Y : Type) [Group M] [MulAction M X] [CommGroup Λ]
      (o : X) (K : Subgroup M) (cell : D → Finset X)
      (ht : D → ℕ) (lead : D → Λ)
      (ψ : X → MonoidAlgebra ℂ Λ)
      (n : I → ℕ) (a : ∀ i, Fin (n i) → M)
      (p : I → MonoidAlgebra ℂ Λ) (u : B → X → Y)
      (A : I → Module.End ℂ (Y → ℂ)),
    let polynomial := fun d => ∑ x ∈ cell d, ψ x
    (∀ k ∈ K, k • o = o) →
    (∀ x, ∃! d, x ∈ cell d) →
    (∀ d x y, x ∈ cell d → (y ∈ cell d ↔ ∃ k ∈ K, k • x = y)) →
    (∀ d, (polynomial d).coeff (lead d) ≠ 0) →
    (∀ d e, ht e ≤ ht d → e ≠ d → (polynomial e).coeff (lead d) = 0) →
    (∀ i, ∀ k ∈ K, ∃ τ : Equiv.Perm (Fin (n i)),
      ∀ j, k • (a i j • o) = a i (τ j) • o) →
    (∀ i m, (∑ j, ψ ((m * a i j) • o)) = ψ (m • o) * p i) →
    (∀ y, ∃ b, ∃ m : M, u b (m • o) = y) →
    (∀ i (F : Y → ℂ) b (m : M), A i F (u b (m • o)) =
      ∑ j, F (u b ((m * a i j) • o))) →
    ∀ (t : MonoidAlgebra ℂ Λ) (U : Module.End ℂ (Y → ℂ)),
      (t,U) ∈ Algebra.adjoin ℂ (Set.range (fun i => (p i,A i))) →
      ∃ w : X →₀ ℂ,
        (∀ k ∈ K, ∀ x, w (k • x) = w x) ∧
        (∑ x ∈ w.support, w x • ψ x) = ψ o * t ∧
        (∀ F b (m : M), U F (u b (m • o)) =
          ∑ x ∈ w.support, w x * F (u b (m • x))) ∧
        (t = 0 → w = 0 ∧ U = 0))

variable {G Λ Z S : Type} [Group G] [CommGroup Λ] [Group Z]
def KernelData (N H J : Subgroup G) (P : S → MonoidAlgebra ℂ Λ)
    (L : Z →* MonoidAlgebra ℂ Λ) (n : S → ℕ) (g : ∀ j, Fin (n j) → G) (z : Z →* G) : Prop := by
  classical
  exact ∃ (M : Type) (_ : Group M) (K : Subgroup M) (ι : M →* G)
      (a : ∀ j, Fin (n j) → M) (s : Z →* M)
      (B : Type) (v : B → G) (D : Type) (cell : D → Finset (M ⧸ K))
      (ht : D → ℕ) (lead : D → Λ) (ψ : M ⧸ K → MonoidAlgebra ℂ Λ),
    let Q := fun d => ∑ x ∈ cell d, ψ x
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
    (∀ d, (Q d).coeff (lead d) ≠ 0) ∧
    (∀ d e, ht e ≤ ht d → e ≠ d → (Q e).coeff (lead d) = 0) ∧
    (∀ j m, (∑ l, ψ ↑(m * a j l)) = ψ ↑m * P j) ∧
    (∀ t m, ψ ↑(m * s t) = ψ ↑m * L t)

theorem kernelRelation (law : KernelLaw) (N H J : Subgroup G) (le : N ≤ H)
    (P : S → MonoidAlgebra ℂ Λ) (L : Z →* MonoidAlgebra ℂ Λ) (n : S → ℕ)
    (g : ∀ j, Fin (n j) → G) (z : Z →* G)
    (hp : ∀ j, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (n j)), ∀ i, (g j (e i))⁻¹*k*g j i ∈ J)
    (hz : ∀ t, z t ∈ Subgroup.normalizer (H : Set G))
    (data : KernelData N H J P L n g z) :
    ∀ U : Ops H J, ((0 : MonoidAlgebra ℂ Λ),U) ∈ graph H J P L g z → U = 0 := by
  classical
  obtain ⟨M,gm,K,ι,a,s,B,v,D,cell,ht,lead,ψ,hk,hn,sep,ha,hv,cover,cent,shift,part,orb,top,low,
    he,hs⟩ := data
  choose u hu using fun b => leviCover (H:=H) K ι hk (v b)
  let o : M ⧸ K := ↑(1 : M)
  have ho (m : M) : m • o = (↑m : M ⧸ K) := congrArg (QuotientGroup.mk (s:=K)) (mul_one m)
  let I := S ⊕ Z
  let count : I → ℕ := Sum.elim n (fun _ => 1)
  let r : ∀ i : I, Fin (count i) → M := fun i => match i with
    | .inl j => a j
    | .inr t => fun _ => s t
  let p : I → MonoidAlgebra ℂ Λ := Sum.elim P L
  let A : I → Ops H J := Sum.elim (fun j => conv H J (g j)) (fun t => push H J (z t))
  have fix (k : M) (h : k ∈ K) : k • o = o := by
    rw [ho]
    exact QuotientGroup.eq.mpr (by simpa using K.inv_mem h)
  have perm (i : I) (k : M) (h : k ∈ K) : ∃ e : Equiv.Perm (Fin (count i)),
      ∀ j, k • (r i j • o) = r i (e j) • o := by
    cases i with
    | inl j =>
      obtain ⟨e,ee⟩ := leviPermutation ι hk hn sep (g j) (a j) (ha j) (hp j) k h
      exact ⟨e,fun l => by rw [← mul_smul,ho,ho]; exact ee l⟩
    | inr t =>
      refine ⟨Equiv.refl _,fun _ => ?_⟩
      change k • (s t • o) = s t • o
      rw [← mul_smul,cent,mul_smul,fix k h]
  have mult (i : I) (m : M) : (∑ l, ψ ((m*r i l) • o)) = ψ (m • o) * p i := by
    simp only [ho]
    cases i with
    | inl j => exact he j m
    | inr t =>
      change (∑ _ : Fin 1, ψ ↑(m*s t)) = ψ ↑m * L t
      simpa using hs t m
  have sur (y : Cosets H J) : ∃ b, ∃ m : M, u b (m • o) = y := by
    obtain ⟨b,m,h⟩ := cover y.out
    exact ⟨b,m,by rw [ho,hu]; exact h.trans (DoubleCoset.out_eq' y)⟩
  have act (i : I) (F : Cosets H J → ℂ) (b : B) (m : M) :
      A i F (u b (m • o)) = ∑ l, F (u b ((m*r i l) • o)) := by
    simp only [ho,hu]
    cases i with
    | inl j =>
      change conv H J (g j) F _ = ∑ l, F (DoubleCoset.mk H J (v b * ι (m * a j l)))
      rw [conv_eq H J _ (hp j)]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_mul,← mul_assoc]
      exact congrArg F (cosetTransport le (Subgroup.mul_mem _ (hv b) (hn m)) (ha j l))
    | inr t =>
      change push H J (z t) F _ = ∑ _ : Fin 1, F (DoubleCoset.mk H J (v b * ι (m * s t)))
      rw [push_eq H J _ (hz t)]
      simpa using congrArg F (shift t b m)
  intro U hu'
  have incl : graph H J P L g z ≤ Algebra.adjoin ℂ (Set.range fun i => (p i,A i)) := by
    apply Algebra.adjoin_le
    rintro _ (⟨j,rfl⟩|⟨t,rfl⟩)
    · exact Algebra.subset_adjoin ⟨Sum.inl j,rfl⟩
    · exact Algebra.subset_adjoin ⟨Sum.inr t,rfl⟩
  obtain ⟨_,_,_,_,kill⟩ := law M (M ⧸ K) D Λ I B (Cosets H J) o K cell ht lead ψ
    count r p u A fix part orb top low perm mult sur act 0 U (incl hu')
  exact (kill rfl).2
#print axioms kernelRelation
end V1Assembly
