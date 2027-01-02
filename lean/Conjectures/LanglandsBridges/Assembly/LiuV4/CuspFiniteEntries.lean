import Conjectures.LanglandsBridges.Assembly.LiuV4.ParabolicLocal
namespace LiuGlobalTransfer.Parabolic
set_option maxHeartbeats 6000000
variable {I R A : Type} [Fintype I] [DecidableEq I] [CommRing R] [Group A]
  (ρ : A →* Matrix I I R) (e : I → ℤ)

theorem radicalClosed (S : Set A) (hr : ∀ x ∈ S, Radical e (ρ x)) {x : A}
    (hx : x ∈ Submonoid.closure S) : Radical e (ρ x) := by
  induction hx using Submonoid.closure_induction_left with
  | one => rw [map_one]; exact fun _ _ _ => rfl
  | mul_left a ha b _ hb =>
    rw [map_mul]
    intro s t hst
    have q : ((ρ a - 1) * ρ b) s t = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro v _
      by_cases h : e s ≤ e v
      · simp [Matrix.sub_apply,hr a ha s v h]
      · rw [hb v t (by omega),Matrix.one_apply,ite_eq_right (by intro he;subst t;omega),mul_zero]
    rw [sub_mul,one_mul,Matrix.sub_apply,sub_eq_zero] at q
    exact q.trans (hb s t hst)

theorem entryFinite (p : ℕ) [Fact p.Prime] [Module (ZMod p) R]
    (S : Set A) (hs : S.Finite) (hr : ∀ x ∈ S, Radical e (ρ x)) (i j : I) :
    ((fun x => ρ x i j) '' (Submonoid.closure S : Set A)).Finite := by
  classical
  let Y := fun k => (fun x => ρ x k j) '' (Submonoid.closure S : Set A)
  suffices ∀ d : ℕ, ∀ k : I, e k - e j ≤ d → (Y k).Finite from
    this (e i - e j).toNat i (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hk
    let Z := fun l => if e l < e k then Y l else ∅
    have earlier (l : I) : (Z l).Finite := by
      unfold Z
      split
      · by_cases hlj : e l ≤ e j
        · apply (Set.finite_singleton ((1 : Matrix I I R) l j)).subset
          rintro _ ⟨x,hx,rfl⟩
          change ρ x l j = _
          have hrad := radicalClosed ρ e S hr hx
          exact hrad l j hlj
        exact ih (e l - e j).toNat (by omega) l (by omega)
      · exact Set.finite_empty
    let W := fun l => Set.image2 (· * ·) ((fun a => (ρ a - 1) k l) '' S) (Z l)
    let T := insert ((1 : Matrix I I R) k j) (⋃ l, W l)
    have ht : T.Finite := (Set.finite_iUnion fun l =>
      (hs.image (fun a => (ρ a - 1) k l)).image2 (· * ·) (earlier l)).insert _
    let V := Submodule.span (ZMod p) T
    let : FiniteDimensional (ZMod p) V := FiniteDimensional.span_of_finite _ ht
    have fin : Finite V := Module.finite_of_finite (ZMod p)
    apply (Set.finite_coe_iff.mp fin).subset
    rintro _ ⟨x,hx,rfl⟩
    change ρ x k j ∈ V
    induction hx using Submonoid.closure_induction_left with
    | one => rw [map_one]; exact Submodule.subset_span (Set.mem_insert _ _)
    | mul_left a ha b hb ihb =>
      have q : ((ρ a - 1) * ρ b) k j ∈ V := by
        rw [Matrix.mul_apply]
        apply Submodule.sum_mem
        intro l _
        by_cases h : e l < e k
        · apply Submodule.subset_span
          apply Set.mem_insert_of_mem
          apply Set.mem_iUnion.mpr
          exact ⟨l,_,⟨a,ha,rfl⟩,_,by simp only [Z,ite_eq_left h]; exact ⟨b,hb,rfl⟩,rfl⟩
        · rw [Matrix.sub_apply,hr a ha k l (by omega),sub_self,zero_mul]
          exact V.zero_mem
      rw [sub_mul,one_mul,Matrix.sub_apply] at q
      rw [map_mul]
      exact (sub_add_cancel _ _ : (ρ a * ρ b) k j - ρ b k j + ρ b k j = _ ) ▸ V.add_mem q ihb
#print axioms entryFinite
end LiuGlobalTransfer.Parabolic
