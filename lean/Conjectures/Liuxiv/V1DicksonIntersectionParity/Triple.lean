import Mathlib

namespace DickInt
open Module Submodule LinearMap.BilinForm

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} {m : ℕ}

def Lag (Q : QuadraticForm K V) (m : ℕ) (A : Submodule K V) :=
  finrank K A = m ∧ ∀ x ∈ A, Q x = 0

abbrev pol (Q : QuadraticForm K V) : LinearMap.BilinForm K V := Q.polarBilin

lemma van {A : Submodule K V} (ha : Lag Q m A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    pol Q x y = 0 := by
  change Q (x+y) - Q x - Q y = 0
  rw [ha.2 _ (A.add_mem hx hy), ha.2 _ hx, ha.2 _ hy, sub_zero, sub_zero]

lemma odim (hn : (pol Q).Nondegenerate) (A : Submodule K V) :
    finrank K A + finrank K ((pol Q).orthogonal A) = finrank K V := by
  rw [finrank_orthogonal hn, Nat.add_sub_of_le (Submodule.finrank_le _)]

lemma os (hn : (pol Q).Nondegenerate) (hm : finrank K V = 2*m)
    {A : Submodule K V} (ha : Lag Q m A) :
    (pol Q).orthogonal A = A := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact fun _ hx _ hy => van ha hy hx
  · have := odim hn A
    have := ha.1
    omega

lemma osup (Q : QuadraticForm K V) (A C : Submodule K V) :
    (pol Q).orthogonal (A ⊔ C) = (pol Q).orthogonal A ⊓ (pol Q).orthogonal C := by
  apply le_antisymm (le_inf (LinearMap.BilinForm.orthogonal_le le_sup_left) (LinearMap.BilinForm.orthogonal_le le_sup_right))
  intro y hy x hx
  obtain ⟨a,ha,c,hc,rfl⟩ := mem_sup.mp hx
  rw [map_add, LinearMap.add_apply, hy.1 a ha, hy.2 c hc, add_zero]

lemma step (hn : (pol Q).Nondegenerate) (hm : finrank K V = 2*m)
    {A D : Submodule K V} (ha : Lag Q m A) (hd : Lag Q m D) {x : V}
    (hxd : x ∈ D) (hxa : x ∉ A) :
    ∃ A' : Submodule K V, Lag Q m A' ∧
      finrank K (A ⊓ D : Submodule K V) < finrank K (A' ⊓ D : Submodule K V) ∧
      ∀ C, Lag Q m C → (finrank K (A ⊓ C : Submodule K V) +
        finrank K (A' ⊓ C : Submodule K V)) % 2 = 1 := by
  let W := A ⊔ span K {x}
  let U := (pol Q).orthogonal W
  let A' := U ⊔ span K {x}
  have hu (y : V) : y ∈ U ↔ y ∈ A ∧ pol Q x y = 0 := by
    unfold U W
    rw [osup, os hn hm ha, orthogonal_span_singleton_eq_toLin_ker]
    rfl
  have hua : U ≤ A := fun y hy => ((hu y).mp hy).1
  have hdw : finrank K W = m+1 := (finrank_sup_span_singleton hxa).trans (by rw [ha.1])
  have hdu : finrank K U + 1 = m := by
    have h : finrank K W + finrank K U = finrank K V := odim hn W
    omega
  have hda : finrank K A' = m := (finrank_sup_span_singleton
    (show x ∉ U from fun h => hxa (hua h))).trans hdu
  have hform (y : V) (hy : y ∈ A) (a : K) :
      Q (y + a • x) = a * pol Q x y := by
    rw [add_comm, QuadraticMap.map_add Q, Q.map_smul, hd.2 _ hxd, ha.2 _ hy,
      smul_zero, add_zero, zero_add]
    change pol Q (a • x) y = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨A', ⟨hda,?_⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨u,hu',v,hv,rfl⟩ := mem_sup.mp hy
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
    rw [hform u (hua hu') a, ((hu u).mp hu').2, mul_zero]
  · apply Submodule.finrank_lt_finrank_of_lt
    constructor
    · intro y hy
      exact ⟨mem_sup_left ((hu y).mpr ⟨hy.1, van hd hxd hy.2⟩),hy.2⟩
    · intro hh
      exact hxa (hh (show x ∈ (A' ⊓ D : Submodule K V) from
        ⟨mem_sup_right (mem_span_singleton_self x),hxd⟩)).1
  · intro C hc
    have hsup : A ⊔ A' = W := by
      unfold A' W
      rw [← sup_assoc, sup_eq_left.mpr hua]
    have hi : A ⊓ A' = U := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq (le_inf hua le_sup_left)
      change finrank K U = finrank K (A ⊓ A' : Submodule K V)
      have e := finrank_sup_add_finrank_inf_eq A A'
      rw [hsup, ha.1, hda] at e
      omega
    have hsup' : (A ⊓ C) ⊔ (A' ⊓ C) = W ⊓ C := by
      apply le_antisymm
      · rw [← hsup]
        exact sup_le (inf_le_inf_right C le_sup_left) (inf_le_inf_right C le_sup_right)
      intro y hy
      obtain ⟨w,hc'⟩ := (mem_inf.mp hy)
      obtain ⟨u,hu',v,hv,rfl⟩ := mem_sup.mp w
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hv
      have hz := hc.2 _ hc'
      rw [hform u hu' a] at hz
      rcases mul_eq_zero.mp hz with he|he
      · exact mem_sup_left ⟨by simpa [he] using hu',hc'⟩
      · exact mem_sup_right ⟨mem_sup.mpr ⟨u,(hu u).mpr ⟨hu',he⟩,_,smul_mem _ _ (mem_span_singleton_self x),rfl⟩,hc'⟩
    have hinf' : (A ⊓ C) ⊓ (A' ⊓ C) = U ⊓ C := by rw [inf_inf_inf_comm, inf_idem, hi]
    have hwc := odim hn (W ⊔ C)
    rw [osup, os hn hm hc] at hwc
    change finrank K (W ⊔ C : Submodule K V) + finrank K (U ⊓ C : Submodule K V) = _ at hwc
    have e := finrank_sup_add_finrank_inf_eq W C
    have e' := finrank_sup_add_finrank_inf_eq (A ⊓ C) (A' ⊓ C)
    rw [hsup', hinf'] at e'
    rw [hc.1] at e
    omega

lemma triple (hn : (pol Q).Nondegenerate) (hm : finrank K V = 2*m)
    {A D C : Submodule K V} (ha : Lag Q m A) (hd : Lag Q m D) (hc : Lag Q m C) :
    (finrank K (A ⊓ D : Submodule K V) + finrank K (A ⊓ C : Submodule K V) +
      finrank K (D ⊓ C : Submodule K V)) % 2 = m % 2 := by
  suffices hh : ∀ d : ℕ, ∀ P, Lag Q m P → m ≤ finrank K (P ⊓ D : Submodule K V) + d →
      (finrank K (P ⊓ D : Submodule K V) + finrank K (P ⊓ C : Submodule K V) +
      finrank K (D ⊓ C : Submodule K V)) % 2 = m % 2 from hh m A ha (by omega)
  intro d
  induction d with
  | zero =>
    intro P hp he
    have h : P ⊓ D = P := Submodule.eq_of_le_of_finrank_le inf_le_left (by simpa [hp.1] using he)
    have h' := Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp h) (hp.1.trans hd.1.symm)
    subst P
    rw [inf_idem, hd.1]
    omega
  | succ d ih =>
    intro P hp he
    by_cases hh : D ≤ P
    · have h' := Submodule.eq_of_le_of_finrank_eq hh (hd.1.trans hp.1.symm)
      subst P
      rw [inf_idem, hd.1]
      omega
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (D : Set V) ⊆ P from hh)
    obtain ⟨P',hp',hlt,hs⟩ := step hn hm hp hd hx hx'
    have i := ih P' hp' (by omega)
    have p := hs C hc
    have q := hs D hd
    omega

end DickInt
