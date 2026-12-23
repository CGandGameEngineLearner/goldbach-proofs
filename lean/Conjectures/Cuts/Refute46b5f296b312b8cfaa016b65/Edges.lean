import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Layout
-- SPDX-License-Identifier: Apache-2.0

/-!
# Edges for a direct sum of independent square products
The three coordinates of a zero sum first identify the row, then the
three indices in the matrix product. Only the stated two sum conditions
are needed. No disjointness is assumed for the diagonal sumsets.
-/

namespace DoubleProduct
noncomputable section
variable {I J H : Type} [AddCommGroup H]

structure Pairs (A B : J → Finset H) : Prop where
  unique : ∀ i, ∀ x ∈ A i, ∀ y ∈ B i, ∀ u ∈ A i, ∀ v ∈ B i, x+y=u+v → x=u ∧ y=v
  sep : ∀ i j k, ∀ x ∈ A i, ∀ y ∈ B i, ∀ u ∈ A j, ∀ v ∈ B k, x+y=u+v → j=k

structure Encoding (I T G : Type) [AddCommGroup G] where
  x : I → T → T → G
  y : I → T → T → G
  z : I → T → T → G
  test : ∀ i j k p q q' r p' r',
    x i p q + y j q' r + z k p' r' = 0 ↔
      i = j ∧ j = k ∧ p = p' ∧ q = q' ∧ r = r'

private lemma fstZero {a b c : H} (h : a + -b + -c = 0) : a = c+b := by
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero, sub_eq_iff_eq_add] at h
  exact h

private lemma sndZero {a b c : H} (h : -b + a + -c = 0) : a = b+c := by
  rw [add_comm (-b), ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero,
    sub_eq_iff_eq_add, add_comm c] at h
  exact h

private lemma thdZero {a b c : H} (h : b + c + -a = 0) : a = c+b := by
  rw [← sub_eq_add_neg, sub_eq_zero] at h
  rw [h.symm, add_comm]

theorem encoding {A B : J → Finset H} (d : Pairs A B)
    (w : Rows I J) (l : ℕ) (large : ∀ j k, l ≤ (A j).card * (B k).card) :
    Nonempty (Encoding I (Fin l) (H × H × H)) := by
  classical
  have emb : ∀ i j, Nonempty (Fin l ↪ (A i × B j)) := by
    intro i j
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using large i j
  let f (i j : J) := Classical.choice (emb i j)
  let a (i : I) := f (w.a i) (w.c i)
  let b (i : I) := f (w.b i) (w.a i)
  let c (i : I) := f (w.c i) (w.b i)
  refine ⟨⟨
    fun i p q => ((a i p).1.val + (b i q).2.val, -(b i q).1.val, (a i p).2.val),
    fun j q r => (-(b j q).2.val, (b j q).1.val + (c j r).2.val, (c j r).1.val),
    fun k p r => (-(a k p).1.val, -(c k r).2.val, -((c k r).1.val + (a k p).2.val)),
    ?_⟩⟩
  intro i j k p q q' r p' r'
  constructor
  · intro h
    have h₁ := fstZero (congrArg Prod.fst h)
    have h₂ := sndZero (congrArg (fun z : H × H × H => z.2.1) h)
    have h₃ := thdZero (congrArg (fun z : H × H × H => z.2.2) h)
    have ha := d.sep (w.a i) (w.a k) (w.a j)
      _ (a i p).1.property _ (b i q).2.property _ (a k p').1.property _ (b j q').2.property h₁
    have hb := d.sep (w.b j) (w.b i) (w.b k)
      _ (b j q').1.property _ (c j r).2.property _ (b i q).1.property _ (c k r').2.property h₂
    have hc := d.sep (w.c k) (w.c j) (w.c i)
      _ (c k r').1.property _ (a k p').2.property _ (c j r).1.property _ (a i p).2.property h₃
    obtain ⟨rfl,rfl⟩ := w.apart i j k ha.symm hb.symm hc.symm
    obtain ⟨ea, eb⟩ := d.unique (w.a i) _ (a i p).1.property _ (b i q).2.property
      _ (a i p').1.property _ (b i q').2.property h₁
    obtain ⟨ec, ed⟩ := d.unique (w.b i) _ (b i q').1.property _ (c i r).2.property
      _ (b i q).1.property _ (c i r').2.property h₂
    obtain ⟨ee, ef⟩ := d.unique (w.c i) _ (c i r').1.property _ (a i p').2.property
      _ (c i r).1.property _ (a i p).2.property h₃
    exact ⟨rfl, rfl,
      (a i).injective (Prod.ext (Subtype.ext ea) (Subtype.ext ef.symm)),
      (b i).injective (Prod.ext (Subtype.ext ec.symm) (Subtype.ext eb)),
      (c i).injective (Prod.ext (Subtype.ext ee.symm) (Subtype.ext ed))⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> abel

end
end DoubleProduct
