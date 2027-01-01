import Mathlib
import Conjectures.SampleCompression.LabelSensitivity.Rule
import Conjectures.SampleCompression.LabelSensitivity.Replication

namespace PairLift

open PairRule PairRep

variable {X : Type} {H : Set (X → Bool)} {m : ℕ}

/-- Restrict inputs and predictions to a transversal of the clone fibers. -/
private def onSection (d : Rule (X × Fin m)) (v : X → Fin m) : Rule X :=
  fun i j a b k => d (i, v i) (j, v j) a b (k, v k)

private theorem works_onSection {d : Rule (X × Fin m)}
    (hd : Works (pull Prod.fst H) d) (v : X → Fin m) : Works H (onSection d v) := by
  constructor
  · intro i j a b
    funext k
    exact congrFun (hd.1 (i, v i) (j, v j) a b) (k, v k)
  intro f hf S hS
  let e : X ↪ X × Fin m := ⟨fun i => (i, v i), fun _ _ eq => congrArg Prod.fst eq⟩
  obtain ⟨x, hx, y, hy, hxy, fit⟩ := hd.2 (f ∘ Prod.fst) ⟨f, hf, rfl⟩
    (S.map e) (by rwa [Finset.card_map])
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  refine ⟨i, hi, j, hj, fun eq => hxy (congrArg e eq), ?_⟩
  exact fun k hk => fit (e k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)

private theorem rich_onSection (v : X → Fin m) {i j : X} (hr : Rich H i j) :
    Rich (pull Prod.fst H) (i, v i) (j, v j) := by
  intro a b
  obtain ⟨f, hf, hi, hj⟩ := hr a b
  exact ⟨f ∘ Prod.fst, ⟨f, hf, rfl⟩, hi, hj⟩

private theorem active_onSection {d : Rule (X × Fin m)} {v : X → Fin m} {i j : X}
    (ha : Active H (onSection d v) i j) :
    Active (pull Prod.fst H) d (i, v i) (j, v j) := by
  obtain ⟨hij, k, hik, hjk, a, b, c, e, hne⟩ := ha
  exact ⟨rich_onSection v hij, (k, v k), rich_onSection v hik, rich_onSection v hjk,
    a, b, c, e, hne⟩

/-- Store the two displaced section values in the active ordered clone pair.
The other values of the section stay in place. -/
private theorem section_count [Finite X] (H : Set (X → Bool)) (d : Rule (X × Fin m)) :
    Nat.card (Σ v : X → Fin m, {p : X × X // Active H (onSection d v) p.1 p.2}) * m^2 ≤
      Nat.card (X → Fin m) * Count (pull Prod.fst H) d := by
  classical
  let A (v : X → Fin m) := {p : X × X // Active H (onSection d v) p.1 p.2}
  let B := {p : (X × Fin m) × (X × Fin m) // Active (pull Prod.fst H) d p.1 p.2}
  let put (v : X → Fin m) (i j : X) (u w : Fin m) :=
    fun k => if k = i then u else if k = j then w else v k
  let encode : (Sigma A × (Fin m × Fin m)) → (X → Fin m) × B := fun z =>
    let v := z.1.1
    let i := z.1.2.val.1
    let j := z.1.2.val.2
    (put v i j z.2.1 z.2.2, ⟨((i, v i), (j, v j)), active_onSection z.1.2.property⟩)
  have inj : Function.Injective encode := by
    rintro ⟨⟨v, ⟨⟨i, j⟩, hp⟩⟩, u, w⟩ ⟨⟨v', ⟨⟨i', j'⟩, _⟩⟩, u', w'⟩ eq
    have pair := congrArg (fun z => z.2.val) eq
    change ((i, v i), (j, v j)) = ((i', v' i'), (j', v' j')) at pair
    simp only [Prod.mk.injEq] at pair
    rcases pair with ⟨⟨rfl, hi⟩, rfl, hj⟩
    have rest : put v i j u w = put v' i j u' w' := congrArg Prod.fst eq
    have hji : j ≠ i := hp.1.ne.symm
    have hu : u = u' := by simpa [put] using congrFun rest i
    have hw : w = w' := by simpa [put, hji] using congrFun rest j
    have hv : v = v' := by
      funext k
      by_cases hki : k = i
      · exact hki.symm ▸ hi
      by_cases hkj : k = j
      · exact hkj.symm ▸ hj
      simpa [put, hki, hkj] using congrFun rest k
    subst v' u' w'
    rfl
  have bound := Nat.card_le_card_of_injective encode inj
  simp only [Nat.card_prod, Nat.card_fin] at bound
  rw [pow_two]
  exact bound

/-- Any uniform lower bound for ordered active pairs scales quadratically
under replication, even for decoders that distinguish the copies. -/
theorem lower {X : Type} [Finite X] {H : Set (X → Bool)} {t : ℕ}
    (h : ∀ g : Rule X, Works H g → t ≤ Count H g) {m : ℕ} (hm : 0 < m)
    (d : Rule (X × Fin m)) (hd : Works (pull Prod.fst H) d) :
    t * m^2 ≤ Count (pull Prod.fst H) d := by
  classical
  let _ := Fintype.ofFinite X
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let A (v : X → Fin m) := {p : X × X // Active H (onSection d v) p.1 p.2}
  have total : Nat.card (X → Fin m) * t ≤ Nat.card (Sigma A) := by
    rw [Nat.card_sigma]
    calc
      _ = ∑ _v : X → Fin m, t := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ _ := Finset.sum_le_sum (fun v _ => h (onSection d v) (works_onSection hd v))
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := X → Fin m))
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ total).trans (section_count H d)

end PairLift
