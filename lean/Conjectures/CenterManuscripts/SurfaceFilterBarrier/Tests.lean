import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Quad

namespace SFB
noncomputable section

abbrev Item := ℤ × (Fin 4 → ℕ)
abbrev Atom := Bool × ℕ × List Item
abbrev Tests := List (List Atom)
abbrev QuadPt := Fin 4 → ℤ
def extend (t : ℤ) (p : Pt) : QuadPt := ![t,p 0,p 1,p 2]
def value (v : QuadPt) (l : List Item) := (l.map fun p => p.1 * ∏ i : Fin 4, v i ^ p.2 i).sum
def test (D : Tests) (v : QuadPt) : Prop :=
  ∃ row ∈ D, ∀ a ∈ row, a.1 = true ↔ if a.2.1 = 0 then 0 < value v a.2.2 else (a.2.1:ℤ) ∣ value v a.2.2
def itemSize (a : Item) := a.1.natAbs + 4*(a.2 0 + a.2 1 + a.2 2 + a.2 3) + 20
def wgt (l : List Item) := (l.map itemSize).sum
def mass (D : Tests) := ((D.flatten.map fun a => wgt a.2.2 + a.2.1)).sum
def modulus (D : Tests) := (mass D + 1).factorial

variable {N n : ℕ} {Q : Quad N} {v u : QuadPt}

lemma rep_item (h : ∀ i, Rep Q n (v i,u i)) (a : Item) :
    Rep Q (n+itemSize a) (a.1 * ∏ i : Fin 4, v i ^ a.2 i,a.1 * ∏ i : Fin 4, u i ^ a.2 i) := by
  let k := n + a.1.natAbs + 4*(a.2 0 + a.2 1 + a.2 2 + a.2 3)
  have hc : Rep Q k (both a.1) := Rep.base ((h 0).1.trans (by unfold k;omega))
    (Cost.const _ _ (by have := cap_gt k;unfold k at *; omega))
  have h1 (i : Fin 4) : Rep Q k ((v i,u i)^a.2 i) := by
    exact ((h i).pow _).mono (by fin_cases i <;> simp [k] <;> omega)
  simp only [Fin.prod_univ_four]
  have ha := ((h1 2).mul (h1 3))
  have hb := ((h1 1).mono (Nat.le_add_right _ 4)).mul ha
  have hd := ((h1 0).mono (Nat.le_add_right _ 8)).mul hb
  have he := ((hc.mono (Nat.le_add_right _ 12)).mul hd).mono
    (show k+12+4 ≤ n + itemSize a by unfold k itemSize;omega)
  simpa [both,mul_assoc,Prod.mk_mul_mk] using he

lemma rep_val (h : ∀ i, Rep Q n (v i,u i)) (l : List Item) :
    Rep Q (n+wgt l) (value v l,value u l) := by
  induction l with
  | nil => exact Rep.base ((h 0).1.trans (Nat.le_add_right _ _)) (Cost.zero _ _)
  | cons a l ih =>
    have ht := rep_item h a
    have hh : 2 ≤ itemSize a := by unfold itemSize; omega
    simp only [wgt,List.map_cons,List.sum_cons] at ih ⊢
    by_cases he : l = []
    · subst l; simpa [value] using ht
    have h2 : 2 ≤ (List.map itemSize l).sum := by
      cases l with
      | nil => contradiction
      | cons c l => simp only [List.map_cons,List.sum_cons,itemSize];omega
    let k := n + (itemSize a + (List.map itemSize l).sum) - 2
    have hu := (ht.mono (show n+itemSize a ≤ k by unfold k;omega)).add
      (ih.mono (by unfold k;omega))
    rw [show n + (itemSize a + (List.map itemSize l).sum) = k+2 by unfold k;omega]
    simpa [value,Prod.mk_add_mk] using hu

lemma modulus_pos (D : Tests) : 0 < modulus D := Nat.factorial_pos _
lemma mass_le {D : Tests} {r : List Atom} {a : Atom} (hr : r ∈ D) (ha : a ∈ r) :
    wgt a.2.2 + a.2.1 ≤ mass D := by
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨a,
    List.mem_flatten.mpr ⟨r,hr,ha⟩,rfl⟩)

lemma value_cong {m : ℤ} (h : ∀ i, v i ≡ u i [ZMOD m]) (l : List Item) :
    value v l ≡ value u l [ZMOD m] := by
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons a l ih =>
    simp only [value,List.map_cons,List.sum_cons,Fin.prod_univ_four] at ih ⊢
    exact ((Int.ModEq.refl a.1).mul ((((h 0).pow _).mul ((h 1).pow _)).mul
      ((h 2).pow _) |>.mul ((h 3).pow _))).add ih

lemma test_eq {D : Tests} (h : ∀ i, Rep Q n (v i,u i))
    (ho : Q.toArgs.Ok (cap (n+mass D+4))) (hc : ∀ i, v i ≡ u i [ZMOD modulus D]) :
    test D v ↔ test D u := by
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  apply iff_congr Iff.rfl
  have hh := mass_le hr ha
  split_ifs with he
  · exact ((rep_val h a.2.2).mono (by omega : n+wgt a.2.2 ≤ n+mass D)).sign ho
  have hd : (a.2.1:ℤ) ∣ modulus D := by
    exact_mod_cast Nat.dvd_factorial (by omega : 0 < a.2.1) (by omega : a.2.1 ≤ mass D+1)
  have hm := (value_cong hc a.2.2).of_dvd hd
  rw [← Int.modEq_zero_iff_dvd,← Int.modEq_zero_iff_dvd]
  exact ⟨fun e => hm.symm.trans e,fun e => hm.trans e⟩

end
end SFB
