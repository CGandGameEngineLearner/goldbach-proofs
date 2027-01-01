import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Defs

namespace BR
variable {m : ℕ} {R : Type} [CommRing R]

def Pos (S : Masks m) (i j : Fin m) := (i,j) ∈ S.1 ∨ (j,i) ∈ S.1
def Neg (S : Masks m) (i j : Fin m) := (i,j) ∈ S.2 ∨ (j,i) ∈ S.2
structure Reg (S : Masks m) : Prop where
  down : ∀ a b i j : Fin m, Pos S a b → i ≤ a → j ≤ b → i < j → (i,j) ∈ S.1
  up : ∀ a b i j : Fin m, Neg S a b → a ≤ i → b ≤ j → i < j → (i,j) ∈ S.2
  cross : ∀ a b c d : Fin m, Pos S a b → Neg S c d → c ≤ b → a.val+1 < d.val

def Reach (S : Masks m) : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → Prop
  | .inl i, .inl j => i < j
  | .inr i, .inr j => j < i
  | .inl i, .inr j => ∃ a b, Pos S a b ∧ i ≤ a ∧ j ≤ b
  | .inr i, .inl j => ∃ a b, Neg S a b ∧ a ≤ i ∧ b ≤ j

theorem reg_trans {S : Masks m} (hs : Reg S) {i j k : Fin m ⊕ Fin m}
    (h : Reach S i j) (t : Reach S j k) : Reach S i k := by
  cases i <;> cases j <;> cases k <;> simp only [Reach] at *
  · exact lt_trans h t
  · obtain ⟨a,b,hab,ha,hb⟩ := t
    exact ⟨a,b,hab,h.le.trans ha,hb⟩
  · obtain ⟨a,b,hab,ha,hb⟩ := h
    obtain ⟨c,d,hcd,hc,hd⟩ := t
    have hh := hs.cross _ _ _ _ hab hcd (hc.trans hb)
    omega
  · obtain ⟨a,b,hab,ha,hb⟩ := h
    exact ⟨a,b,hab,ha,t.le.trans hb⟩
  · obtain ⟨a,b,hab,ha,hb⟩ := h
    exact ⟨a,b,hab,ha,hb.trans t.le⟩
  · obtain ⟨a,b,hab,ha,hb⟩ := h
    obtain ⟨c,d,hcd,hc,hd⟩ := t
    have hh := hs.cross d c b a (Or.symm hcd) (Or.symm hab) (hb.trans hc)
    omega
  · obtain ⟨a,b,hab,ha,hb⟩ := t
    exact ⟨a,b,hab,ha.trans h.le,hb⟩
  · exact lt_trans t h

def supp (S : Masks m) (g : G m R) := ∀ i j, (g.val-1) i j ≠ 0 → Reach S i j

theorem zz {S : Masks m} {x y : G m R} (hx : supp S x) (hy : supp S y)
    (i j : Fin m ⊕ Fin m) (h : ∀ k, Reach S i k → Reach S k j → False) :
    (x*y).val i j = x.val i j + y.val i j - (1 : M m R) i j := by
  have hz : ((x.val-1)*(y.val-1)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : (x.val-1) i k = 0
    · rw [e,zero_mul]
    have ee : (y.val-1) k j = 0 := by_contra fun q => h _ (hx _ _ e) (hy _ _ q)
    rw [ee,mul_zero]
  rw [sub_mul,mul_sub,one_mul,mul_one,Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply] at hz
  rw [Units.val_mul]
  linear_combination hz

theorem suppMul {S : Masks m} (hs : Reg S) {x y : G m R}
    (hx : supp S x) (hy : supp S y) : supp S (x*y) := by
  intro i j h
  by_contra e
  have x0 := not_not.mp (mt (hx i j) e)
  have y0 := not_not.mp (mt (hy i j) e)
  simp only [Matrix.sub_apply,sub_eq_zero] at x0 y0
  apply h
  rw [Matrix.sub_apply,zz hx hy i j (fun _ a b => e (reg_trans hs a b)),x0,y0,add_sub_cancel_right,sub_self]

theorem suppAdd {S : Masks m} (hs : Reg S) {x y : G m R}
    (hx : supp S x) (hy : supp S y) : ψ (x*y) = ψ x + ψ y := by
  unfold ψ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i h
    rw [zz hx hy,Matrix.one_apply_ne (show Sum.inl i ≠ (Sum.inl j : Fin m ⊕ Fin m)
      by intro a; have e := Sum.inl.inj a; omega),sub_zero]
    rintro (k|k) p q <;> simp only [Reach] at p q
    · omega
    obtain ⟨a,b,hab,ha,hb⟩ := p
    obtain ⟨c,d,hcd,hc,hd⟩ := q
    have hh := hs.cross _ _ _ _ hab hcd (hc.trans hb)
    omega
  · simp
end BR