import Conjectures.LanglandsBridges.Assembly.Core.Paired
namespace LiuJordan.Realization
variable {G H : Type} [Group G] [Group H]

theorem factors (X : Realization G) (x : G) :
    ∃ u : MatUnits X.n, Commute (X.ι (X.part x)) u ∧ X.ι x = X.ι (X.part x) * u ∧
      Semi (X.ι (X.part x)) ∧ Uni u := by
  obtain ⟨u,c,e,hs,hu⟩ := (split _ X.closed (X.ι.rangeRestrict x)).choose_spec
  rw [X.matrix]
  exact ⟨u.val,congrArg Subtype.val c.eq,congrArg Subtype.val e,hs,hu⟩

theorem paired_part (X : Realization G) (Y : Realization H)
    (F : G → H) (reg : ∃ P : Fin Y.n → Fin Y.n → Poly X.n,
      ∀ x : G, ∀ i j, (Y.ι (F x)).val i j = eval (X.ι x) (P i j))
    (x : G) (t z : H) (ht : Semi (Y.ι t)) (hp : ∀ r : ℕ, z^r = F (x^r) * t^r) :
    Y.part z = F (X.part x) * t := by
  obtain ⟨P,hP⟩ := reg
  obtain ⟨u,cs,ex,hs,hu⟩ := X.factors x
  obtain ⟨v,ca,ez,ha,hv⟩ := Y.factors z
  have h := paired ℂ _ _ _ _ _ cs hs hu ht ca ha hv P
  have ee : ∀ r : ℕ, ∀ i j, ((Y.ι (Y.part z)*v)^r).val i j =
      ∑ l, eval ((X.ι (X.part x)*u)^r) (P i l) * (Y.ι t ^ r).val l j := by
    intro r i j
    rw [← ex,← ez,← map_pow,← map_pow, hp,map_mul,map_pow,Units.val_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => congrArg (· * _) (hP (x^r) i l)
  apply Y.faithful
  rw [map_mul]
  apply Units.ext
  ext i j
  rw [Units.val_mul,Matrix.mul_apply,h ee i j]
  exact Finset.sum_congr rfl fun l _ => congrArg (· * _) (hP (X.part x) i l).symm
end LiuJordan.Realization
#print axioms LiuJordan.Realization.paired_part
