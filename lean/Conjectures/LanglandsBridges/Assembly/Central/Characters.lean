import Conjectures.LanglandsBridges.Assembly.Central.Conclusion

open LiuSynthesis LiuAssembly
namespace LiuCentral
noncomputable section
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I] [∀ i, T2Space (G i)]

/-- A global multiplicative character trivial on the rational points and the chosen
level solves every finite system, with prescribed scalar tables. -/
theorem globalCharacter
    (Γ Z : Subgroup (Adeles G K)) (ω : Z →* ℂˣ)
    (hz : Z ≤ Subgroup.center (Adeles G K))
    (eta : Adeles G K →* ℂˣ)
    (hΓ : ∀ γ : Γ, eta γ.val = 1)
    (hZ : ∀ z : Z, eta z.val = ω z)
    (hL : ∀ k ∈ level G K Set.univ, eta k = 1)
    [CompactSpace (Adeles G K ⧸ (Γ ⊔ Z : Subgroup (Adeles G K)))]
    (hK : ∀ i, IsCompact (K i : Set (G i)))
    (U : Set I) (hU : (Uᶜ).Finite)
    (J X : U → Type) [∀ v, CommGroup (X v)]
    (a : ∀ v, J v → G v.val)
    (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
    (t : ∀ v, X v →* ℂˣ)
    (n : ∀ v, J v → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (hev : ∀ v j, ev v j (t v) =
      (n v j : ℂ) * (eta (RestrictedProduct.mulSingle K v.val (a v j))).val) :
    ∃ χ : ↥(Γ ⊔ Z : Subgroup (Adeles G K)) →* ℂˣ,
      (∀ f : Forms (Γ ⊔ Z) χ, ∀ γ : Γ, ∀ g, f.val (γ.val * g) = f.val g) ∧
      (∀ (P : Type) [AddCommGroup P] [Module ℂ P] (π : Representation ℂ (Adeles G K) P),
        Occurs (act (Γ ⊔ Z) χ) π → ∀ z : Z, ∀ x : P, π z.val x = (ω z).val • x) ∧
      Realizes G K U (act (Γ ⊔ Z) χ) J X a ev t := by
  let H := Γ ⊔ Z
  let χ := eta.comp H.subtype
  have hc : ∀ (h : H) (γ : Γ) (z : Z), h.val = γ.val * z.val → χ h = ω z := by
    intro h γ z eh
    change eta h.val = ω z
    rw [eh,map_mul,hΓ,hZ,one_mul]
  obtain ⟨hl,hc'⟩ := centralSubquotient Γ Z ω hz χ hc
  refine ⟨χ,hl,hc',?_⟩
  obtain ⟨D⟩ := productChart G K H hK
  let c : D.S → ℂ := fun s => (eta s.val).val
  have he (h : H) (s : D.S) (k : level G K Set.univ) :
      (eta (h.val * s.val * k.val)).val = (χ h).val * c s := by
    rw [map_mul,hL _ k.property,mul_one,map_mul]
    rfl
  have val (g : Adeles G K) : extend D χ c g = (eta g).val := by
    exact (he (D.left g) (D.index g) (D.right g)).symm.trans
      (congrArg (fun y => (eta y).val) (D.decompose g).symm)
  apply byFiniteTables G K H χ hK U hU J X a ev t n b cover hb D
  intro F
  refine ⟨c,?_,?_,?_⟩
  · intro hzero
    let s := D.index 1
    exact (eta s.val).ne_zero (congrFun hzero s)
  · intro s r h k e
    change (eta s.val).val = _
    rw [e,he]
  · rintro ⟨v,j⟩ _ s
    let ι := RestrictedProduct.mulSingleMonoidHom K v.val
    have hk (k : G v.val) (hk : k ∈ K v.val) : eta (ι k) = 1 :=
      hL _ (fixedSingle G K Set.univ ⟨v.val,trivial⟩ k hk)
    have eq (i : Fin (n v j)) : eta (ι (b v j i)) = eta (ι (a v j)) := by
      have hm := ((hb v j).1 (b v j i)).mpr ⟨i,by simp [(K v.val).one_mem]⟩
      obtain ⟨u,hu,w,hw,e⟩ := DoubleCoset.mem_doubleCoset.mp hm
      rw [e,map_mul ι,map_mul ι,map_mul eta,map_mul eta,hk u hu,hk w hw,one_mul,mul_one]
    change (∑ i, extend D χ c (s.val * ι (b v j i))) = ev v j (t v) * c s
    simp_rw [val,map_mul eta,eq,Units.val_mul]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hev,nsmul_eq_mul]
    change _ = (↑(n v j) * (eta (ι (a v j))).val) * (eta s.val).val
    ring

end
end LiuCentral
#print axioms LiuCentral.globalCharacter
