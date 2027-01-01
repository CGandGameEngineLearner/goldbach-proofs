import Conjectures.LanglandsBridges.DegreeLatticeCharacterExtension

namespace BR

theorem ratio {k G D : Type} [Field k] [IsAlgClosed k] [CommGroup D] (n : ℕ)
    (hn : 2 ≤ n) (wt : G → D) (hd : ∀ x : D, x^n = 1) (a b : G → k)
    (test : ∀ w : List G, (w.map wt).prod = 1 → (w.map a).prod = (w.map b).prod) :
    ∃ χ : D →* kˣ, ∀ g, a g = (χ (wt g) : k) * b g := by
  classical
  have pn (g : G) : a g ^ n = b g ^ n := by
    simpa using test (List.replicate n g) (by simpa using hd (wt g))
  let H : Submonoid (D × kˣ) :=
    { carrier := {p | ∃ w : List G, (w.map wt).prod = p.1 ∧ (w.map b).prod ≠ 0 ∧
          (w.map a).prod = (p.2 : k) * (w.map b).prod}
      one_mem' := ⟨[],rfl,one_ne_zero,by simp⟩
      mul_mem' := by
        rintro x y ⟨v,hv,hv',ha⟩ ⟨w,hw,hw',hb⟩
        refine ⟨v++w,?_,?_,?_⟩
        · simp [hv,hw]
        · simpa using mul_ne_zero hv' hw'
        · simp [ha,hb];ring }
  have kill (p : D × kˣ) (hp : p ∈ H) (h : p.1 = 1) : p.2 = 1 := by
    obtain ⟨w,hw,hb,ha⟩ := hp
    apply Units.ext
    apply mul_right_cancel₀ hb
    rw [← ha,test w (hw.trans h),Units.val_one,one_mul]
  let L : Subgroup (D × kˣ) :=
    { H with
      inv_mem' := by
        intro x hx
        have h : x^n = 1 := Prod.ext (by simpa using hd x.1)
          (kill _ (H.pow_mem hx n) (by simpa using hd x.1))
        have eq : x⁻¹ = x^(n-1) := by
          apply mul_right_cancel (b:=x)
          rw [inv_mul_cancel,← pow_succ,Nat.sub_add_cancel (by omega),h]
        rw [eq]; exact H.pow_mem hx _ }
  let i := (MonoidHom.fst D kˣ).comp L.subtype
  let j := (MonoidHom.snd D kˣ).comp L.subtype
  have hi : Function.Injective i := by
    intro x y h
    apply div_eq_one.mp
    apply Subtype.ext
    have hh : i (x/y)=1 := by rw [map_div];exact div_eq_one.mpr h
    exact Prod.ext hh (kill _ (x/y).property hh)
  obtain ⟨χ,hχ⟩ := Latt.extend i j hi
  refine ⟨χ,fun g => ?_⟩
  by_cases hb : b g = 0
  · have ha : a g = 0 := eq_zero_of_pow_eq_zero ((pn g).trans (by rw [hb,zero_pow (by omega)]))
    rw [ha,hb,mul_zero]
  have ha : a g ≠ 0 := by
    intro h
    exact pow_ne_zero n hb ((pn g).symm.trans (by rw [h,zero_pow (by omega)]))
  let z := Units.mk0 (a g / b g) (div_ne_zero ha hb)
  have hz : (wt g,z) ∈ L := by
    refine ⟨[g],by simp,by simpa using hb,?_⟩
    simp [z,div_mul_cancel₀ _ hb]
  have hh : χ (wt g) = z := hχ ⟨_,hz⟩
  rw [hh]
  exact (div_mul_cancel₀ _ hb).symm

end BR