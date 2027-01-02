import Conjectures.LanglandsBridges.Assembly.LiuV4.DualCR
namespace LiuGlobalTransfer.Dual
open PinEquivariant
set_option maxHeartbeats 4000000
variable {k Γ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] {n m : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}
def SS (x : M k n) := ∃ b : (M k n)ˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
def TwSS (σ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : M k n) :=
  ∃ d : ℕ, 0 < d ∧ σ (g^d) = 1 ∧ SS (((List.range d).map fun i => act (σ (g^i)) x).prod)
def Jord (σ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x u s : G) :=
  (u.val.val - 1)^n = 0 ∧ TwSS σ g s.val.val ∧
  u.val.val * s.val.val = s.val.val * act (σ g) u.val.val ∧ x = u*s

theorem pieces (e : G ≃* H) (he : Poly e) (s u : G) (hc : Commute s u)
    (hs : SS s.val.val) (hu : (u.val.val-1)^n = 0) :
    SS (e s).val.val ∧ ((e u).val.val-1)^m = 0 := by
  choose P hp using he
  have hh := Conjectures.LanglandsBridges.SatakeMultiplicativeJordanFunctor k n m G
    (H.subtype.comp e.toMonoidHom) (fun i j => P (true,i,j)) (by
      intro x i j
      have h : ICv.coord x.val = fun z : Z n =>
          (if z.1 then x.val else x.val⁻¹).val z.2.1 z.2.2 := by
        funext ⟨t,a,b⟩
        cases t <;> rfl
      have a := hp (true,i,j) x
      rw [h] at a
      exact a) s u hc ((TJ.diag_iff _).mp hs) ⟨n,hu⟩
  exact ⟨(TJ.diag_iff _).mpr hh.1,TJ.nilpow hh.2.1⟩

theorem unip (e : G ≃* H) (he : Poly e) (u : G) (hu : (u.val.val-1)^n = 0) :
    ((e u).val.val-1)^m = 0 := by
  apply (pieces e he 1 u (Commute.one_left _) _ hu).2
  exact ⟨1,fun i j hij => by simp [hij]⟩

omit [IsAlgClosed k] [CharZero k] in
theorem prodVal (a : Stable G σ) (g : Γ) (s : G) (d : ℕ) :
    (((List.range d).map fun i => rot a (g^i) s).prod).val.val =
      ((List.range d).map fun i => act (σ (g^i)) s.val.val).prod := by
  let v := (Units.coeHom _).comp G.subtype
  change v _ = _
  rw [map_list_prod,List.map_map]
  rfl

theorem twMap (a : Stable G σ) (b : Stable H τ) (e : G ≃* H) (he : Poly e)
    (ht : Equivariance σ τ e) (hk : ∀ g, σ g = 1 ↔ τ g = 1)
    (g : Γ) (s : G) (h : TwSS σ g s.val.val) : TwSS τ g (e s).val.val := by
  obtain ⟨d,hd,hd',hs⟩ := h
  refine ⟨d,hd,(hk _).mp hd',?_⟩
  rw [←prodVal a] at hs
  rw [←prodVal b]
  have h1 : ((1 : G).val.val - 1)^n = 0 := by
    apply TJ.nilpow
    change IsNilpotent ((1 : M k n) - 1)
    rw [sub_self]
    exact ⟨1,pow_one _⟩
  have hh := (pieces e he _ 1 (Commute.one_right _) hs h1).1
  rw [map_list_prod,List.map_map] at hh
  simpa only [Function.comp_def,ht.rot_eq a b] using hh

theorem jordanMap (a : Stable G σ) (b : Stable H τ) (e : G ≃* H) (he : Poly e)
    (ht : Equivariance σ τ e) (hk : ∀ g, σ g = 1 ↔ τ g = 1)
    (g : Γ) (x u s : G) (h : Jord σ g x u s) : Jord τ g (e x) (e u) (e s) := by
  obtain ⟨hu,hs,hc,rfl⟩ := h
  have h' : u*s = s * rot a g u := ext hc
  have hy := congrArg e h'
  rw [map_mul,map_mul,ht.rot_eq a b] at hy
  exact ⟨unip e he u hu,twMap a b e he ht hk g s hs,congrArg (fun z : H => z.val.val) hy,map_mul _ _ _⟩
#print axioms jordanMap
end LiuGlobalTransfer.Dual
