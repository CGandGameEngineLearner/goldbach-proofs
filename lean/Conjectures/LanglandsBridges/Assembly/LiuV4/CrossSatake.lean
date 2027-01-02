import Conjectures.LanglandsBridges.Assembly.LiuV4.DualSatake
namespace LiuGlobalTransfer.Dual
open PinEquivariant
set_option maxHeartbeats 4000000
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}

def RegularHom (f : G →* H) := ∀ i j, ∃ b : MvPolynomial (Z n) k, ∀ x : G,
    (f x).val.val i j = MvPolynomial.eval (ICv.coord x.val) b

def Compatible (W : Set Γ) (σ : Γ →* Equiv.Perm (Fin n))
    (τ : Γ →* Equiv.Perm (Fin m)) (f : G →* H) (a : Γ → H) :=
  ∀ g ∈ W, ∀ x y : G, y.val.val = act (σ g) x.val.val →
    (f y).val.val * (a g).val.val = (a g).val.val * act (τ g) (f x).val.val

theorem pushCocy (A : Stable G σ) (B : Stable H τ) {W : Set Γ} (f : G →* H)
    (a : Γ → H) (ρ : Γ → G) (h : Compatible W σ τ f a)
    (ca : Cocy W τ a) (cr : Cocy W σ ρ) : Cocy W τ (fun g => f (ρ g) * a g) := by
  intro g hg t ht
  have e : ρ (g*t) = ρ g * rot A g (ρ t) := ext (cr g hg t ht)
  have d : a (g*t) = a g * rot B g (a t) := ext (ca g hg t ht)
  have k : f (rot A g (ρ t)) * a g = a g * rot B g (f (ρ t)) := ext (h g hg _ _ rfl)
  have u : rot B g (f (ρ t) * a t) = rot B g (f (ρ t)) * rot B g (a t) := by
    exact Subtype.ext (map_mul (reunit (τ g)) (f (ρ t)).val (a t).val)
  have hh : f (ρ (g*t)) * a (g*t) = f (ρ g) * a g * rot B g (f (ρ t) * a t) := by
    rw [e,d,u,map_mul,← mul_assoc, mul_assoc (f (ρ g)),k]
    simp only [mul_assoc]
  exact congrArg (fun z : H => z.val.val) hh

section
omit [Group Γ]
variable [TopologicalSpace Γ] [TopologicalSpace k] [IsTopologicalDivisionRing k]
theorem regularGeom (U : Set Γ) (e : G →* H) (he : RegularHom e) (ρ : Γ → G)
    (h : Geom U ρ) : Geom U (e ∘ ρ) := by
  have hv : ContinuousOn (fun g => (ρ g).val.val) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i j => continuousOn_iff_continuous_domRestrict.mp (h i j)
  have hi : ContinuousOn (fun g => (ρ g).val.inv) U := by
    intro g hg
    have hh : ContinuousAt Inv.inv (ρ g).val.val := continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse : k → k) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (ρ g).val.isUnit).ne_zero)
    have eq : (fun a => (ρ a).val.inv) = Inv.inv ∘ (fun a => (ρ a).val.val) :=
      funext fun a => (Matrix.inv_eq_right_inv (ρ a).val.val_inv).symm
    rw [eq]
    exact hh.comp_continuousWithinAt (f := fun a => (ρ a).val.val) (hv g hg)
  have hc : ContinuousOn (fun g => ICv.coord (ρ g).val) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_pi
    rintro ⟨s,i,j⟩
    cases s
    · exact (continuousOn_iff_continuous_domRestrict.mp hi).matrix_elem i j
    · exact (continuousOn_iff_continuous_domRestrict.mp hv).matrix_elem i j
  intro i j
  obtain ⟨P,hP⟩ := he i j
  change ContinuousOn (fun g => (e (ρ g)).val.val i j) U
  simp_rw [hP]
  exact (MvPolynomial.continuous_eval _).comp_continuousOn hc

theorem pushGeom (U : Set Γ) (f : G →* H) (hf : RegularHom f) (a : Γ → H)
    (ρ : Γ → G) (ha : Geom U a) (hr : Geom U ρ) :
    Geom U (fun g => f (ρ g) * a g) := by
  intro i j
  change ContinuousOn (fun g => ((f (ρ g)).val.val * (a g).val.val) i j) U
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun l _ => (regularGeom U f hf ρ hr i l).mul (ha l j)

end
variable [IsAlgClosed k] [CharZero k]
theorem regularPieces (e : G →* H) (he : RegularHom e) (s u : G) (hc : Commute s u)
    (hs : SS s.val.val) (hu : (u.val.val-1)^n = 0) :
    SS (e s).val.val ∧ ((e u).val.val-1)^m = 0 := by
  choose P hp using he
  have hh := Conjectures.LanglandsBridges.SatakeMultiplicativeJordanFunctor k n m G
    (H.subtype.comp e) P (by
      intro x i j
      have h : ICv.coord x.val = fun z : Z n =>
          (if z.1 then x.val else x.val⁻¹).val z.2.1 z.2.2 := by
        funext ⟨t,a,b⟩
        cases t <;> rfl
      have a := hp i j x
      rw [h] at a
      exact a) s u hc ((TJ.diag_iff _).mp hs) ⟨n,hu⟩
  exact ⟨(TJ.diag_iff _).mpr hh.1,TJ.nilpow hh.2.1⟩


theorem pushSat (A : Stable G σ) (B : Stable H τ) {W : Set Γ} (f : G →* H)
    (hf : RegularHom f) (a : Γ → H) (h : Compatible W σ τ f a)
    (g : Γ) (hg : g ∈ W) (x t : G) (hs : Sat σ g x t.val.val) :
    Sat τ g (f x * a g) (f t * a g).val.val := by
  obtain ⟨y,u,hu,hc,hx⟩ := (sat_iff A g x t).mp hs
  let s := y*t*rot A g y⁻¹
  have eq (z : G) : f (rot A g z) * a g = a g * rot B g (f z) := ext (h g hg z _ rfl)
  have un := (regularPieces f hf 1 u (Commute.one_left _)
    ⟨1,fun i j hij => by simp [hij]⟩ hu).2
  have es : f s * a g = f y * (f t * a g) * rot B g (f y)⁻¹ := by
    unfold s
    rw [map_mul,map_mul,mul_assoc,eq,map_inv]
    simp only [mul_assoc]
  rw [sat_iff B]
  refine ⟨f y,f u,un,?_,?_⟩
  · change u*s = s*rot A g u at hc
    rw [← es,← mul_assoc,← map_mul,hc,map_mul,mul_assoc,eq,mul_assoc]
  · change x = u*s at hx
    rw [← es,hx,map_mul,mul_assoc]
#print axioms pushSat
#print axioms pushGeom
#print axioms pushCocy
end LiuGlobalTransfer.Dual
