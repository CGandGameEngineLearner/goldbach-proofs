import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Base
namespace Glc
variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ} {T : Finset F} {n : ℕ}
variable (v : Disc O p ord T)
include v
theorem Disc.equal {a b : G F n} (ha : Up a) (hb : Up b) (hk : K O (a⁻¹*b)) :
    ∀ i, ord (a.val i i) = ord (b.val i i) := by
  obtain ⟨c,k,e,_,_,_,hu⟩ := (Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa F O n).1 a
  intro i
  obtain ⟨x,y,u,w⟩ := hu a a 1 (mul_one _).symm ha oneK (by rw [inv_mul_cancel]; exact oneK) i
  obtain ⟨_,z,l,r⟩ := hu b b 1 (mul_one _).symm hb oneK hk i
  have a1 := (v.mem _ (div_ne_zero x y)).mp u
  have a2 := (v.mem _ (div_ne_zero y x)).mp w
  have a3 := (v.mem _ (div_ne_zero x z)).mp l
  have a4 := (v.mem _ (div_ne_zero z x)).mp r
  rw [v.od x y] at a1
  rw [v.od y x] at a2
  rw [v.od x z] at a3
  rw [v.od z x] at a4
  exact (le_antisymm (sub_nonneg.mp a2) (sub_nonneg.mp a1)).symm.trans (le_antisymm (sub_nonneg.mp a4) (sub_nonneg.mp a3))

theorem Disc.sphere (d : Fin n → ℂˣ) (s : ℝ) (hs : 0 < s) :
    let w := fun (b : G F n) =>
      ∏ i : Fin n, ((s : ℂ) ^ (2 * (i.val : ℤ) + 1 - (n : ℤ)) * (d i : ℂ)) ^ ord (b.val i i)
    ∃! f : G F n → ℂ, f 1 = 1 ∧ (∀ g k, K O k → f (g*k) = f g) ∧
      ∀ b g, Up b → f (b*g) = w b * f g := by
  intro w
  have iwa := (Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa F O n).1
  choose b k h using iwa
  let f (g : G F n) := w (b g)
  have hval (a l : G F n) (ha : Up a) (hl : K O l) : f (a*l) = w a := by
    have eq := (h (a*l)).2.2.2.2 (a*l) a l rfl ha hl (by rw [inv_mul_cancel]; exact oneK)
    apply Finset.prod_congr rfl
    intro i _
    obtain ⟨x,y,u,z⟩ := eq i
    have h1 := (v.mem _ (div_ne_zero x y)).mp u
    have h2 := (v.mem _ (div_ne_zero y x)).mp z
    rw [v.od x y] at h1
    rw [v.od y x] at h2
    have ho : ord ((b (a*l)).val i i) = ord (a.val i i) := le_antisymm (sub_nonneg.mp h2) (sub_nonneg.mp h1)
    rw [ho]
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · have up : Up (1 : G F n) := fun i j h => by simp [Matrix.one_apply,h.ne']
    simpa [w,v.o1] using hval 1 1 up oneK
  · intro g l hl
    have hk : K O (k g) := (h g).2.2.2.1
    exact (congrArg (fun x => f (x*l)) (h g).1).trans
      ((congrArg f (mul_assoc _ _ _)).trans (hval _ _ (h g).2.1 (hk.mul hl)))
  · intro a g ha
    have hb : Up (b g) := (h g).2.1
    have hg : f (a*g) = w (a*b g) := by
      exact (congrArg (fun y => f (a*y)) (h g).1).trans ((congrArg f (mul_assoc _ _ _).symm).trans (hval _ _ (ha.mul hb) (h g).2.2.2.1))
    rw [hg]
    change _ = w a * w (b g)
    unfold w
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [ha.dm hb,v.mul _ _ (ha.nz _) (hb.nz _),zpow_add₀]
    exact mul_ne_zero (zpow_ne_zero _ (by exact_mod_cast hs.ne')) (d i).ne_zero
  · rintro g ⟨hg,hk,hu⟩
    funext x
    change g x = w (b x)
    calc
      g x = g (b x * k x) := congrArg g (h x).1
      _ = g (b x) := hk _ _ (h x).2.2.2.1
      _ = w (b x) := by simpa [hg] using hu (b x) 1 (h x).2.1
end Glc

