import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceUntwistRoute
import Conjectures.LanglandsBridges.Assembly.FiniteWindows
namespace LiuGlobalTransfer.CentralWeil
noncomputable section
open MvPolynomial
set_option maxHeartbeats 3500000
variable {k Γ : Type} [NormedField k] [Group Γ] {n : ℕ}
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
variable {L : Subgroup (Mat k n)ˣ} (τ : Γ →* Equiv.Perm (Fin n))
def act (g : Γ) (a : Mat k n) : Mat k n := Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
def cd (a : (Mat k n)ˣ) (i : Bool × Fin n × Fin n) :=
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
abbrev Z (n : ℕ) := Fin 1 × Bool × Fin n × Fin n
def regular (g : Γ) (f : (Fin 1 → L) → k) :=
  (∃ p : MvPolynomial (Z n) k, ∀ x : Fin 1 → L,
    f x = eval (fun a => cd (x a.1).val a.2) p) ∧
  ∀ (a : L) (x b : Fin 1 → L),
    (∀ i, (b i).val.val = a.val.val * (x i).val.val * act τ g a.val.inv) → f b = f x

theorem translate (g : Γ) (c : L) (hc : ∀ a : L, Commute c.val.val a.val.val)
    (f : (Fin 1 → L) → k) (hf : regular τ g f) :
    regular τ g (fun x => f (fun i => c * x i)) := by
  obtain ⟨⟨p,hp⟩,inv⟩ := hf
  let w : Z n → MvPolynomial (Z n) k := fun ⟨s,b,i,j⟩ =>
    if b then ∑ t, C (c.val.val i t) * X (s,true,t,j)
    else ∑ t, X (s,false,i,t) * C (c.val.inv t j)
  constructor
  · refine ⟨eval₂Hom C w p,fun x => ?_⟩
    let v : Z n → k := fun a => cd (x a.1).val a.2
    have hC : (eval v).comp C = RingHom.id k := RingHom.ext fun r => eval_C r
    have hw : (fun a => eval v (w a)) = fun a : Z n => cd (c * x a.1).val a.2 := by
      funext ⟨s,b,i,j⟩
      cases b
      · change _ = ((x s).val.inv * c.val.inv) i j
        simp [w,v,cd,Matrix.mul_apply]
      · change _ = (c.val.val * (x s).val.val) i j
        simp [w,v,cd,Matrix.mul_apply]
    refine (hp (fun i => c * x i)).trans ?_
    change _ = eval v (eval₂ C w p)
    rw [eval_eval₂,hC,hw,eval₂_id]
  · intro a x b h
    apply inv a
    intro i
    change c.val.val * (b i).val.val = a.val.val * (c.val.val * (x i).val.val) * _
    rw [h,← mul_assoc,← mul_assoc,(hc a).eq,mul_assoc a.val.val]
end
end LiuGlobalTransfer.CentralWeil
