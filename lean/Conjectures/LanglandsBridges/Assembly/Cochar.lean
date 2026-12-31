import Conjectures.LanglandsBridges.Assembly.SeparateMatrices
import Conjectures.LanglandsBridges.Assembly.Core.Jordan
namespace V1Assembly
open LiuJordan
noncomputable section
set_option maxHeartbeats 3000000
variable {B : Type} [Group B] (Y : Realization B)

/-- Laurent polynomial matrix entries in the fixed faithful representation. -/
def AlgebraicCochar (a : ℂˣ →* B) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (d : I → ℤ) (C : I → Matrix (Fin Y.n) (Fin Y.n) ℂ),
    Function.Injective d ∧ ∀ t, (Y.ι (a t)).val = ∑ i, powerChar (d i) t • C i

def coCentral (a : ℂˣ →* B) : Subgroup B := Subgroup.centralizer (Set.range a)

theorem coCentral_iff (a : ℂˣ →* B) (x : B) :
    x ∈ coCentral a ↔ ∀ t, a t * x = x * a t := by
  rw [coCentral,Subgroup.mem_centralizer_iff]
  constructor
  · exact fun h t => h _ ⟨t,rfl⟩
  · rintro h _ ⟨t,rfl⟩; exact h t

theorem trivialCochar : AlgebraicCochar Y (1 : ℂˣ →* B) := by
  refine ⟨Unit,inferInstance,fun _ => 0,fun _ => 1,fun _ _ _ => Subsingleton.elim _ _,?_⟩
  intro t
  simp [powerChar]

theorem combineCochar (a b : ℂˣ →* B) (ha : AlgebraicCochar Y a)
    (hb : AlgebraicCochar Y b) (hc : ∀ t u, a t * b u = b u * a t) :
    ∃ c : ℂˣ →* B, AlgebraicCochar Y c ∧ coCentral c = coCentral a ⊓ coCentral b := by
  classical
  obtain ⟨I,_,d,A,hd,hA⟩ := ha
  obtain ⟨J,_,e,C,he,hC⟩ := hb
  obtain ⟨N,hN⟩ := separateExponents d e hd he
  let c : ℂˣ →* B := {
    toFun := fun t => a t * b (t^N)
    map_one' := by simp
    map_mul' := by
      intro x y
      rw [mul_zpow,map_mul,map_mul,mul_assoc,← mul_assoc (a y),hc]
      simp only [mul_assoc] }
  let M := fun p : I × J => A p.1 * C p.2
  let deg := fun p : I × J => d p.1 + N * e p.2
  have exp (t u : ℂˣ) : (Y.ι (a t * b u)).val =
      ∑ p : I × J, (powerChar (d p.1) t * powerChar (e p.2) u) • M p := by
    rw [map_mul,Units.val_mul,hA,hC,Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,M,mul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hexp (t : ℂˣ) : (Y.ι (c t)).val = ∑ p, powerChar (deg p) t • M p := by
    refine (exp t (t^N)).trans ?_
    apply Finset.sum_congr rfl
    intro p _
    have eq : powerChar (deg p) t = powerChar (d p.1) t * powerChar (e p.2) (t^N) := by
      change ((t^(d p.1 + N * e p.2) : ℂˣ) : ℂ) =
        ((t^(d p.1) : ℂˣ) : ℂ) * (((t^N)^(e p.2) : ℂˣ) : ℂ)
      rw [zpow_add,zpow_mul,Units.val_mul]
    rw [eq]
  refine ⟨c,⟨I × J,inferInstance,deg,M,hN,hexp⟩,?_⟩
  ext x
  rw [Subgroup.mem_inf,coCentral_iff,coCentral_iff,coCentral_iff]
  constructor
  · intro h
    have hM := separateMatrices deg hN M (Y.ι x).val (by
      intro t
      rw [← hexp,← Units.val_mul,← Units.val_mul,← map_mul,← map_mul,h])
    have all (t u : ℂˣ) : a t * b u * x = x * (a t * b u) := by
      apply Y.faithful
      apply Units.ext
      rw [map_mul,map_mul Y.ι x,Units.val_mul,Units.val_mul,exp]
      simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,hM]
    exact ⟨fun t => by simpa using all t 1,fun t => by simpa using all 1 t⟩
  · rintro ⟨h₁,h₂⟩ t
    change a t * b (t^N) * x = x * (a t * b (t^N))
    rw [mul_assoc,h₂,← mul_assoc,h₁,mul_assoc]
#print axioms combineCochar
end
end V1Assembly
