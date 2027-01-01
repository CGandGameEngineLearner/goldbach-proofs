import OuterRegular
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
open Module
noncomputable section
open scoped Classical
variable {P V : Type} [Group P] (H : Subgroup P) [AddCommGroup V] [Module ℂ V]
  (ρ : H →* End ℂ V)

def baseCoset : P ⧸ H := ↑(1 : P)

def representative (q : P ⧸ H) : P := if q = baseCoset H then 1 else q.out

theorem rep_class (q : P ⧸ H) : (↑(representative H q) : P ⧸ H) = q := by
  unfold representative
  split
  · rename_i e
    exact e.symm
  · exact QuotientGroup.out_eq' q

theorem rep_base : representative H (baseCoset H) = 1 := by simp [representative]

theorem class_act (g : P) (q : P ⧸ H) :
    (↑(g * representative H q) : P ⧸ H) = g • q :=
  congrArg (fun y : P ⧸ H => g • y) (rep_class H q)

def transporter (g : P) (q : P ⧸ H) : H :=
  ⟨(representative H q)⁻¹ * (g * representative H (g⁻¹ • q)),QuotientGroup.eq.mp
    ((rep_class H q).trans ((class_act H g (g⁻¹ • q)).trans (smul_inv_smul g q)).symm)⟩

theorem transporter_mul (g h : P) (q : P ⧸ H) :
    transporter H (g*h) q = transporter H g q * transporter H h (g⁻¹ • q) := by
  apply Subtype.ext
  simp [transporter,mul_inv_rev,mul_smul,mul_assoc]

def outerAction : P →* End ℂ (P ⧸ H → V) where
  toFun g := {
    toFun := fun f q => ρ (transporter H g q) (f (g⁻¹ • q))
    map_add' := by intros;funext q;simp
    map_smul' := by intros;funext q;simp }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext q
    have e : transporter H 1 q = 1 := Subtype.ext (by simp [transporter])
    change ρ (transporter H 1 q) (f ((1 : P)⁻¹ • q)) = f q
    rw [e,map_one,inv_one,one_smul];rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext q
    change ρ (transporter H (g*h) q) (f ((g*h)⁻¹ • q)) =
      ρ (transporter H g q) (ρ (transporter H h (g⁻¹ • q)) (f (h⁻¹ • g⁻¹ • q)))
    rw [transporter_mul,map_mul,mul_inv_rev,mul_smul,mul_apply_eq_comp]
